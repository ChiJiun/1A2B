// Depth-limited exact solver v2 for AB(5,9), first guess fixed to 12345 (w.l.o.g.).
// Decides: can class(12345,(A,B)) be finished within K further guesses?
// usage: solver2 A B K ntry4 ntry3 tlimit_s [g2_lo g2_hi] [certfile] [treefile]
//   ntry<=0 => exhaustive at that level.  g2_lo..g2_hi: index range of 2nd-guess orbit reps (sorted by max bucket)
// Sound pruning rules used:
//   R1  a cell with response r to the latest guess and j guesses left needs |cell| <= m_j(r)
//       (m_j(r) = max size of a subset of class(g,r) solvable in j guesses; m_2, m_3 exact, m_4(r)<=min(|class r|, M(4)-... ) )
//   S2  2nd guess only up to Stab(g1);   S3  3rd guess only up to Stab(g1,g2)
#include "ab59_common.h"
#include <time.h>
static int cls[NRC], m1r[NRC], m2r[NRC], m3r[NRC], m4r[NRC]; static int *capr[8]; static int M3v=1,M4v=1;
static int NTRY[8]; static double TLIMIT; static int timed_out=0; static clock_t t0;
static long long st_nodes[8], st_tried[8], st_feas[8], st_ok[8], st_s2=0, st_s2ok=0, st_sizepruned[8];
typedef struct { uint64_t key; int g; } Cand;
static int cmpc(const void*a,const void*b){ uint64_t x=((const Cand*)a)->key,y=((const Cand*)b)->key; return x<y?-1:x>y; }
typedef struct { int g; int nch; uint8_t resp[19]; int child[19]; } Node;
static Node *nodes; static int nnodes=0, capnodes=0;
static int new_node(int g){ if(nnodes==capnodes){ capnodes=capnodes?capnodes*2:1<<16; nodes=(Node*)realloc(nodes,sizeof(Node)*capnodes);} nodes[nnodes].g=g; nodes[nnodes].nch=0; return nnodes++; }
static int *bufS[8]; static Cand *cands[8]; static int *candlist[8]; static int ncandl[8];
static FILE *cert=NULL; static int KCERT=4;
static int pg[8], pr[8]; static long long st_pair_total=0, st_pair_killed[8]; static int maxdistinct(const int *S,int n);
static int perm5[120][5]; static int np5=0; static int perm4[24][4]; static int np4=0;
static void gen_perm(int *a,int k,int n,int (*out)[5],int *cnt){ if(k==n){ memcpy(out[*cnt],a,n*sizeof(int)); (*cnt)++; return;} for(int i=k;i<n;i++){int t=a[k];a[k]=a[i];a[i]=t; gen_perm(a,k+1,n,out,cnt); t=a[k];a[k]=a[i];a[i]=t;} }
static uint16_t (*stab)[N]; static int nstab=0;
static void build_stab(void){ stab=malloc(sizeof(uint16_t[N])*2880);
  static int p4[24][5]; int a5[5]={0,1,2,3,4}; gen_perm(a5,0,5,perm5,&np5); int a4[5]={0,1,2,3,0}; int c4=0; gen_perm(a4,0,4,p4,&c4);
  for(int p=0;p<120;p++) for(int t=0;t<24;t++){ const int *pi=perm5[p]; const int *ta=p4[t];
    for(int g=0;g<N;g++){ uint8_t c[5]; for(int i=0;i<5;i++){ int s=code[g][i]; c[pi[i]] = s<=5 ? pi[s-1]+1 : 6+ta[s-6]; } stab[nstab][g]=code_index_tab[code_key(c)]; }
    if(stab[nstab][0]!=0){ fprintf(stderr,"stab bug\n"); exit(1);} nstab++; } }
static uint64_t seenb[N]; static uint8_t dead2[N];
static int maxdistinct(const int *S,int n){ if(n<=1) return n; memset(seenb,0,sizeof seenb);
  for(int i=0;i<n;i++){ const uint8_t *row=fb+(size_t)S[i]*N; for(int g=0;g<N;g++) seenb[g]|=1ULL<<row[g]; }
  int mx=0; for(int g=0;g<N;g++){ int c=__builtin_popcountll(seenb[g]); if(c>mx) mx=c; } return mx; }
static int solve2(const int *S,int n){ st_s2++;
  memset(seenb,0,sizeof seenb); memset(dead2,0,sizeof dead2);
  for(int i=0;i<n;i++){ const uint8_t *row=fb+(size_t)S[i]*N; for(int g=0;g<N;g++){ uint64_t b=1ULL<<row[g]; dead2[g]|=(seenb[g]&b)!=0; seenb[g]|=b; } }
  int gb=-1; for(int i=0;i<n;i++) if(!dead2[S[i]]){ gb=S[i]; break; }
  if(gb<0) for(int g=0;g<N;g++) if(!dead2[g]){ gb=g; break; }
  if(gb<0) return -1; st_s2ok++;
  int id=new_node(gb); for(int i=0;i<n;i++) if(S[i]!=gb){ int ch=new_node(S[i]); nodes[id].resp[nodes[id].nch]=FB(gb,S[i]); nodes[id].child[nodes[id].nch++]=ch; }
  return id; }
static int solve(const int *S,int n,int k){
  st_nodes[k]++;
  if(n==1) return new_node(S[0]);
  if(k<=1) return -1;
  if(n<=19){ int id=solve2(S,n); if(id>=0||k==2) return id; }
  if(k==2) return -1;
  if(timed_out) return -1;
  if((st_nodes[3]&255)==0 && (double)(clock()-t0)/CLOCKS_PER_SEC>TLIMIT){ timed_out=1; return -1; }
  Cand *cl=cands[k]; int nc=0; const int *cap=capr[k-1];
  const int *CL=candlist[k]; int ncl=ncandl[k]; char cb[8];
  for(int ci=0;ci<ncl;ci++){ int g=CL[ci]; uint16_t cnt[NRC]; memset(cnt,0,sizeof cnt); const uint8_t *row=fb+(size_t)g*N; int bad=-1;
    for(int i=0;i<n;i++){ int q=row[S[i]]; if(++cnt[q]>cap[q]){ bad=q; break; } }
    if(bad>=0){ st_sizepruned[k]++; if(cert&&k==KCERT){ code_str(g,cb); fprintf(cert,"  %s %dA%dB S\n",cb,bad/6,bad%6);} continue; }
    uint64_t mx=0,ss=0; for(int q=0;q<NRC;q++){ if(q==WIN) continue; uint64_t c=cnt[q]; if(c>mx) mx=c; ss+=c*c; }
    cl[nc].key=(mx<<40)|ss; cl[nc].g=g; nc++; }
  st_feas[k]+=nc; if(nc==0) return -1;
  qsort(cl,nc,sizeof(Cand),cmpc);
  int lim=(NTRY[k]>0&&NTRY[k]<nc)?NTRY[k]:nc; int *buf=bufS[k];
  for(int c=0;c<lim;c++){ int g=cl[c].g; st_tried[k]++;
    const uint8_t *row=fb+(size_t)g*N; int cnt[NRC]={0},off[NRC],pos[NRC];
    for(int i=0;i<n;i++) cnt[row[S[i]]]++;
    int o=0; for(int q=0;q<NRC;q++){ off[q]=o; pos[q]=o; o+=cnt[q]; }
    for(int i=0;i<n;i++) buf[pos[row[S[i]]]++]=S[i];
    int order[NRC],no=0; for(int q=0;q<NRC;q++) if(cnt[q]&&q!=WIN) order[no++]=q;
    for(int a=1;a<no;a++){ int v=order[a],b=a-1; while(b>=0&&cnt[order[b]]<cnt[v]){ order[b+1]=order[b]; b--; } order[b+1]=v; }
    if(k==3){ int killed=0; static int tmp[N]; for(int a=0;a<no&&!killed;a++){ int q=order[a]; for(int j=3;j>=1&&!killed;j--){ int m=0; const uint8_t*rj=fb+(size_t)pg[j]*N; for(int s=0;s<N;s++) if(rj[s]==pr[j]&&row[s]==q) tmp[m++]=s; if(cnt[q]>maxdistinct(tmp,m)) killed=j; } } st_pair_total++; if(killed) st_pair_killed[killed]++; }
    int save=nnodes; int id=new_node(g); int ok=1, badq=-1;
    for(int a=0;a<no;a++){ int q=order[a]; if(k==4){ pg[3]=g; pr[3]=q; } int ch=solve(buf+off[q],cnt[q],k-1); if(ch<0){ ok=0; badq=q; break; }
      nodes[id].resp[nodes[id].nch]=q; nodes[id].child[nodes[id].nch++]=ch; }
    if(ok){ st_ok[k]++; return id; }
    nnodes=save; if(timed_out) return -1;
    if(cert&&k==KCERT){ code_str(g,cb); fprintf(cert,"  %s %dA%dB D\n",cb,badq/6,badq%6); }
  }
  return -1; }
static void dump(FILE*f,int id,int depth){ char b[8]; code_str(nodes[id].g,b); fprintf(f,"%d %d %s %d",id,depth,b,nodes[id].nch);
  for(int i=0;i<nodes[id].nch;i++) fprintf(f," %dA%dB:%d",nodes[id].resp[i]/6,nodes[id].resp[i]%6,nodes[id].child[i]); fprintf(f,"\n");
  for(int i=0;i<nodes[id].nch;i++) dump(f,nodes[id].child[i],depth+1); }
int main(int argc,char**argv){
  if(argc<7){ fprintf(stderr,"usage: solver2 A B K ntry4 ntry3 tlimit [g2lo g2hi] [cert] [tree]\n"); return 1; }
  int cA=atoi(argv[1]),cB=atoi(argv[2]),K=atoi(argv[3]); NTRY[4]=atoi(argv[4]); NTRY[3]=atoi(argv[5]); TLIMIT=atof(argv[6]);
  int g2lo=argc>8?atoi(argv[7]):0, g2hi=argc>8?atoi(argv[8]):1000; const char*certfn=argc>9?argv[9]:NULL; const char*treefn=argc>10?argv[10]:NULL;
  if(K!=5){ fprintf(stderr,"this driver expects K=5\n"); return 1; }
  gen_codes(); build_table(); build_stab();
  static int allg[N]; for(int g=0;g<N;g++) allg[g]=g;
  for(int q=0;q<8;q++){ bufS[q]=malloc(sizeof(int)*N); cands[q]=malloc(sizeof(Cand)*N); candlist[q]=allg; ncandl[q]=N; }
  // exact capacities
  static int orb[N]; int norb=0; { static int rep[N]; for(int g=0;g<N;g++){ int m=g; for(int e=0;e<nstab;e++) if(stab[e][g]<m) m=stab[e][g]; rep[g]=m; } for(int g=0;g<N;g++) if(rep[g]==g) orb[norb++]=g; }
  for(int s=0;s<N;s++) cls[FB(0,s)]++;
  for(int r=0;r<NRC;r++){ m1r[r]=cls[r]?1:0; if(!cls[r]) continue; static int S[N]; int n=0; for(int s=0;s<N;s++) if(FB(0,s)==r) S[n++]=s;
    if(r==WIN){ m2r[r]=m3r[r]=m4r[r]=1; continue; }
    m2r[r]=maxdistinct(S,n); M3v+=m2r[r]; int m3=0;
    for(int o=0;o<norb;o++){ int g=orb[o]; static int buf[N]; int cnt[NRC]={0},off[NRC],pos[NRC]; const uint8_t*row=fb+(size_t)g*N;
      for(int i=0;i<n;i++) cnt[row[S[i]]]++; int oo=0; for(int q=0;q<NRC;q++){off[q]=oo;pos[q]=oo;oo+=cnt[q];}
      for(int i=0;i<n;i++) buf[pos[row[S[i]]]++]=S[i];
      int tot=0; for(int q=0;q<NRC;q++) if(cnt[q]) tot+=(q==WIN)?cnt[q]:maxdistinct(buf+off[q],cnt[q]); if(tot>m3) m3=tot; }
    m3r[r]=m3; M4v+=m3; }
  for(int r=0;r<NRC;r++) if(cls[r]&&r!=WIN) m4r[r]= cls[r]<M4v?cls[r]:M4v;
  capr[1]=m1r; capr[2]=m2r; capr[3]=m3r; capr[4]=m4r;
  fprintf(stderr,"capacities: M(3)=%d M(4)=%d  (%.1fs)\n",M3v,M4v,(double)clock()/CLOCKS_PER_SEC);
  static int S1[N]; int n1=0; int r1=cA*6+cB; for(int s=0;s<N;s++) if(FB(0,s)==r1) S1[n1++]=s;
  // order 2nd-guess orbit reps by max bucket
  Cand g2c[64]; for(int o=0;o<norb;o++){ int g=orb[o]; int cnt[NRC]={0}; for(int i=0;i<n1;i++) cnt[FB(g,S1[i])]++; uint64_t mx=0,ss=0; for(int q=0;q<NRC;q++){ if(q==WIN) continue; if((uint64_t)cnt[q]>mx) mx=cnt[q]; ss+=(uint64_t)cnt[q]*cnt[q]; } g2c[o].key=(mx<<40)|ss; g2c[o].g=g; }
  qsort(g2c,norb,sizeof(Cand),cmpc);
  if(certfn){ cert=fopen(certfn,"w"); fprintf(cert,"# refutation log: class %dA%dB of first guess 12345, %d guesses left\n# line '  g3 r3 X': third guess g3 fails via its cell with response r3; X=S size cap m_3(r3) exceeded, X=D cell proved unsolvable in 3 by exhaustive search\n",cA,cB,K); }
  t0=clock(); int solved=0; static int reps3[N]; char cb[8];
  for(int o=g2lo;o<norb&&o<g2hi&&!solved&&!timed_out;o++){ int g2=g2c[o].g; code_str(g2,cb); clock_t tg=clock();
    // Stab(g1,g2) and orbit reps for the third guess
    int ns=0; static int sel[2880]; for(int e=0;e<nstab;e++) if(stab[e][g2]==g2) sel[ns++]=e;
    int nr3=0; for(int g=0;g<N;g++){ int m=g; for(int j=0;j<ns;j++){ int v=stab[sel[j]][g]; if(v<m){ m=v; break; } } if(m==g) reps3[nr3++]=g; }
    candlist[4]=reps3; ncandl[4]=nr3;
    int cnt[NRC]={0},off[NRC],pos[NRC]; static int buf[N]; const uint8_t*row=fb+(size_t)g2*N;
    for(int i=0;i<n1;i++) cnt[row[S1[i]]]++; int oo=0; for(int q=0;q<NRC;q++){off[q]=oo;pos[q]=oo;oo+=cnt[q];}
    for(int i=0;i<n1;i++) buf[pos[row[S1[i]]]++]=S1[i];
    int order[NRC],no=0; for(int q=0;q<NRC;q++) if(cnt[q]&&q!=WIN) order[no++]=q;
    for(int a=1;a<no;a++){ int v=order[a],b=a-1; while(b>=0&&cnt[order[b]]<cnt[v]){ order[b+1]=order[b]; b--; } order[b+1]=v; }
    int badq=-1; char why='D'; for(int q=0;q<NRC;q++) if(q!=WIN&&cnt[q]>m4r[q]){ badq=q; why='S'; break; }
    int save=nnodes; int id=new_node(g2); long long n3a=st_nodes[3], s2a=st_s2, sp=st_sizepruned[4], tr=st_tried[4];
    if(badq<0){ for(int a=0;a<no;a++){ int q=order[a];
        if(cert) fprintf(cert,"G2 %s |Stab|=%d reps3=%d BUCKET %dA%dB SIZE %d\n",cb,ns,nr3,q/6,q%6,cnt[q]);
        pg[1]=0; pr[1]=r1; pg[2]=g2; pr[2]=q; int ch=solve(buf+off[q],cnt[q],4);
        if(cert) fprintf(cert,"END %s %dA%dB %s\n",cb,q/6,q%6,ch>=0?"SOLVED":(timed_out?"TIMEOUT":"REFUTED"));
        if(ch<0){ badq=q; break; } nodes[id].resp[nodes[id].nch]=q; nodes[id].child[nodes[id].nch++]=ch; } }
    double el=(double)(clock()-tg)/CLOCKS_PER_SEC;
    if(badq<0){ solved=1; printf("g2[%d]=%s maxbucket=%d |Stab|=%d reps3=%d : ALL BUCKETS SOLVED  (%.1fs)\n",o,cb,(int)(g2c[o].key>>40),ns,nr3,el);
      if(treefn){ FILE*f=fopen(treefn,"w"); fprintf(f,"# class %dA%dB after first guess 12345; lines: id depth guess nchild resp:child...\n",cA,cB); dump(f,id,1); fclose(f);} }
    else { nnodes=save; printf("g2[%d]=%s maxbucket=%d |Stab|=%d reps3=%d : %s via cell %dA%dB (size %d) [%c]; g3 size-pruned %lld, g3 searched %lld, k3-nodes %lld, solve2 %lld (%.1fs)\n",o,cb,(int)(g2c[o].key>>40),ns,nr3,timed_out?"TIMEOUT":"refuted",badq/6,badq%6,cnt[badq],why,st_sizepruned[4]-sp,st_tried[4]-tr,st_nodes[3]-n3a,st_s2-s2a,el); }
    fflush(stdout); if(cert) fflush(cert);
  }
  double el=(double)(clock()-t0)/CLOCKS_PER_SEC;
  int exhaustive = NTRY[4]<=0&&NTRY[3]<=0&&g2lo==0&&g2hi>=norb;
  printf("RESULT class %dA%dB (size %d) with %d guesses left: %s   total %.1fs\n",cA,cB,n1,K, solved?"SOLVABLE":(timed_out?"TIMEOUT (inconclusive)":(exhaustive?"REFUTED (exhaustive)":"no solution in the searched part")),el);
  for(int q=4;q>=3;q--) printf("  level k=%d: nodes %lld, size-pruned %lld, feasible %lld, tried %lld, succeeded %lld\n",q,st_nodes[q],st_sizepruned[q],st_feas[q],st_tried[q],st_ok[q]);
  printf("  solve2 calls %lld ok %lld\n",st_s2,st_s2ok);
  printf("  PAIR-CAPACITY: of %lld (k=3 cell, 4th guess) cases passing the single-guess caps, killed by pair cap with g3: %lld, g2: %lld, g1: %lld; surviving: %lld\n",st_pair_total,st_pair_killed[3],st_pair_killed[2],st_pair_killed[1],st_pair_total-st_pair_killed[3]-st_pair_killed[2]-st_pair_killed[1]);
  if(cert) fclose(cert);
  return solved?0:(timed_out?2:1); }
