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
    int save=nnodes; int id=new_node(g); int ok=1, badq=-1;
    for(int a=0;a<no;a++){ int q=order[a]; int ch=solve(buf+off[q],cnt[q],k-1); if(ch<0){ ok=0; badq=q; break; }
      nodes[id].resp[nodes[id].nch]=q; nodes[id].child[nodes[id].nch++]=ch; }
    if(ok){ st_ok[k]++; return id; }
    nnodes=save; if(timed_out) return -1;
    if(cert&&k==KCERT){ code_str(g,cb); fprintf(cert,"  %s %dA%dB D\n",cb,badq/6,badq%6); }
  }
  return -1; }
static void dump(FILE*f,int id,int depth){ char b[8]; code_str(nodes[id].g,b); fprintf(f,"%d %d %s %d",id,depth,b,nodes[id].nch);
  for(int i=0;i<nodes[id].nch;i++) fprintf(f," %dA%dB:%d",nodes[id].resp[i]/6,nodes[id].resp[i]%6,nodes[id].child[i]); fprintf(f,"\n");
  for(int i=0;i<nodes[id].nch;i++) dump(f,nodes[id].child[i],depth+1); }
// Driver: find a complete strategy of worst-case depth D (first guess 12345), write the full decision tree.
// usage: strategy D ntry5 ntry4 tlimit_s treefile
int main(int argc,char**argv){
  if(argc<6){ fprintf(stderr,"usage: strategy D ntry5 ntry4 tlimit tree\n"); return 1; }
  int D=atoi(argv[1]); NTRY[5]=atoi(argv[2]); NTRY[4]=atoi(argv[3]); NTRY[3]=0; NTRY[6]=0; NTRY[7]=0; TLIMIT=atof(argv[4]);
  gen_codes(); build_table(); build_stab();
  static int allg[N]; for(int g=0;g<N;g++) allg[g]=g;
  for(int q=0;q<8;q++){ bufS[q]=malloc(sizeof(int)*N); cands[q]=malloc(sizeof(Cand)*N); candlist[q]=allg; ncandl[q]=N; }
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
  capr[1]=m1r; capr[2]=m2r; capr[3]=m3r; capr[4]=m4r; capr[5]=cls; capr[6]=cls; capr[7]=cls;
  candlist[D-1]=orb; ncandl[D-1]=norb;       // second guess up to Stab(g1)
  t0=clock(); int root=new_node(0); int allok=1;
  int order[NRC],no=0; for(int q=0;q<NRC;q++) if(cls[q]&&q!=WIN) order[no++]=q;
  for(int a=1;a<no;a++){ int v=order[a],b=a-1; while(b>=0&&cls[order[b]]<cls[v]){ order[b+1]=order[b]; b--; } order[b+1]=v; }
  for(int a=0;a<no;a++){ int r1=order[a]; static int S1[N]; int n1=0; for(int s=0;s<N;s++) if(FB(0,s)==r1) S1[n1++]=s;
    clock_t tc=clock(); int ch=solve(S1,n1,D-1);
    printf("class %dA%dB size %d : %s (%.1fs)\n",r1/6,r1%6,n1,ch>=0?"solved":(timed_out?"TIMEOUT":"not found"),(double)(clock()-tc)/CLOCKS_PER_SEC); fflush(stdout);
    if(ch<0){ allok=0; break; } nodes[root].resp[nodes[root].nch]=r1; nodes[root].child[nodes[root].nch++]=ch; }
  printf("RESULT depth-%d strategy: %s, nodes %d, total %.1fs\n",D,allok?"FOUND":"not found",nnodes,(double)(clock()-t0)/CLOCKS_PER_SEC);
  if(allok){ FILE*f=fopen(argv[5],"w"); fprintf(f,"# AB(5,9) strategy tree, worst-case depth <= %d. lines: id depth guess nchild resp:child ...  (a node with 0 children is reached only when its guess is the last remaining candidate)\n",D); dump(f,root,1); fclose(f); }
  return allok?0:1; }
