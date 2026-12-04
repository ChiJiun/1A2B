// Depth-limited exact solver for AB(5,9).
// solve(S,k): can candidate set S be finished within k further guesses (incl. the winning one)?
// usage: solver <class A> <class B> <k> <ntry5> <ntry4> <ntry3> <timelimit_s> [treefile]
//   ntryK <= 0 : unlimited (exhaustive at that level)
#include "ab59_common.h"
#include <time.h>
static int CAP[8];
static int NTRY[8];
static double TLIMIT; static int timed_out=0; static clock_t t0;
static long long st_nodes[8], st_tried[8], st_feas[8], st_ok[8], st_s2=0, st_s2ok=0;
typedef struct { uint64_t key; int g; } Cand;
static int cmpc(const void*a,const void*b){ uint64_t x=((const Cand*)a)->key,y=((const Cand*)b)->key; return x<y?-1:x>y; }
typedef struct { int g; int nch; uint8_t resp[19]; int child[19]; } Node;
static Node *nodes; static int nnodes=0, capnodes=0;
static int new_node(int g){ if(nnodes==capnodes){ capnodes=capnodes?capnodes*2:1<<16; nodes=(Node*)realloc(nodes,sizeof(Node)*capnodes);} nodes[nnodes].g=g; nodes[nnodes].nch=0; return nnodes++; }
static int *bufS[8]; static Cand *cands[8];
static int *candlist[8]; static int ncandl[8];
static int perm5[120][5]; static int np5=0;
static void gen_perm(int *a,int k){ if(k==5){ memcpy(perm5[np5++],a,5*sizeof(int)); return;} for(int i=k;i<5;i++){int t=a[k];a[k]=a[i];a[i]=t; gen_perm(a,k+1); t=a[k];a[k]=a[i];a[i]=t;} }
static int canon(int g){ int best=1<<30;
  for(int p=0;p<120;p++){ const int *pi=perm5[p]; uint8_t c[5]; int nxt=6; int mapnew[10]={0}; uint8_t tmp[5];
    for(int i=0;i<5;i++){ int sym=code[g][i]; tmp[pi[i]] = sym<=5 ? (uint8_t)(pi[sym-1]+1) : (uint8_t)(100+sym); }
    for(int i=0;i<5;i++){ if(tmp[i]>=100){ int s=tmp[i]-100; if(!mapnew[s]) mapnew[s]=nxt++; c[i]=mapnew[s]; } else c[i]=tmp[i]; }
    int k=code_index_tab[code_key(c)]; if(k<best) best=k; }
  return best; }
// k=2: exists g with pairwise distinct responses on S (transposed, sequential scan)
static uint64_t seen2[N]; static uint8_t dead2[N];
static int solve2(const int *S,int n){
  st_s2++;
  if(n>CAP[2]) return -1;
  memset(seen2,0,sizeof seen2); memset(dead2,0,sizeof dead2);
  for(int i=0;i<n;i++){ const uint8_t *row=fb+(size_t)S[i]*N; // fb symmetric: row[g]=fb(g,S[i])
    for(int g=0;g<N;g++){ uint64_t b=1ULL<<row[g]; dead2[g]|=(seen2[g]&b)!=0; seen2[g]|=b; } }
  int gbest=-1;
  for(int i=0;i<n;i++) if(!dead2[S[i]]){ gbest=S[i]; break; }   // prefer a member (wins earlier)
  if(gbest<0) for(int g=0;g<N;g++) if(!dead2[g]){ gbest=g; break; }
  if(gbest<0) return -1;
  st_s2ok++;
  int id=new_node(gbest);
  for(int i=0;i<n;i++) if(S[i]!=gbest){ int ch=new_node(S[i]); nodes[id].resp[nodes[id].nch]=FB(gbest,S[i]); nodes[id].child[nodes[id].nch++]=ch; }
  return id;
}
static int solve(const int *S,int n,int k){
  st_nodes[k]++;
  if(n==1) return new_node(S[0]);
  if(k<=1) return -1;
  if(n>CAP[k]) return -1;
  if(n<=CAP[2]){ int id=solve2(S,n); if(id>=0||k==2) return id; }
  if(k==2) return -1;
  if(timed_out) return -1;
  if((st_nodes[3]&1023)==0 && (double)(clock()-t0)/CLOCKS_PER_SEC>TLIMIT){ timed_out=1; return -1; }
  Cand *cl=cands[k]; int nc=0; int capc=CAP[k-1];
  const int *CL=candlist[k]; int ncl=ncandl[k];
  for(int ci=0;ci<ncl;ci++){ int g=CL[ci]; uint16_t cnt[NRC]; memset(cnt,0,sizeof cnt); const uint8_t *row=fb+(size_t)g*N; int ok=1;
    for(int i=0;i<n;i++){ if(++cnt[row[S[i]]]>capc){ ok=0; break; } }
    if(!ok) continue;
    uint64_t mx=0,ss=0; for(int q=0;q<NRC;q++){ if(q==WIN) continue; uint64_t c=cnt[q]; if(c>mx) mx=c; ss+=c*c; }
    cl[nc].key=(mx<<40)|ss; cl[nc].g=g; nc++; }
  st_feas[k]+=nc;
  if(nc==0) return -1;
  qsort(cl,nc,sizeof(Cand),cmpc);
  int lim = (NTRY[k]>0 && NTRY[k]<nc) ? NTRY[k] : nc;
  int *buf=bufS[k];
  for(int c=0;c<lim;c++){ int g=cl[c].g; st_tried[k]++;
    const uint8_t *row=fb+(size_t)g*N; int cnt[NRC]={0}, off[NRC], pos[NRC];
    for(int i=0;i<n;i++) cnt[row[S[i]]]++;
    int o=0; for(int q=0;q<NRC;q++){ off[q]=o; pos[q]=o; o+=cnt[q]; }
    for(int i=0;i<n;i++) buf[pos[row[S[i]]]++]=S[i];
    int order[NRC], no=0; for(int q=0;q<NRC;q++) if(cnt[q]&&q!=WIN) order[no++]=q;
    for(int a=1;a<no;a++){ int v=order[a], b=a-1; while(b>=0&&cnt[order[b]]<cnt[v]){ order[b+1]=order[b]; b--; } order[b+1]=v; }
    int save=nnodes; int id=new_node(g); int ok=1;
    for(int a=0;a<no;a++){ int q=order[a]; int ch=solve(buf+off[q],cnt[q],k-1); if(ch<0){ ok=0; break; }
      nodes[id].resp[nodes[id].nch]=q; nodes[id].child[nodes[id].nch++]=ch; }
    if(ok){ st_ok[k]++; return id; }
    nnodes=save;
    if(timed_out) return -1;
  }
  return -1;
}
static void dump(FILE*f,int id,int depth){ char b[8]; code_str(nodes[id].g,b); fprintf(f,"%d %d %s %d",id,depth,b,nodes[id].nch);
  for(int i=0;i<nodes[id].nch;i++) fprintf(f," %dA%dB:%d",nodes[id].resp[i]/6,nodes[id].resp[i]%6,nodes[id].child[i]); fprintf(f,"\n");
  for(int i=0;i<nodes[id].nch;i++) dump(f,nodes[id].child[i],depth+1); }
int main(int argc,char**argv){
  if(argc<8){ fprintf(stderr,"usage\n"); return 1; }
  int cA=atoi(argv[1]), cB=atoi(argv[2]); int k=atoi(argv[3]);
  NTRY[5]=atoi(argv[4]); NTRY[4]=atoi(argv[5]); NTRY[3]=atoi(argv[6]); TLIMIT=atof(argv[7]);
  gen_codes(); build_table(); int a[5]={0,1,2,3,4}; gen_perm(a,0);
  CAP[1]=1; CAP[2]=19; CAP[3]=343; CAP[4]=6175; CAP[5]=N; CAP[6]=N;
  if(getenv("CAP3")) CAP[3]=atoi(getenv("CAP3"));
  static int allg[N]; for(int g=0;g<N;g++) allg[g]=g;
  static int orb[N]; int norb=0; for(int g=0;g<N;g++) if(canon(g)==g) orb[norb++]=g;
  for(int q=0;q<8;q++){ bufS[q]=(int*)malloc(sizeof(int)*N); cands[q]=(Cand*)malloc(sizeof(Cand)*N); candlist[q]=allg; ncandl[q]=N; }
  candlist[k]=orb; ncandl[k]=norb;   // top level: class of g1 is Stab(g1)-invariant, orbit reps suffice
  static int S[N]; int n=0; int r=cA*6+cB; for(int s=0;s<N;s++) if(FB(0,s)==r) S[n++]=s;
  t0=clock();
  int id=solve(S,n,k);
  double el=(double)(clock()-t0)/CLOCKS_PER_SEC;
  printf("class %dA%dB size %d, k=%d, NTRY5/4/3=%d/%d/%d CAP3=%d : %s  (%.1fs)\n",cA,cB,n,k,NTRY[5],NTRY[4],NTRY[3],CAP[3], id>=0?"SOLVABLE":(timed_out?"TIMEOUT(inconclusive)":((NTRY[5]<=0&&NTRY[4]<=0&&NTRY[3]<=0)?"REFUTED(exhaustive)":"not found (limited search)")),el);
  for(int q=5;q>=3;q--) printf("  level k=%d: nodes %lld, feasible cands %lld, tried %lld, succeeded %lld\n",q,st_nodes[q],st_feas[q],st_tried[q],st_ok[q]);
  printf("  solve2 calls %lld ok %lld\n",st_s2,st_s2ok);
  if(id>=0 && argc>8){ FILE*f=fopen(argv[8],"w"); fprintf(f,"# class %dA%dB after first guess 12345; lines: id depth guess nchild resp:child...\n",cA,cB); dump(f,id,0); fclose(f); }
  return id>=0?0:(timed_out?2:1);
}
