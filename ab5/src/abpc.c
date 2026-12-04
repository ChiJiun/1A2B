// abpc.c -- exact worst-case solver for the Generalized AB game AB(p,c) without repetition.
//   secrets and guesses: p distinct symbols out of c;  feedback (A,B);  the winning guess is counted.
// compile:  gcc -O2 -march=native -DP=5 -DC=9 -o abpc_5_9 abpc.c
// usage:
//   abpc info                                   basic facts and exact capacities
//   abpc value [tlimit]                         exact value by iterative deepening (exhaustive at every depth)
//   abpc class A B K ntryHi ntryLo tlimit [g2lo g2hi [cert [tree]]]
//                                               decide Solv_K( C(g1,(A,B)) ); ntry<=0 means exhaustive
//   abpc strategy D ntryHi ntryLo tlimit tree   find a complete strategy of worst-case depth D
//   abpc search D B4 B5 rounds tlimit tree      the same with soft CPU-time budgets (B4, B5 in milliseconds) per 4- and 5-guess node,
//                                               multiplied by 4 each round; incomplete by design, used for upper bounds only
// Sound rules: S1 first guess fixed; S2 second guess up to Stab(g1); S3 third guess up to Stab(g1,g2);
//   R1 exact capacities m_2(r), m_3(r), M(4) and their recursive upper bounds; R3 non-splitting guesses skipped.
//   Caches use the exact candidate set as key (full comparison), so there is no hash-collision risk.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#ifndef P
#define P 5
#endif
#ifndef C
#define C 9
#endif
#define NRC ((P+1)*(P+1))
#define WIN (P*(P+1))
#define NRMAX 28
static int N; static uint8_t (*code)[P]; static uint32_t *cmask; static uint8_t *fb; static int *keytab; static int KT=1;
#define FB(g,s) (fb[(size_t)(g)*N+(s)])
static int key_of(const uint8_t*c){ int k=0; for(int i=0;i<P;i++) k=k*(C+1)+c[i]; return k; }
static void gen_rec(uint8_t*c,int pos,uint32_t m,int *n){ if(pos==P){ if(code){ memcpy(code[*n],c,P); cmask[*n]=m; keytab[key_of(c)]=*n; } (*n)++; return; }
  for(int s=1;s<=C;s++) if(!(m>>s&1)){ c[pos]=s; gen_rec(c,pos+1,m|1u<<s,n); } }
static void setup(void){ uint8_t c[P]; int n=0; gen_rec(c,0,0,&n); N=n; for(int i=0;i<P;i++) KT*=(C+1);
  code=malloc(sizeof(uint8_t[P])*N); cmask=malloc(sizeof(uint32_t)*N); keytab=malloc(sizeof(int)*KT); n=0; gen_rec(c,0,0,&n);
  fb=malloc((size_t)N*N);
  for(int g=0;g<N;g++){ uint8_t*row=fb+(size_t)g*N; for(int s=0;s<N;s++){ int A=0; for(int i=0;i<P;i++) A+=code[g][i]==code[s][i]; int cm=__builtin_popcount(cmask[g]&cmask[s]); row[s]=A*(P+1)+(cm-A); } } }
static void code_str(int idx,char*b){ for(int i=0;i<P;i++) b[i]= code[idx][i]<10 ? '0'+code[idx][i] : 'A'+code[idx][i]-10; b[P]=0; }
// ---------- symmetry: Stab(g1), g1 = code 0 = (1,...,P): position permutation pi (with induced relabelling of symbols 1..P) and a permutation of unused symbols
static int next_perm(uint8_t*a,int n){ int i=n-2; while(i>=0&&a[i]>=a[i+1]) i--; if(i<0) return 0; int j=n-1; while(a[j]<=a[i]) j--; uint8_t t=a[i];a[i]=a[j];a[j]=t; for(int l=i+1,r=n-1;l<r;l++,r--){ t=a[l];a[l]=a[r];a[r]=t; } return 1; }
typedef struct { uint8_t pi[P]; uint8_t ta[8]; } Elem;
static Elem *elems; static int nelem=0, UU;
static inline int apply(const Elem*e,int g){ uint8_t c[P]; for(int i=0;i<P;i++){ int s=code[g][i]; c[e->pi[i]] = s<=P ? e->pi[s-1]+1 : (s-P-1<UU ? P+1+e->ta[s-P-1] : s); } return keytab[key_of(c)]; }
static int *orb, norb=0, *orbsize;
static void build_sym(void){ UU=C-P; if(UU>6) UU=6; int cap=1; for(int i=2;i<=P;i++) cap*=i; for(int i=2;i<=UU;i++) cap*=i; elems=malloc(sizeof(Elem)*cap);
  uint8_t pi[P]; for(int i=0;i<P;i++) pi[i]=i;
  do{ uint8_t ta[8]; for(int i=0;i<8;i++) ta[i]=i; do{ memcpy(elems[nelem].pi,pi,P); memcpy(elems[nelem].ta,ta,8); nelem++; }while(next_perm(ta,UU)); }while(next_perm(pi,P));
  int *rep=malloc(sizeof(int)*N); orb=malloc(sizeof(int)*N); orbsize=calloc(N,sizeof(int));
  for(int g=0;g<N;g++){ int m=g; for(int e=0;e<nelem;e++){ int v=apply(&elems[e],g); if(v<m) m=v; } rep[g]=m; orbsize[m]++; }
  for(int g=0;g<N;g++) if(rep[g]==g) orb[norb++]=g; free(rep); }
static int *reps3, nreps3, nstab3;
static void build_reps3(int g2){ static int *sel=NULL; if(!sel) sel=malloc(sizeof(int)*nelem); int ns=0; for(int e=0;e<nelem;e++) if(apply(&elems[e],g2)==g2) sel[ns++]=e;
  nstab3=ns; nreps3=0; for(int g=0;g<N;g++){ int isrep=1; for(int j=0;j<ns;j++) if(apply(&elems[sel[j]],g)<g){ isrep=0; break; } if(isrep) reps3[nreps3++]=g; } }
// ---------- capacities
static int cls[NRC], m1r[NRC], m2r[NRC], m3r[NRC], capbig[16][NRC]; static int *capr[16]; static long long CAPU[16]; static int nresp=0;
static uint64_t *seenb;
static int maxdistinct(const int*S,int n){ if(n<=1) return n; memset(seenb,0,sizeof(uint64_t)*N);
  for(int i=0;i<n;i++){ const uint8_t*row=fb+(size_t)S[i]*N; for(int g=0;g<N;g++) seenb[g]|=1ULL<<row[g]; }
  int mx=0; for(int g=0;g<N;g++){ int c=__builtin_popcountll(seenb[g]); if(c>mx) mx=c; } return mx; }
static void build_caps(void){ seenb=malloc(sizeof(uint64_t)*N); int *S=malloc(sizeof(int)*N), *buf=malloc(sizeof(int)*N);
  for(int s=0;s<N;s++) cls[FB(0,s)]++; for(int r=0;r<NRC;r++) if(cls[r]) nresp++;
  long long M3=1,M4=1;
  for(int r=0;r<NRC;r++){ m1r[r]=cls[r]?1:0; if(!cls[r]) continue; if(r==WIN){ m2r[r]=m3r[r]=1; continue; }
    int n=0; for(int s=0;s<N;s++) if(FB(0,s)==r) S[n++]=s; m2r[r]=maxdistinct(S,n); M3+=m2r[r]; int m3=0;
    for(int o=0;o<norb;o++){ int g=orb[o]; int cnt[NRC]={0},off[NRC],pos[NRC]; const uint8_t*row=fb+(size_t)g*N;
      for(int i=0;i<n;i++) cnt[row[S[i]]]++; int oo=0; for(int q=0;q<NRC;q++){ off[q]=oo; pos[q]=oo; oo+=cnt[q]; }
      for(int i=0;i<n;i++) buf[pos[row[S[i]]]++]=S[i];
      int tot=0; for(int q=0;q<NRC;q++) if(cnt[q]) tot+=(q==WIN)?cnt[q]:maxdistinct(buf+off[q],cnt[q]); if(tot>m3) m3=tot; }
    m3r[r]=m3; M4+=m3; }
  CAPU[0]=0; CAPU[1]=1; CAPU[2]=nresp; CAPU[3]=M3; CAPU[4]=M4; for(int k=5;k<16;k++){ long long s=1; for(int r=0;r<NRC;r++) if(cls[r]&&r!=WIN) s+= cls[r]<CAPU[k-1]?cls[r]:CAPU[k-1]; CAPU[k]=s; }
  capr[1]=m1r; capr[2]=m2r; capr[3]=m3r;
  for(int k=4;k<16;k++){ for(int r=0;r<NRC;r++) capbig[k][r]= cls[r]<CAPU[k]?cls[r]:(int)CAPU[k]; capbig[k][WIN]=1; capr[k]=capbig[k]; }
  free(S); free(buf); }
// ---------- search
static long long soft_dl=(1LL<<62), BUD[16], work=0; static int ORD=0;
static inline long long now_us(void){ struct timespec ts; clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&ts); return ts.tv_sec*1000000LL+ts.tv_nsec/1000; }   // soft budgets (strategy search only; never used in refutations) and candidate ordering
// R4 (search mode only): in a cell that is solvable with j guesses, every symbol set occurs at most PI[j] times (known-symbol-set capacity, see perm_cap.c).
static int PI[16], *sid, nsid=0, *r4stamp, r4cur=0; static uint16_t *r4cnt; static long long st_r4=0;
static void build_sid(void){ sid=malloc(sizeof(int)*N); uint32_t *ms=malloc(sizeof(uint32_t)*N); for(int s=0;s<N;s++){ int j; for(j=0;j<nsid;j++) if(ms[j]==cmask[s]) break; if(j==nsid) ms[nsid++]=cmask[s]; sid[s]=j; } free(ms);
  r4stamp=calloc((size_t)NRC*nsid,sizeof(int)); r4cnt=calloc((size_t)NRC*nsid,sizeof(uint16_t)); }
static int r4_ok(const int*S,int n,int g,int j){ int lim=PI[j]; const uint8_t*row=fb+(size_t)g*N; r4cur++;
  for(int i=0;i<n;i++){ int q=row[S[i]]; if(q==WIN) continue; int ix=q*nsid+sid[S[i]]; if(r4stamp[ix]!=r4cur){ r4stamp[ix]=r4cur; r4cnt[ix]=0; } if(++r4cnt[ix]>lim) return 0; } return 1; }
static int NTRY[16]; static double TLIMIT=1e18; static int timed_out=0; static clock_t t0; static int KTOP=0;
static long long st_nodes[16], st_tried[16], st_feas[16], st_pruned[16], st_s2=0, st_s2hit=0, st_c3hit=0, st_c3put=0;
typedef struct { uint64_t key; int g; } Cand; static int cmpc(const void*a,const void*b){ uint64_t x=((const Cand*)a)->key,y=((const Cand*)b)->key; return x<y?-1:x>y; }
typedef struct { int g; int nch; uint8_t resp[NRMAX]; int child[NRMAX]; } Node;
static Node *nodes; static int nnodes=0, capnodes=0;
static int new_node(int g){ if(nnodes==capnodes){ capnodes=capnodes?capnodes*2:1<<16; nodes=realloc(nodes,sizeof(Node)*capnodes); } nodes[nnodes].g=g; nodes[nnodes].nch=0; return nnodes++; }
static int *bufS[16]; static Cand *cands[16]; static int *allg; static FILE *cert=NULL;
static uint64_t hash16(const uint16_t*k,int n){ uint64_t h=1469598103934665603ULL; for(int i=0;i<n;i++){ h^=k[i]; h*=1099511628211ULL; h^=h>>29; } return h; }
// cache for 2-guess states: exact key (sorted set), value = separating guess or -1
#define C2N 24
typedef struct { uint16_t k[C2N]; int16_t n; int g; } C2; static C2 *c2tab; static uint64_t c2mask;
static int find_sep(const int*S,int n){
  for(int t=0;t<n;t++){ int g=S[t]; const uint8_t*row=fb+(size_t)g*N; uint64_t seen=0; int ok=1; for(int i=0;i<n;i++){ uint64_t b=1ULL<<row[S[i]]; if(seen&b){ ok=0; break; } seen|=b; } if(ok) return g; }
  for(int g=0;g<N;g++){ const uint8_t*row=fb+(size_t)g*N; uint64_t seen=0; int ok=1; for(int i=0;i<n;i++){ uint64_t b=1ULL<<row[S[i]]; if(seen&b){ ok=0; break; } seen|=b; } if(ok) return g; }
  return -1; }
static int sep_cached(const int*S,int n){ st_s2++; work++;
  if(n>C2N){ work+=((long long)N*n)>>18; return find_sep(S,n); }
  uint16_t k[C2N]; for(int i=0;i<n;i++) k[i]=(uint16_t)S[i]; uint64_t h=hash16(k,n)&c2mask; C2*e=&c2tab[h];
  if(e->n==n && memcmp(e->k,k,sizeof(uint16_t)*n)==0){ st_s2hit++; return e->g; }
  work+=((long long)N*n)>>18; int g=find_sep(S,n); memcpy(e->k,k,sizeof(uint16_t)*n); e->n=n; e->g=g; return g; }
static int node2(const int*S,int n,int g){ int id=new_node(g); for(int i=0;i<n;i++) if(S[i]!=g){ int ch=new_node(S[i]); nodes[id].resp[nodes[id].nch]=FB(g,S[i]); nodes[id].child[nodes[id].nch++]=ch; } return id; }
// cache for 3-guess states: exact key, value 0 = unsolvable, 1 = solvable with witness guess
typedef struct { uint64_t h; uint32_t off; int32_t n; int32_t g; int8_t val; } C3; static C3 *c3tab; static uint64_t c3mask; static uint16_t *arena; static size_t arena_used=0, arena_cap=0; static uint16_t *k3tmp;
static int c3_get(const int*S,int n,int *gw){ for(int i=0;i<n;i++) k3tmp[i]=(uint16_t)S[i]; uint64_t h=hash16(k3tmp,n); C3*e=&c3tab[h&c3mask];
  if(e->n==n && e->h==h && memcmp(arena+e->off,k3tmp,sizeof(uint16_t)*n)==0){ st_c3hit++; *gw=e->g; return e->val; } return -1; }
static void c3_put(const int*S,int n,int val,int gw){ if(arena_used+n>arena_cap) return; for(int i=0;i<n;i++) k3tmp[i]=(uint16_t)S[i]; uint64_t h=hash16(k3tmp,n); C3*e=&c3tab[h&c3mask];
  if(e->n>0) return;                         // keep the first entry of a slot (no eviction: arena is append-only)
  memcpy(arena+arena_used,k3tmp,sizeof(uint16_t)*n); e->h=h; e->off=(uint32_t)arena_used; e->n=n; e->g=gw; e->val=(int8_t)val; arena_used+=n; st_c3put++; }
static int solve(const int*S,int n,int k);
static int try_guess(const int*S,int n,int k,int g,int *badq){   // all cells of g on S solvable with k-1 guesses? returns node id or -1
  const uint8_t*row=fb+(size_t)g*N; int cnt[NRC]={0},off[NRC],pos[NRC]; int *buf=bufS[k]; const int*cap=capr[k-1];
  for(int i=0;i<n;i++) cnt[row[S[i]]]++; int o=0; for(int q=0;q<NRC;q++){ off[q]=o; pos[q]=o; o+=cnt[q]; }
  for(int i=0;i<n;i++) buf[pos[row[S[i]]]++]=S[i];
  const int*den=(ORD&&k-1>=3)?m3r:cap;
  int order[NRC],no=0; long long tk[NRC]; for(int q=0;q<NRC;q++) if(cnt[q]&&q!=WIN){ order[no++]=q; tk[q]=((long long)cnt[q]<<20)/den[q]; }
  for(int a=1;a<no;a++){ int v=order[a],b=a-1; while(b>=0&&tk[order[b]]<tk[v]){ order[b+1]=order[b]; b--; } order[b+1]=v; }   // tightest cell first
  int save=nnodes; int id=new_node(g);
  for(int a=0;a<no;a++){ int q=order[a]; long long old=soft_dl; if(k-1>=4){ long long d=now_us()+BUD[k-1]; if(d<soft_dl) soft_dl=d; }
    int ch=solve(buf+off[q],cnt[q],k-1); soft_dl=old; if(ch<0){ nnodes=save; if(badq) *badq=q; return -1; }
    nodes[id].resp[nodes[id].nch]=q; nodes[id].child[nodes[id].nch++]=ch; }
  return id; }
static int solve(const int*S,int n,int k){
  st_nodes[k]++;
  if(n==1) return new_node(S[0]);
  if(k<=1) return -1;
  if(n<=nresp){ int g=sep_cached(S,n); if(g>=0) return node2(S,n,g); }
  if(k==2) return -1;
  if((long long)n>CAPU[k]) return -1;
  if(timed_out) return -1;
  if(soft_dl<(1LL<<59)&&now_us()>=soft_dl) return -1;   // soft budget exhausted: give up (not a refutation, nothing is cached)
  if((st_nodes[3]&127)==0 && (double)(clock()-t0)/CLOCKS_PER_SEC>TLIMIT){ timed_out=1; return -1; }
  if(k==3){ int gw; int c=c3_get(S,n,&gw); if(c==0) return -1; if(c==1){ int id=try_guess(S,n,3,gw,NULL); if(id>=0) return id; } }
  Cand*cl=cands[k]; int nc=0; const int*cap=capr[k-1]; const int*CL=(k==KTOP-1)?reps3:allg; int ncl=(k==KTOP-1)?nreps3:N; char cb[P+1];
  for(int ci=0;ci<ncl;ci++){ int g=CL[ci]; int cnt[NRC]; memset(cnt,0,sizeof cnt); const uint8_t*row=fb+(size_t)g*N; int bad=-1;
    for(int i=0;i<n;i++){ int q=row[S[i]]; if(++cnt[q]>cap[q]){ bad=q; break; } }
    if(bad>=0){ st_pruned[k]++; if(cert&&k==KTOP-1){ code_str(g,cb); fprintf(cert,"  %s %dA%dB S\n",cb,bad/(P+1),bad%(P+1)); } continue; }
    uint64_t mx=0,ss=0; int qm=0; for(int q=0;q<NRC;q++){ if(q==WIN) continue; uint64_t c=cnt[q]; if(c>mx){ mx=c; qm=q; } ss+=c*c; }
    if(mx==(uint64_t)n){ st_pruned[k]++; if(cert&&k==KTOP-1){ code_str(g,cb); fprintf(cert,"  %s %dA%dB N\n",cb,qm/(P+1),qm%(P+1)); } continue; }   // R3: non-splitting
    if(ORD){ const int*den=(k-1>=3)?m3r:cap; uint64_t tt=0; for(int q=0;q<NRC;q++) if(cnt[q]&&q!=WIN){ uint64_t t=((uint64_t)cnt[q]<<16)/den[q]; if(t>tt) tt=t; } cl[nc].key=(tt<<40)|ss; } else
    cl[nc].key=(mx<<40)|ss; cl[nc].g=g; nc++; }
  st_feas[k]+=nc; work+=((long long)ncl*n)>>16;
  if(nc) qsort(cl,nc,sizeof(Cand),cmpc);
  int lim=(NTRY[k]>0&&NTRY[k]<nc)?NTRY[k]:nc;
  for(int c=0;c<lim;c++){ if(soft_dl<(1LL<<59)&&(c&7)==0&&now_us()>=soft_dl) return -1; int g=cl[c].g;
    if(ORD&&sid&&PI[k-1]<n){ work+=n>>12; if(!r4_ok(S,n,g,k-1)){ st_r4++; continue; } }
    st_tried[k]++; int badq=-1; int id=try_guess(S,n,k,g,&badq);
    if(id>=0){ if(k==3) c3_put(S,n,1,g); return id; }
    if(timed_out) return -1;
    if(cert&&k==KTOP-1){ code_str(g,cb); fprintf(cert,"  %s %dA%dB D\n",cb,badq/(P+1),badq%(P+1)); } }
  if(k==3 && lim==nc && !timed_out) c3_put(S,n,0,-1);
  return -1; }
// Solv_K of a class of the first guess; returns node id or -1.  second guesses: orbit representatives in [g2lo,g2hi)
static int verbose=1;
static int solve_class(int r1,int K,int g2lo,int g2hi){
  int *S1=malloc(sizeof(int)*N); int n1=0; for(int s=0;s<N;s++) if(FB(0,s)==r1) S1[n1++]=s; int res=-1; char cb[P+1];
  if(n1==1){ res=new_node(S1[0]); goto done; }
  if(K<=1) goto done;
  if(n1<=nresp){ int g=sep_cached(S1,n1); if(g>=0){ res=node2(S1,n1,g); goto done; } }
  if(K==2) goto done;
  if((long long)n1>CAPU[K]) goto done;
  KTOP=K;
  { Cand *g2c=malloc(sizeof(Cand)*norb); int *buf=malloc(sizeof(int)*N);
    for(int o=0;o<norb;o++){ int g=orb[o]; int cnt[NRC]={0}; for(int i=0;i<n1;i++) cnt[FB(g,S1[i])]++; uint64_t mx=0,ss=0; for(int q=0;q<NRC;q++){ if(q==WIN) continue; if((uint64_t)cnt[q]>mx) mx=cnt[q]; ss+=(uint64_t)cnt[q]*cnt[q]; } g2c[o].key=(mx<<40)|ss; g2c[o].g=g; }
    qsort(g2c,norb,sizeof(Cand),cmpc);
    for(int o=g2lo;o<norb&&o<g2hi&&res<0&&!timed_out;o++){ int g2=g2c[o].g; code_str(g2,cb); clock_t tg=clock(); int mxb=(int)(g2c[o].key>>40);
      int cnt[NRC]={0},off[NRC],pos[NRC]; const uint8_t*row=fb+(size_t)g2*N; const int*cap=capr[K-1];
      for(int i=0;i<n1;i++) cnt[row[S1[i]]]++; int oo=0; for(int q=0;q<NRC;q++){ off[q]=oo; pos[q]=oo; oo+=cnt[q]; }
      for(int i=0;i<n1;i++) buf[pos[row[S1[i]]]++]=S1[i];
      int badq=-1; char why='D';
      if(mxb==n1){ for(int q=0;q<NRC;q++) if(q!=WIN&&cnt[q]==n1) badq=q; why='N'; }
      else for(int q=0;q<NRC;q++) if(q!=WIN&&cnt[q]>cap[q]){ badq=q; why='S'; break; }
      long long a3=st_nodes[3], aP=st_pruned[K-1], aT=st_tried[K-1], aS=st_s2; int id=-1; nstab3=0; nreps3=0;
      if(badq<0){ build_reps3(g2);
        int order[NRC],no=0; long long tk[NRC]; for(int q=0;q<NRC;q++) if(cnt[q]&&q!=WIN){ order[no++]=q; tk[q]=((long long)cnt[q]<<20)/cap[q]; }
        for(int a=1;a<no;a++){ int v=order[a],b=a-1; while(b>=0&&tk[order[b]]<tk[v]){ order[b+1]=order[b]; b--; } order[b+1]=v; }
        int save=nnodes; id=new_node(g2);
        for(int a=0;a<no;a++){ int q=order[a]; if(getenv("ONLYCELL")&&q!=atoi(getenv("ONLYCELL"))) continue;   // diagnostic: look at one cell only
          if(cert) fprintf(cert,"G2 %s |Stab|=%d reps3=%d BUCKET %dA%dB SIZE %d\n",cb,nstab3,nreps3,q/(P+1),q%(P+1),cnt[q]);
          clock_t tq=clock(); soft_dl=(BUD[K-1]<(1LL<<59))?now_us()+BUD[K-1]:(1LL<<62); int ch=solve(buf+off[q],cnt[q],K-1); soft_dl=(1LL<<62);
          if(verbose&&(BUD[K-1]<(1LL<<59)||getenv("CELLLOG"))){ printf("    %s cell %dA%dB (%d): %s (%.1fs)\n",cb,q/(P+1),q%(P+1),cnt[q],ch>=0?"solved":"not solved",(double)(clock()-tq)/CLOCKS_PER_SEC); fflush(stdout); }
          if(cert){ fprintf(cert,"END %s %dA%dB %s\n",cb,q/(P+1),q%(P+1),ch>=0?"SOLVED":(timed_out?"TIMEOUT":"REFUTED")); fflush(cert); }
          if(ch<0){ badq=q; nnodes=save; id=-1; break; } nodes[id].resp[nodes[id].nch]=q; nodes[id].child[nodes[id].nch++]=ch; } }
      double el=(double)(clock()-tg)/CLOCKS_PER_SEC;
      if(id>=0){ res=id; if(verbose) printf("  g2[%d]=%s maxcell=%d |Stab|=%d reps3=%d : ALL CELLS SOLVED (%.1fs)\n",o,cb,mxb,nstab3,nreps3,el); }
      else if(verbose) printf("  g2[%d]=%s maxcell=%d |Stab|=%d reps3=%d : %s via cell %dA%dB (%d) [%c]; g3 pruned %lld, g3 searched %lld, k3-nodes %lld, sep-tests %lld (%.1fs)\n",o,cb,mxb,nstab3,nreps3,timed_out?"TIMEOUT":(BUD[K-1]<(1LL<<59)&&why=='D'?"gave up (budget)":"refuted"),badq/(P+1),badq%(P+1),cnt[badq],why,st_pruned[K-1]-aP,st_tried[K-1]-aT,st_nodes[3]-a3,st_s2-aS,el);
      fflush(stdout); }
    free(g2c); free(buf); }
done: free(S1); return res; }
static void dump(FILE*f,int id,int depth){ char b[P+1]; code_str(nodes[id].g,b); fprintf(f,"%d %d %s %d",id,depth,b,nodes[id].nch);
  for(int i=0;i<nodes[id].nch;i++) fprintf(f," %dA%dB:%d",nodes[id].resp[i]/(P+1),nodes[id].resp[i]%(P+1),nodes[id].child[i]); fprintf(f,"\n");
  for(int i=0;i<nodes[id].nch;i++) dump(f,nodes[id].child[i],depth+1); }
static void class_order(int*order,int*no){ *no=0; for(int q=0;q<NRC;q++) if(cls[q]&&q!=WIN) order[(*no)++]=q;
  for(int a=1;a<*no;a++){ int v=order[a],b=a-1; while(b>=0&&cls[order[b]]<cls[v]){ order[b+1]=order[b]; b--; } order[b+1]=v; } }
static void print_stats(int K){ for(int q=K;q>=3;q--) printf("  level k=%d: nodes %lld, pruned %lld, feasible %lld, tried %lld\n",q,st_nodes[q],st_pruned[q],st_feas[q],st_tried[q]);
  printf("  separation tests %lld (cache hits %lld); 3-guess cache: stored %lld, hits %lld\n",st_s2,st_s2hit,st_c3put,st_c3hit); }
int main(int argc,char**argv){
  if(argc<2){ fprintf(stderr,"usage: abpc info | value [tlimit] | class A B K ntryHi ntryLo tlimit [g2lo g2hi [cert [tree]]] | strategy D ntryHi ntryLo tlimit tree | search D B4 B5 rounds tlimit tree\n"); return 1; }
  setup(); build_sym(); build_caps();
  allg=malloc(sizeof(int)*N); for(int g=0;g<N;g++) allg[g]=g; reps3=malloc(sizeof(int)*N);
  for(int q=0;q<16;q++){ bufS[q]=malloc(sizeof(int)*N); cands[q]=malloc(sizeof(Cand)*N); }
  { int b2=getenv("C2BITS")?atoi(getenv("C2BITS")):20, b3=getenv("C3BITS")?atoi(getenv("C3BITS")):20; c2tab=calloc((size_t)1<<b2,sizeof(C2)); c2mask=((uint64_t)1<<b2)-1; c3tab=calloc((size_t)1<<b3,sizeof(C3)); c3mask=((uint64_t)1<<b3)-1;
    arena_cap=(size_t)(getenv("ARENA_M")?atoi(getenv("ARENA_M")):64)<<20; arena=malloc(sizeof(uint16_t)*arena_cap); k3tmp=malloc(sizeof(uint16_t)*N); }
  printf("AB(%d,%d): N=%d, responses=%d, |Stab(g1)|=%d, 2nd-guess orbits=%d, M(2)=%d M(3)=%lld M(4)=%lld M(5)<=%lld M(6)<=%lld M(7)<=%lld\n",P,C,N,nresp,nelem,norb,nresp,CAPU[3],CAPU[4],CAPU[5],CAPU[6],CAPU[7]);
  t0=clock(); for(int k=0;k<16;k++){ BUD[k]=1LL<<60; PI[k]=1<<30; }
  if(P==5&&getenv("R4")){ PI[1]=1; PI[2]=5; PI[3]=19; PI[4]=60; build_sid(); }   // values from perm_cap.c; used only by the budgeted search
  if(!strcmp(argv[1],"info")){ printf("resp size m2 m3\n"); for(int r=0;r<NRC;r++) if(cls[r]) printf("%dA%dB %d %d %d\n",r/(P+1),r%(P+1),cls[r],m2r[r],m3r[r]); return 0; }
  if(!strcmp(argv[1],"value")){ if(argc>2) TLIMIT=atof(argv[2]); verbose=0; int order[NRC],no; class_order(order,&no);
    for(int D=1;D<16;D++){ if((long long)N>CAPU[D]){ printf("  D=%d impossible: N > M(%d) bound %lld  [capacity]\n",D,D,CAPU[D]); continue; }
      int ok=1; clock_t td=clock(); nnodes=0; int root=new_node(0);
      for(int a=0;a<no&&ok;a++){ int r=order[a]; int ch=solve_class(r,D-1,0,1<<30);
        if(ch<0){ ok=0; printf("  D=%d %s: class %dA%dB (size %d) %s in %d guesses  (%.1fs)\n",D,timed_out?"UNDECIDED (timeout)":"impossible",r/(P+1),r%(P+1),cls[r],timed_out?"not decided":"not solvable",D-1,(double)(clock()-td)/CLOCKS_PER_SEC); }
        else { nodes[root].resp[nodes[root].nch]=r; nodes[root].child[nodes[root].nch++]=ch; } }
      fflush(stdout); if(timed_out) return 2;
      if(ok){ printf("  D=%d possible (%.1fs)\nRESULT ab(%d,%d) = %d   [total %.1fs]\n",D,(double)(clock()-td)/CLOCKS_PER_SEC,P,C,D,(double)(clock()-t0)/CLOCKS_PER_SEC);
        if(argc>3){ FILE*f=fopen(argv[3],"w"); fprintf(f,"# AB(%d,%d) strategy tree, worst case %d guesses. lines: id depth guess nchild resp:child ...\n",P,C,D); dump(f,root,1); fclose(f); } break; } }
    return 0; }
  if(!strcmp(argv[1],"class")){ int cA=atoi(argv[2]),cB=atoi(argv[3]),K=atoi(argv[4]); NTRY[K-1]=atoi(argv[5]); NTRY[K-2]=atoi(argv[6]); TLIMIT=atof(argv[7]);
    int g2lo=argc>9?atoi(argv[8]):0, g2hi=argc>9?atoi(argv[9]):1<<30; if(argc>10&&strcmp(argv[10],"-")){ cert=fopen(argv[10],"w"); fprintf(cert,"# AB(%d,%d) refutation log: class %dA%dB of the first guess, %d guesses left. line '  g3 r3 X': X=S cell exceeds its exact capacity, X=N guess does not split the cell, X=D cell proved unsolvable by exhaustive search\n",P,C,cA,cB,K); }
    int r1=cA*(P+1)+cB; int id=-1; int budg=getenv("BUD4")!=NULL;   // BUD4/BUD5 (ms) and ROUNDS in the environment: budgeted (incomplete) search for a tree of this class
    if(budg){ ORD=1; long long B4=atoll(getenv("BUD4")), B5=getenv("BUD5")?atoll(getenv("BUD5")):B4*20; int R=getenv("ROUNDS")?atoi(getenv("ROUNDS")):1;
      for(int rd=0;rd<R&&id<0&&!timed_out;rd++){ BUD[4]=1000*B4<<(2*rd); BUD[5]=1000*B5<<(2*rd); for(int k=6;k<16;k++) BUD[k]=BUD[k-1]*16; printf("round %d\n",rd+1); fflush(stdout); id=solve_class(r1,K,g2lo,g2hi); } }
    else { if(getenv("ORDR4")) ORD=1; id=solve_class(r1,K,g2lo,g2hi); }
    int exh= !budg&&NTRY[K-1]<=0&&NTRY[K-2]<=0&&g2lo==0&&g2hi>=norb;
    printf("RESULT AB(%d,%d) class %dA%dB (size %d) with %d guesses left: %s   total %.1fs\n",P,C,cA,cB,cls[r1],K, id>=0?"SOLVABLE":(timed_out?"TIMEOUT (inconclusive)":(exh?"REFUTED (exhaustive)":"no solution in the searched part")),(double)(clock()-t0)/CLOCKS_PER_SEC);
    print_stats(K); if(cert) fclose(cert);
    if(id>=0&&argc>11){ FILE*f=fopen(argv[11],"w"); fprintf(f,"# AB(%d,%d) class %dA%dB after the first guess; lines: id depth guess nchild resp:child ...\n",P,C,cA,cB); dump(f,id,2); fclose(f); }
    return id>=0?0:(timed_out?2:1); }
  if(!strcmp(argv[1],"strategy")){ int D=atoi(argv[2]); for(int k=0;k<16;k++) NTRY[k]=0; if(D>=3) NTRY[D-2]=atoi(argv[3]); if(D>=4) NTRY[D-3]=atoi(argv[4]); TLIMIT=atof(argv[5]); verbose=0;
    int order[NRC],no; class_order(order,&no); int root=new_node(0); int ok=1;
    for(int a=0;a<no&&ok;a++){ int r=order[a]; clock_t tc=clock(); int ch=solve_class(r,D-1,0,1<<30);
      printf("  class %dA%dB size %d : %s (%.1fs)\n",r/(P+1),r%(P+1),cls[r],ch>=0?"solved":(timed_out?"TIMEOUT":"not found"),(double)(clock()-tc)/CLOCKS_PER_SEC); fflush(stdout);
      if(ch<0){ ok=0; break; } nodes[root].resp[nodes[root].nch]=r; nodes[root].child[nodes[root].nch++]=ch; }
    printf("RESULT AB(%d,%d) depth-%d strategy: %s, nodes %d, total %.1fs\n",P,C,D,ok?"FOUND":"not found",nnodes,(double)(clock()-t0)/CLOCKS_PER_SEC);
    if(ok){ FILE*f=fopen(argv[6],"w"); fprintf(f,"# AB(%d,%d) strategy tree, worst case <= %d guesses. lines: id depth guess nchild resp:child ...\n",P,C,D); dump(f,root,1); fclose(f); }
    return ok?0:1; }
  if(!strcmp(argv[1],"search")){ int D=atoi(argv[2]); long long B4=atoll(argv[3]), B5=atoll(argv[4]); int rounds=atoi(argv[5]); TLIMIT=atof(argv[6]); verbose=1; ORD=1;
    for(int k=0;k<16;k++) NTRY[k]=0; int order[NRC],no; class_order(order,&no); int root=new_node(0); int ok=1;
    for(int a=0;a<no&&ok;a++){ int r=order[a]; clock_t tc=clock(); int ch=-1, rd=0;
      for(rd=0;rd<rounds&&ch<0&&!timed_out;rd++){ BUD[4]=1000*B4<<(2*rd); BUD[5]=1000*B5<<(2*rd); for(int k=6;k<16;k++) BUD[k]=BUD[k-1]*16; ch=solve_class(r,D-1,0,1<<30); }
      printf("  class %dA%dB size %d : %s in round %d (%.1fs)\n",r/(P+1),r%(P+1),cls[r],ch>=0?"solved":(timed_out?"TIMEOUT":"not found"),rd,(double)(clock()-tc)/CLOCKS_PER_SEC); fflush(stdout);
      if(ch<0){ ok=0; break; } nodes[root].resp[nodes[root].nch]=r; nodes[root].child[nodes[root].nch++]=ch; }
    printf("RESULT AB(%d,%d) depth-%d strategy: %s, nodes %d, total %.1fs\n",P,C,D,ok?"FOUND":"not found",nnodes,(double)(clock()-t0)/CLOCKS_PER_SEC); print_stats(D-1);
    if(ok){ FILE*f=fopen(argv[7],"w"); fprintf(f,"# AB(%d,%d) strategy tree, worst case <= %d guesses. lines: id depth guess nchild resp:child ...\n",P,C,D); dump(f,root,1); fclose(f); }
    return ok?0:1; }
  return 1; }
