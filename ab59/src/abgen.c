// Generic exact worst-case solver for the Generalized AB game AB(p,c) (compile with -DP=p -DC=c).
// Computes ab(p,c) = min over strategies of the worst-case number of guesses (winning guess included)
// by iterative deepening on D: "is every class of the first guess solvable within D-1 further guesses?"
// Pruning (all sound): first guess fixed (transitivity); second guess up to Stab(g1);
// exact capacities m_2(r), m_3(r), M(4); naive geometric capacities above.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#ifndef P
#define P 4
#endif
#ifndef C
#define C 10
#endif
#define NRC ((P+1)*(P+1))
#define WIN (P*(P+1))
static int N; static uint8_t (*code)[P]; static uint32_t *cmask; static uint8_t *fb; static int *keytab; static int KT=1;
#define FB(g,s) (fb[(size_t)(g)*N+(s)])
static int key_of(const uint8_t*c){ int k=0; for(int i=0;i<P;i++) k=k*(C+1)+c[i]; return k; }
static void gen_rec(uint8_t*c,int pos,uint32_t m,int *n){ if(pos==P){ if(code){ memcpy(code[*n],c,P); cmask[*n]=m; keytab[key_of(c)]=*n; } (*n)++; return; }
  for(int s=1;s<=C;s++) if(!(m>>s&1)){ c[pos]=s; gen_rec(c,pos+1,m|1u<<s,n); } }
static void setup(void){ uint8_t c[P]; int n=0; gen_rec(c,0,0,&n); N=n; for(int i=0;i<P;i++) KT*=(C+1);
  code=malloc(sizeof(uint8_t[P])*N); cmask=malloc(sizeof(uint32_t)*N); keytab=malloc(sizeof(int)*KT); n=0; gen_rec(c,0,0,&n);
  fb=malloc((size_t)N*N);
  for(int g=0;g<N;g++) for(int s=0;s<N;s++){ int A=0; for(int i=0;i<P;i++) A+=code[g][i]==code[s][i]; int cm=__builtin_popcount(cmask[g]&cmask[s]); FB(g,s)=A*(P+1)+(cm-A); } }
static int next_perm(int*a,int n){ int i=n-2; while(i>=0&&a[i]>=a[i+1]) i--; if(i<0) return 0; int j=n-1; while(a[j]<=a[i]) j--; int t=a[i];a[i]=a[j];a[j]=t; for(int l=i+1,r=n-1;l<r;l++,r--){ t=a[l];a[l]=a[r];a[r]=t; } return 1; }
static int *orb; static int norb=0;
static void second_guess_reps(void){ // orbit representatives of guesses under Stab(g1), g1 = code 0 = (1,2,...,P)
  int *rep=malloc(sizeof(int)*N); for(int g=0;g<N;g++) rep[g]=g;
  int U=C-P; if(U>6) U=6;            // permute at most 6 of the unused symbols (a subgroup: still sound)
  int pi[P]; for(int i=0;i<P;i++) pi[i]=i;
  do{ int ta[8]; for(int i=0;i<8;i++) ta[i]=i;
    do{ for(int g=0;g<N;g++){ uint8_t c[P]; for(int i=0;i<P;i++){ int s=code[g][i]; c[pi[i]] = s<=P ? pi[s-1]+1 : (s-P-1<U ? P+1+ta[s-P-1] : s); } int v=keytab[key_of(c)]; if(v<rep[g]) rep[g]=v; }
    }while(next_perm(ta,U));
  }while(next_perm(pi,P));
  // rep[g] is the minimum of images under generators applied once to g (= orbit minimum, since we enumerated the whole group)
  orb=malloc(sizeof(int)*N); for(int g=0;g<N;g++) if(rep[g]==g) orb[norb++]=g; free(rep); }
static int cls[NRC], m1r[NRC], m2r[NRC], m3r[NRC], m4r[NRC], capbig[16][NRC]; static int *capr[16]; static long long CAPU[16];
static uint64_t *seenb; static uint8_t *dead2;
static long long st_nodes[16], st_s2=0;
static int maxdistinct(const int*S,int n){ if(n<=1) return n; memset(seenb,0,sizeof(uint64_t)*N);
  for(int i=0;i<n;i++){ const uint8_t*row=fb+(size_t)S[i]*N; for(int g=0;g<N;g++) seenb[g]|=1ULL<<row[g]; }
  int mx=0; for(int g=0;g<N;g++){ int c=__builtin_popcountll(seenb[g]); if(c>mx) mx=c; } return mx; }
static int solve2(const int*S,int n){ st_s2++; memset(seenb,0,sizeof(uint64_t)*N); memset(dead2,0,N);
  for(int i=0;i<n;i++){ const uint8_t*row=fb+(size_t)S[i]*N; for(int g=0;g<N;g++){ uint64_t b=1ULL<<row[g]; dead2[g]|=(seenb[g]&b)!=0; seenb[g]|=b; } }
  for(int g=0;g<N;g++) if(!dead2[g]) return 1; return 0; }
typedef struct{ uint64_t key; int g; } Cand; static int cmpc(const void*a,const void*b){ uint64_t x=((const Cand*)a)->key,y=((const Cand*)b)->key; return x<y?-1:x>y; }
static int *bufS[16]; static Cand *cands[16]; static int KTOP; static int *allg; static int nresp=0;
static int solve(const int*S,int n,int k){
  if(n==0) return 1; if(k<=0) return 0; st_nodes[k]++;
  if(n==1) return 1; if(k==1) return 0;
  if((long long)n>CAPU[k]) return 0;
  if(n<=nresp){ if(solve2(S,n)) return 1; }
  if(k==2) return 0;
  Cand*cl=cands[k]; int nc=0; const int*cap=capr[k-1]; const int*CL=(k==KTOP)?orb:allg; int ncl=(k==KTOP)?norb:N;
  for(int ci=0;ci<ncl;ci++){ int g=CL[ci]; int cnt[NRC]; memset(cnt,0,sizeof cnt); const uint8_t*row=fb+(size_t)g*N; int bad=0;
    for(int i=0;i<n;i++){ int q=row[S[i]]; if(++cnt[q]>cap[q]){ bad=1; break; } }
    if(bad) continue; uint64_t mx=0,ss=0; for(int q=0;q<NRC;q++){ if(q==WIN) continue; uint64_t c=cnt[q]; if(c>mx) mx=c; ss+=c*c; }
    if(mx==(uint64_t)n) continue;                 // guess does not split S at all (and is not in S): useless, never needed in a shortest strategy
    cl[nc].key=(mx<<40)|ss; cl[nc].g=g; nc++; }
  if(!nc) return 0; qsort(cl,nc,sizeof(Cand),cmpc); int*buf=bufS[k];
  for(int c=0;c<nc;c++){ int g=cl[c].g; const uint8_t*row=fb+(size_t)g*N; int cnt[NRC]={0},off[NRC],pos[NRC];
    for(int i=0;i<n;i++) cnt[row[S[i]]]++; int o=0; for(int q=0;q<NRC;q++){ off[q]=o; pos[q]=o; o+=cnt[q]; }
    for(int i=0;i<n;i++) buf[pos[row[S[i]]]++]=S[i];
    int order[NRC],no=0; for(int q=0;q<NRC;q++) if(cnt[q]&&q!=WIN) order[no++]=q;
    for(int a=1;a<no;a++){ int v=order[a],b=a-1; while(b>=0&&cnt[order[b]]<cnt[v]){ order[b+1]=order[b]; b--; } order[b+1]=v; }
    int ok=1; for(int a=0;a<no;a++){ int q=order[a]; if(!solve(buf+off[q],cnt[q],k-1)){ ok=0; break; } }
    if(ok) return 1; }
  return 0; }
int main(void){ clock_t t0=clock(); setup(); second_guess_reps();
  seenb=malloc(sizeof(uint64_t)*N); dead2=malloc(N); allg=malloc(sizeof(int)*N); for(int g=0;g<N;g++) allg[g]=g;
  for(int q=0;q<16;q++){ bufS[q]=malloc(sizeof(int)*N); cands[q]=malloc(sizeof(Cand)*N); }
  for(int s=0;s<N;s++) cls[FB(0,s)]++; for(int r=0;r<NRC;r++) if(cls[r]) nresp++;
  long long M3=1,M4=1; int *S=malloc(sizeof(int)*N), *buf=malloc(sizeof(int)*N);
  for(int r=0;r<NRC;r++){ m1r[r]=cls[r]?1:0; if(!cls[r]) continue; if(r==WIN){ m2r[r]=m3r[r]=m4r[r]=1; continue; }
    int n=0; for(int s=0;s<N;s++) if(FB(0,s)==r) S[n++]=s; m2r[r]=maxdistinct(S,n); M3+=m2r[r]; int m3=0;
    for(int o=0;o<norb;o++){ int g=orb[o]; int cnt[NRC]={0},off[NRC],pos[NRC]; const uint8_t*row=fb+(size_t)g*N;
      for(int i=0;i<n;i++) cnt[row[S[i]]]++; int oo=0; for(int q=0;q<NRC;q++){ off[q]=oo; pos[q]=oo; oo+=cnt[q]; }
      for(int i=0;i<n;i++) buf[pos[row[S[i]]]++]=S[i];
      int tot=0; for(int q=0;q<NRC;q++) if(cnt[q]) tot+=(q==WIN)?cnt[q]:maxdistinct(buf+off[q],cnt[q]); if(tot>m3) m3=tot; }
    m3r[r]=m3; M4+=m3; }
  CAPU[1]=1; CAPU[2]=nresp; CAPU[3]=M3; CAPU[4]=M4; for(int k=5;k<16;k++){ long long s=1; for(int r=0;r<NRC;r++) if(cls[r]&&r!=WIN) s+= cls[r]<CAPU[k-1]?cls[r]:CAPU[k-1]; CAPU[k]=s; }
  for(int r=0;r<NRC;r++) if(cls[r]&&r!=WIN) m4r[r]=cls[r]<M4?cls[r]:(int)M4;
  capr[1]=m1r; capr[2]=m2r; capr[3]=m3r; capr[4]=m4r;
  for(int k=5;k<16;k++){ for(int r=0;r<NRC;r++) capbig[k][r]= cls[r]<CAPU[k]?cls[r]:(int)CAPU[k]; capr[k]=capbig[k]; }
  printf("AB(%d,%d): N=%d, responses=%d, 2nd-guess orbits=%d, M(2)=%d M(3)=%lld M(4)=%lld M(5)<=%lld M(6)<=%lld\n",P,C,N,nresp,norb,nresp,M3,M4,CAPU[5],CAPU[6]);
  int order[NRC],no=0; for(int q=0;q<NRC;q++) if(cls[q]&&q!=WIN) order[no++]=q;
  for(int a=1;a<no;a++){ int v=order[a],b=a-1; while(b>=0&&cls[order[b]]<cls[v]){ order[b+1]=order[b]; b--; } order[b+1]=v; }
  for(int D=1;D<16;D++){ if((long long)N>CAPU[D]){ printf("  D=%d impossible: N > M(%d) bound %lld\n",D,D,CAPU[D]); continue; }
    int ok=1; KTOP=D-1; clock_t td=clock();
    for(int a=0;a<no&&ok;a++){ int r=order[a]; int n=0; for(int s=0;s<N;s++) if(FB(0,s)==r) S[n++]=s;
      if(!solve(S,n,D-1)){ ok=0; printf("  D=%d impossible: class %dA%dB (size %d) not solvable in %d guesses  (%.1fs)\n",D,r/(P+1),r%(P+1),n,D-1,(double)(clock()-td)/CLOCKS_PER_SEC); } }
    fflush(stdout);
    if(ok){ printf("  D=%d possible (%.1fs)\nRESULT ab(%d,%d) = %d   [total %.1fs]\n",D,(double)(clock()-td)/CLOCKS_PER_SEC,P,C,D,(double)(clock()-t0)/CLOCKS_PER_SEC); break; } }
  return 0; }
