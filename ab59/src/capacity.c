// Exact "capacity" numbers for AB(5,9):
//  M(k) = max size of a candidate set that some strategy finishes within k guesses.
//  M(1)=1, M(2)=19 (=#responses), M(3)=1+sum_r m2(r), M(4)=1+sum_r m3(r)
//  m2(r)   = max_{g'} #distinct responses of g' inside class(g,r)            (g = 12345 w.l.o.g.)
//  m3(r)   = max_{g'} sum_{r'} m2(cell(r; g',r'))  with m2(cell)=max_{g''} #distinct responses of g'' inside the cell
#include "ab59_common.h"
static int perm5[120][5]; static int np5=0;
static void gen_perm(int *a,int k){ if(k==5){ memcpy(perm5[np5++],a,5*sizeof(int)); return;} for(int i=k;i<5;i++){int t=a[k];a[k]=a[i];a[i]=t; gen_perm(a,k+1); t=a[k];a[k]=a[i];a[i]=t;} }
static int canon(int g){ int best=1<<30;
  for(int p=0;p<120;p++){ const int *pi=perm5[p]; uint8_t c[5]; int nxt=6; int mapnew[10]={0}; uint8_t tmp[5];
    for(int i=0;i<5;i++){ int sym=code[g][i]; tmp[pi[i]] = sym<=5 ? (uint8_t)(pi[sym-1]+1) : (uint8_t)(100+sym); }
    for(int i=0;i<5;i++){ if(tmp[i]>=100){ int s=tmp[i]-100; if(!mapnew[s]) mapnew[s]=nxt++; c[i]=mapnew[s]; } else c[i]=tmp[i]; }
    int k=code_index_tab[code_key(c)]; if(k<best) best=k; }
  return best; }
static uint64_t seen[N];
static int maxdistinct(const int *S,int n){ if(n<=1) return n; memset(seen,0,sizeof seen);
  for(int i=0;i<n;i++){ const uint8_t *row=fb+(size_t)S[i]*N; for(int g=0;g<N;g++) seen[g]|=1ULL<<row[g]; }
  int mx=0; for(int g=0;g<N;g++){ int c=__builtin_popcountll(seen[g]); if(c>mx) mx=c; } return mx; }
int main(void){ gen_codes(); build_table(); int a[5]={0,1,2,3,4}; gen_perm(a,0);
  static int orb[N]; int norb=0; for(int g=0;g<N;g++) if(canon(g)==g) orb[norb++]=g;
  int M3=1, M4=1; printf("resp  size  m2  m3  argmax_g'(m3)\n");
  for(int r=0;r<NRC;r++){ static int S[N]; int n=0; for(int s=0;s<N;s++) if(FB(0,s)==r) S[n++]=s; if(!n||r==WIN) continue;
    int m2=maxdistinct(S,n); M3+=m2;
    int m3=0, arg=-1;
    for(int o=0;o<norb;o++){ int g=orb[o]; static int buf[N]; int cnt[NRC]={0},off[NRC],pos[NRC]; const uint8_t*row=fb+(size_t)g*N;
      for(int i=0;i<n;i++) cnt[row[S[i]]]++; int oo=0; for(int q=0;q<NRC;q++){off[q]=oo;pos[q]=oo;oo+=cnt[q];}
      for(int i=0;i<n;i++) buf[pos[row[S[i]]]++]=S[i];
      int tot=0; for(int q=0;q<NRC;q++) if(cnt[q]) tot += (q==WIN)? cnt[q] : maxdistinct(buf+off[q],cnt[q]);
      if(tot>m3){m3=tot;arg=g;} }
    M4+=m3; char b[8]; code_str(arg,b);
    printf("%dA%dB %5d %3d %4d  %s\n",r/6,r%6,n,m2,m3,b); fflush(stdout); }
  printf("M(1)=1 M(2)=19 M(3)=%d M(4)=%d   (naive geometric bounds: 343, 6175)\n",M3,M4);
  return 0; }
