// Basic verified facts for AB(5,9).
#include "ab59_common.h"
static int perm5[120][5]; static int np5=0;
static void gen_perm(int *a,int k){ if(k==5){ memcpy(perm5[np5++],a,5*sizeof(int)); return;} for(int i=k;i<5;i++){int t=a[k];a[k]=a[i];a[i]=t; gen_perm(a,k+1); t=a[k];a[k]=a[i];a[i]=t;} }
// canonical form of a guess under Stab(12345): position perm pi with induced symbol relabel on 1..5, free relabel of 6..9
static int canon(int g){
  int best=1<<30;
  for(int p=0;p<120;p++){
    const int *pi=perm5[p]; // new position pi[i] gets old position i; symbol j(1..5)-> pi[j-1]+1
    uint8_t c[5]; int nxt=6; int mapnew[10]={0};
    uint8_t tmp[5];
    for(int i=0;i<5;i++){ int sym=code[g][i]; tmp[pi[i]] = sym<=5 ? (uint8_t)(pi[sym-1]+1) : (uint8_t)(100+sym); }
    for(int i=0;i<5;i++){ if(tmp[i]>=100){ int s=tmp[i]-100; if(!mapnew[s]) mapnew[s]=nxt++; c[i]=mapnew[s]; } else c[i]=tmp[i]; }
    int k=code_index_tab[code_key(c)]; if(k<best) best=k;
  }
  return best;
}
int main(void){
  gen_codes(); build_table();
  int a[5]={0,1,2,3,4}; gen_perm(a,0);
  // 1. reachable responses over all ordered pairs
  long long cnt[NRC]={0};
  for(int g=0;g<N;g++) for(int s=0;s<N;s++) cnt[FB(g,s)]++;
  int nreach=0; printf("REACHABLE responses (A,B): count over all ordered pairs / per-guess class size\n");
  for(int r=0;r<NRC;r++) if(cnt[r]){ nreach++; printf("  %dA%dB  %lld  per-guess %lld\n", r/6, r%6, cnt[r], cnt[r]/N); }
  printf("number of reachable responses = %d\n", nreach);
  // check every guess has the same class-size vector (transitivity sanity)
  int cls0[NRC]={0}; for(int s=0;s<N;s++) cls0[FB(0,s)]++;
  int same=1; for(int g=0;g<N;g++){ int c[NRC]={0}; for(int s=0;s<N;s++) c[FB(g,s)]++; if(memcmp(c,cls0,sizeof c)) same=0; }
  printf("all guesses have identical class-size vector: %s\n", same?"yes":"NO");
  // 2. orbits of second guesses under Stab(12345)
  static int can[N]; int norb=0; static int orbrep[N]; static int orbsize[N];
  for(int g=0;g<N;g++){ can[g]=canon(g); }
  for(int g=0;g<N;g++) if(can[g]==g){ orbrep[norb]=g; norb++; }
  for(int g=0;g<N;g++) orbsize[can[g]]++;
  printf("orbits of 2nd guess under Stab(12345) (order 2880): %d\n", norb);
  // 3. per class of first guess: minimax over second guesses
  FILE *f=fopen("out/second_guess_table.csv","w");
  fprintf(f,"class,class_size,g2_rep,orbit_size,max_bucket,num_nonempty,buckets\n");
  printf("\nclass  size   min_over_g2(max bucket)  #orbits_at_min  best_rep  max#nonempty\n");
  for(int r=0;r<NRC;r++){ if(!cls0[r]||r==WIN) continue;
    static int S[N]; int n=0; for(int s=0;s<N;s++) if(FB(0,s)==r) S[n++]=s;
    int best=1<<30, nbest=0, bestrep=-1, maxne=0;
    for(int o=0;o<norb;o++){ int g=orbrep[o]; int b[NRC]={0}; const uint8_t *row=fb+(size_t)g*N;
      for(int i=0;i<n;i++) b[row[S[i]]]++;
      int mx=0,ne=0; for(int q=0;q<NRC;q++){ if(b[q]>mx) mx=b[q]; if(b[q]) ne++; }
      if(mx<best){best=mx;nbest=1;bestrep=g;} else if(mx==best) nbest++;
      if(ne>maxne) maxne=ne;
      char buf[8]; code_str(g,buf);
      fprintf(f,"%dA%dB,%d,%s,%d,%d,%d,",r/6,r%6,n,buf,orbsize[g],mx,ne);
      for(int q=0;q<NRC;q++) if(cls0[q]) fprintf(f,"%s%d", q?" ":"", b[q]);
      fprintf(f,"\n");
    }
    // full (non-orbit) check to confirm orbit reduction
    int bestfull=1<<30; for(int g=0;g<N;g++){ int b[NRC]={0}; const uint8_t *row=fb+(size_t)g*N; for(int i=0;i<n;i++) b[row[S[i]]]++; int mx=0; for(int q=0;q<NRC;q++) if(b[q]>mx) mx=b[q]; if(mx<bestfull) bestfull=mx; }
    char buf[8]; code_str(bestrep,buf);
    printf("%dA%dB  %5d  %5d (full scan %5d)   %3d   %s   %2d\n", r/6,r%6,n,best,bestfull,nbest,buf,maxne);
  }
  fclose(f);
  return 0;
}
