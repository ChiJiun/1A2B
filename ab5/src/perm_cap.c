// perm_cap.c -- capacities of the "known symbol set" sub-game for p=5:
// secrets = the 120 arrangements of a known 5-set U; a guess = partial injection (positions holding a symbol of U; other positions are blanks);
// feedback = A (B is then determined).  Pi_k = max size of a subset solvable within k guesses (the winning guess counts).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
#define NP 120
static int perm[NP][5], np=0; static int G[2000][5], ng=0; static u128 mask[2000][6]; static int nonblank[2000], fullidx[2000];
static void genp(int*a,int k,int used){ if(k==5){ memcpy(perm[np++],a,sizeof(int)*5); return; } for(int s=1;s<=5;s++) if(!(used>>s&1)){ a[k]=s; genp(a,k+1,used|1<<s); } }
static void geng(int*a,int k,int used){ if(k==5){ int nb=0; for(int i=0;i<5;i++) nb+=a[i]!=0; if(nb==0) return; memcpy(G[ng],a,sizeof(int)*5); nonblank[ng]=nb; ng++; return; }
  a[k]=0; geng(a,k+1,used); for(int s=1;s<=5;s++) if(!(used>>s&1)){ a[k]=s; geng(a,k+1,used|1<<s); } }
static inline int nz(u128 x){ return x!=0; }
static int cap2(u128 S){ int best=0; for(int g=0;g<ng;g++){ int c=0; for(int a=0;a<=nonblank[g];a++) c+=nz(S&mask[g][a]); if(c>best) best=c; } return best; }
static int pc(u128 x){ return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64)); }
static int cap3(u128 S){ int n=pc(S); if(n<=1) return n; int best=0;
  for(int g=0;g<ng;g++){ int tot=0; for(int a=0;a<=nonblank[g];a++){ u128 c=S&mask[g][a]; if(!c) continue; if(nonblank[g]==5&&a==5){ tot+=1; continue; } int m=pc(c); tot+= m<=1?m:cap2(c); } if(tot>best) best=tot; if(best==n) break; } return best; }
int main(void){ int a[5]; genp(a,0,0); geng(a,0,0);
  for(int g=0;g<ng;g++){ fullidx[g]=-1; for(int s=0;s<NP;s++){ int A=0; for(int i=0;i<5;i++) A+= G[g][i]&&G[g][i]==perm[s][i]; mask[g][A]|=(u128)1<<s; } }
  u128 ALL=0; for(int s=0;s<NP;s++) ALL|=(u128)1<<s;
  printf("guesses %d, Pi_2 = %d\n",ng,cap2(ALL)); int p3=cap3(ALL); printf("Pi_3 = %d\n",p3); fflush(stdout);
  // Pi_4: first guess up to conjugation by S_5 (acting on positions and symbols simultaneously)
  int best=0, nrep=0;
  for(int g=0;g<ng;g++){ int isrep=1;
    for(int t=0;t<NP&&isrep;t++){ int h[5]; for(int i=0;i<5;i++){ int v=G[g][i]; h[perm[t][i]-1]= v?perm[t][v-1]:0; }   // conjugate
      int cmp=0; for(int i=0;i<5&&!cmp;i++) cmp=h[i]-G[g][i]; if(cmp<0) isrep=0; }
    if(!isrep) continue; nrep++;
    int tot=0; for(int a=0;a<=nonblank[g];a++){ u128 c=ALL&mask[g][a]; if(!c) continue; if(nonblank[g]==5&&a==5){ tot+=1; continue; } tot+=cap3(c); }
    if(tot>best) best=tot; }
  printf("first-guess classes %d, Pi_4 = %d\n",nrep,best); return 0; }
