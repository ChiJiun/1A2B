// Common definitions for AB(5,9): codes, feedback, precomputed table.
#ifndef AB59_COMMON_H
#define AB59_COMMON_H
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define P 5
#define C 9
#define N 15120          /* 9*8*7*6*5 */
#define NRC 36           /* response code = A*6+B, 0..35 */
static uint8_t code[N][P];     /* symbols 1..9 */
static uint16_t cmask[N];
static uint8_t *fb;            /* fb[g*N+s] = A*6+B */
static int code_index_tab[100000];
static inline int code_key(const uint8_t *c){ return c[0]*10000+c[1]*1000+c[2]*100+c[3]*10+c[4]; }
static void gen_codes(void){
  int n=0; uint8_t c[P];
  for(c[0]=1;c[0]<=C;c[0]++)for(c[1]=1;c[1]<=C;c[1]++)for(c[2]=1;c[2]<=C;c[2]++)
  for(c[3]=1;c[3]<=C;c[3]++)for(c[4]=1;c[4]<=C;c[4]++){
    int m=0,ok=1; for(int i=0;i<P;i++){ if(m>>c[i]&1) ok=0; m|=1<<c[i]; }
    if(!ok) continue;
    memcpy(code[n],c,P); cmask[n]=m; code_index_tab[code_key(c)]=n; n++;
  }
  if(n!=N){ fprintf(stderr,"bad count %d\n",n); exit(1);}  
}
static inline int feedback_raw(int g,int s){
  int A=0; for(int i=0;i<P;i++) A+= code[g][i]==code[s][i];
  int common=__builtin_popcount(cmask[g]&cmask[s]);
  return A*6+(common-A);
}
static void build_table(void){
  fb=(uint8_t*)malloc((size_t)N*N);
  for(int g=0;g<N;g++){ uint8_t *row=fb+(size_t)g*N; for(int s=0;s<N;s++) row[s]=feedback_raw(g,s); }
}
#define FB(g,s) (fb[(size_t)(g)*N+(s)])
#define WIN (5*6+0)
static void code_str(int idx,char *buf){ for(int i=0;i<P;i++) buf[i]='0'+code[idx][i]; buf[P]=0; }
#endif
