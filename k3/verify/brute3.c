// Full brute-force 3-AP check of A cap [1,LIM]: for every pair x<y in A, test 2y-x in A (if <= LIM).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); long long LIM=atoll(argv[2]);
  uint64_t*bs=calloc((LIM>>6)+2,8); long long*A=malloc(8*9000000LL); long n=0; long long v,prev=0;
  while(fscanf(f,"%lld",&v)==1){ if(v<=prev){fprintf(stderr,"not strictly increasing\n");return 2;} prev=v;
    if(v<=LIM){A[n++]=v; bs[v>>6]|=1ULL<<(v&63);} }
  long long cnt=0, pairs=0;
  for(long j=0;j<n;j++){ long long y=A[j];
    for(long i=j-1;i>=0;i--){ long long z=2*y-A[i]; if(z>LIM) break; pairs++;
      if(bs[z>>6]>>(z&63)&1){ if(cnt<10) printf("AP %lld %lld %lld\n",A[i],y,z); cnt++; } } }
  printf("n=%ld LIM=%lld pairs=%lld APs=%lld\n",n,LIM,pairs,cnt); return cnt?1:0;
}
