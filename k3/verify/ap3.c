// Independent 3-AP checker (Hugo/Claude, 26/12). Reads sorted? no: sorts itself.
// For every middle element m and every smaller x, tests 2m-x via a bitset. Threads over m.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <pthread.h>
static uint64_t *v; static size_t n; static uint8_t *bs; static uint64_t mx; static int T;
static int cmp(const void*a,const void*b){uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b;return x<y?-1:x>y;}
static inline int in(uint64_t z){return z<=mx && (bs[z>>3]>>(z&7)&1);}
typedef struct{int id; uint64_t pairs, hits, ex[3];}W;
static void* run(void*p){W*w=p; for(size_t j=w->id;j<n;j+=T){uint64_t m=v[j];
  for(size_t i=j;i-->0;){uint64_t z=2*m-v[i]; if(z>mx)break; w->pairs++;
    if(in(z)){ if(!w->hits){w->ex[0]=v[i];w->ex[1]=m;w->ex[2]=z;} w->hits++;}}}
  return 0;}
int main(int c,char**a){FILE*f=fopen(a[1],"r"); T=atoi(a[2]); size_t cap=1<<22; v=malloc(cap*8);
  uint64_t x; while(fscanf(f,"%llu",(unsigned long long*)&x)==1){if(n==cap){cap*=2;v=realloc(v,cap*8);} v[n++]=x;}
  qsort(v,n,8,cmp); size_t k=0; for(size_t i=0;i<n;i++) if(!k||v[i]!=v[k-1]) v[k++]=v[i];
  if(k!=n){fprintf(stderr,"duplicates removed %zu\n",n-k);} n=k; mx=v[n-1];
  bs=calloc(mx/8+1,1); for(size_t i=0;i<n;i++) bs[v[i]>>3]|=1<<(v[i]&7);
  pthread_t th[64]; W w[64]={0}; for(int t=0;t<T;t++){w[t].id=t;pthread_create(&th[t],0,run,&w[t]);}
  uint64_t P=0,H=0; for(int t=0;t<T;t++){pthread_join(th[t],0);P+=w[t].pairs;H+=w[t].hits;
    if(w[t].hits) printf("AP: %llu %llu %llu\n",(unsigned long long)w[t].ex[0],(unsigned long long)w[t].ex[1],(unsigned long long)w[t].ex[2]);}
  printf("n=%zu min=%llu max=%llu pairs=%llu APs=%llu\n",n,(unsigned long long)v[0],(unsigned long long)mx,(unsigned long long)P,(unsigned long long)H); return 0;}
