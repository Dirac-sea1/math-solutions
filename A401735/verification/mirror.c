/* Independent colour layers: query each candidate using same-column, same-gap
 * and transposed same-row masks, in natural order. No zero formula. */
#ifdef BUNDLED
typedef unsigned long long U;
int printf(const char*,...);
void* calloc(U,U);
void* memset(void*,int,U);
int atoi(const char*);
int fflush(void*);
int clock(void);
typedef void FILE;
FILE *fopen(const char *,const char*);
int fprintf(FILE*,const char*,...);
int fclose(FILE *);
#define CLOCKS_PER_SEC 1000
#else
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef unsigned long long U;
#endif
#define MARK(a,v) ((a)[(v)/64] |= 1ULL<<((v)%64))
static int hit(const U *a,const U *b,const U *v,int low,int high,int g){
    int s=g%64, off=g/64, i=(high-1)/64;
    v+=off;
    for(; i>=low+7;i-=8){
       U z=0;
       for(int j=0;j<8;j++){
           int k=i-j;
           z|=a[k]&b[k]&((v[k]>>s)|((v[k+1]<<(63-s))<<1));
       }
       if(z) return 1;
    }
    for(;i>=low;i--){
       if(a[i]&b[i]&((v[i]>>s)|((v[i+1]<<(63-s))<<1))) return 1;
    }
    return 0;
}
int main(int argc,char**argv){
    if(argc<2) return 1;
    int n=atoi(argv[1]), h=argc<3?0:atoi(argv[2]);
    if(n<=0||n>100000||h<0) return 1;
    int d=(n+63)/64+2;
    U bytes=8ULL*n*d;
    U *r=calloc(n,d*8), *dg=calloc(n,d*8), *alive=calloc(n,d*8);
    int *start=calloc(n,4),*head=calloc(n,4),*gaps=calloc(n,4);
    FILE *f=h?fopen("layers.tsv","w"):0;
    if(!r||!dg||!alive||!start||!head||!gaps||(h&&!f))return 2;
    double t=clock();
    for(int x=0;x<n;x++){
        U *l=alive+(U)x*d;
        for(int j=0;j<=x/64;j++) l[j]=~0ULL;
        l[x/64]>>=63-(x%64);
    }
    for(int c=0;c<n;c++){
        memset(r,0,bytes);memset(dg,0,bytes);
        for(int i=0;i<n;i++){start[i]=d;head[i]=d;gaps[i]=-1;}
        int end=-1,cut=-1,top=0,kept=0;
        U total=0;
        for(int x=0;x<n;x++){
            U *a=r+(U)x*d,*l=alive+(U)x*d;
            for(int j=0;j<=x/64;j++){
                for(U e=l[j];e;e&=e-1){
                    int y=64*j+__builtin_ctzll(e),g=x-y;
                    int low=start[g]>head[x]?start[g]:head[x];
                    U *v=r+(U)y*d, *b=dg+(U)g*d;
                    int blocked=(low<=j && hit(a,b,v,low,y,g));
                    if(c>=10&&kept<h){
                        if(fprintf(f,"%d\t%d\t%d\t%d\n",c,x,y,blocked)<0) return 4;
                        kept++;
                    }
                    if(blocked){
                        if(end<0){end=x;cut=y;}
                        continue;
                    }
                    if(end<0){
                        ++top;
                        if(g&&gaps[g]<0)gaps[g]=x;
                    }
                    if(j<start[g])start[g]=j;
                    if(j<head[x])head[x]=j;
                    if(x/64<head[y])head[y]=x/64;
                    MARK(a,y);MARK(b,y);MARK(v,x);
                    l[j]^=e&-e;
                    ++total;
                }
            }
        }
        printf("%d end %d %d top %d gaps",c,end,cut,top);
        for(int i=1;i<n;i++)if(gaps[i]>=0)printf(" %d@%d",i,gaps[i]);
        printf(" total %llu t %.2f\n",total,(clock()-t)/CLOCKS_PER_SEC);fflush(0);
        if(end<0)break;
    }
    if(f&&fclose(f)!=0)return 5;
    return 0;
}
