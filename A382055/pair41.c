/* Bidirectional base-41 enumeration with a four-value offset.
   The proof derives the form m = F + 20*P + d for height-19 prefix P,
   F=(41^20-1)/80, d=5,9,10,14. Branch on low digits of P. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern int fflush(void *);
extern void abort(void);
#endif
typedef unsigned long long U;
typedef unsigned I;
typedef __int128 Wide;
#define X9 327381934393961ULL
#define P10 343955644822655ULL
#define K ((Wide)X9*X9*1681)
#define F ((K-1)/80)
#define FF ((1ULL<<40)-(1ULL<<11))
static U pp[10],p1,p0,nodes[10],finished,hits,smallest;
static U ord[1681];
static I d;
static long long shift;
static Wide answer;
static inline void finish(U x,U remain){
    /* Eleven middle digits remain. */
    ++finished;
    Wide t=shift+20*(Wide)x;
    Wide num=39*F+t*(20*t+19)+d*K;
    if(num<0 || num>=20*K)abort();
    U mid=(U)((unsigned __int128)num/(20*X9));
    for(I k=0;k<5;k++){
        U two=ord[mid%1681];
        if(!two || (two&remain)!=two)return;
        remain^=two;
        mid/=1681;
    }
    if(mid>=41 || ((U)1<<mid)!=remain)return;
    Wide P=(Wide)P10*X9+x;
    Wide m=F+20*P+d;
    if(num%20 || m%40*(m%40+1)%40!=20)abort();
    ++hits;
    printf("hit %u %llu %llu %llu\n",d,x,(U)(m>>64),(U)m);fflush((void*)0);
    if(!answer || m<answer){answer=m;smallest=x;}
}
static void walk(I j,U freeSet,U carry,U slope,U suffix){
    nodes[j]++;
    U options=freeSet;
    if(j==8){
        /* The sum of the ten leading digits is odd. 41 is odd as well. */
        I par=(d==5 || d==14)?0:1;
        options&=((suffix&1)==par ? p0:p1);
    }
    while(options){
        U bx=options&(-options);options-=bx;
        U x=(U)__builtin_ctzll(bx);
        U z=carry+slope*x;
        if(j<5)z+=400*x*x*pp[j];
        U by=1ULL<<(z%41);
        if(!(by&(freeSet^bx)))continue;
        U next=suffix+x*pp[j];
        if(j==8){nodes[9]++;finish(next,freeSet^bx^by);}
        else walk(j+1,freeSet^bx^by,z/41,slope+(j<5 ? 800*x*pp[j] : 0),next);
    }
}
int main(void){
    pp[0]=1;
    for(I j=1;j<=9;j++)pp[j]=41*pp[j-1];
    if(pp[9]!=X9 || F%40!=10)abort();
    for(I v=11;v<=39;v++){
        if(v%2)p1|=1ULL<<v;else p0|=1ULL<<v;
        for(I u=11;u<=39;u++)if(v!=u)ord[41*v+u]=(1ULL<<v)|(1ULL<<u);
    }
    const I ds[]={5,9,10,14};
    for(I which=0;which<4;which++){
        d=ds[which];
        shift=(long long)(20*(Wide)P10*X9-F+d);
        for(U x=11;x<=39;x++){
            U a=(U)(F%X9)+d+20*x;
            U rem=(U)(((Wide)a*(a+1))%X9), y=rem%41;
            if(y<11 || y>39 || y==x)continue;
            walk(1,FF^(1ULL<<x)^(1ULL<<y),rem/41,20*(2*a+1),x);
        }
        printf("# d %u cumulative leaves %llu hits %llu\n",d,finished,hits);fflush((void*)0);
    }
    for(I i=1;i<=9;i++)printf("# depth %u nodes %llu\n",i,nodes[i]);
    printf("root %llu %llu\n",(U)(answer>>64),(U)answer);
    return 0;
}
