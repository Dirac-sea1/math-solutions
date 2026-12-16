/* OEIS A382055, base 45. Pair the low digits of the high block and
   those of the product, with a forward interval test on the middle. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern int fflush(void *);
extern void abort(void);
#endif
typedef unsigned long long U;
typedef __int128 W;
typedef unsigned I;
#define Z 756680642578125ULL
#define K ((W)Z*Z*4100625)
#define F ((K-1)/88)
#define ASC 35615972910605186ULL
#define POOL ((1ULL<<44)-(1ULL<<12))
#define BIT(i) (1ULL<<(i))
#ifndef LAST
#define LAST 43
#endif
static U b[12],pairs[2025], nodes[10], ban[45], possible, odd[2], passes, hits;
static W first, origin, best;
static int d;
static I twelfth;
static inline W numerator(W t){
    return 43*F+t*(22*t+21)+d*K;
}
/* For a proposed digit v at place 13, bound the first six digits
   immediately following the 21-place high block. Any forced digit
   already used makes v impossible. The bounds are inclusive. */
static void prepare(U freeSet){
    for(I i=0;i<45;i++)ban[i]=0;
    possible=0;
    for(U v=12;v<=43;v++){
        U key=BIT(v);
        if(!(freeSet&key))continue;
        W a=origin+22*(W)(v*b[8]), e=a+22*(W)(b[8]-1);
        W left=numerator(a), right=numerator(e);
        W lo=left<right ? left:right, hi=left>right ? left:right;
        if(a<=0 && e>=0)lo=numerator(0);
        if(hi<0 || lo>=22*K)continue;
        if(lo<0)lo=0;
        if(hi>=22*K)hi=22*K-1;
        W step=22*K;
        U reserved=key;
        for(I k=0;k<6;k++){
            step/=45;
            U x=(U)(lo/step),y=(U)(hi/step);
            if(x!=y)break;
            U t=BIT(x%45);
            if(!(t&freeSet) || (reserved&t)){reserved=0;break;}
            reserved|=t;
        }
        if(!reserved)continue;
        possible|=key;
        while(reserved){
            I i=(I)__builtin_ctzll(reserved);
            ban[i]|=key;
            reserved&=reserved-1;
        }
    }
}
static inline void finish(U tail,U left){
    ++passes;
    W num=numerator(origin+22*(W)tail);
    if(num<0 || num>=22*K)return;
    /* Split the 13 middle digits into 11 and 2. */
    W unit=(W)(22*Z)*2025;
    U hi=(U)((unsigned __int128)num/(unsigned __int128)unit);
    U lo=(U)((unsigned __int128)(num-hi*unit)/(22*Z));
    U mask=pairs[lo];
    if(!mask || (mask&left)!=mask)return;
    left^=mask;
    for(I k=0;k<5;k++){
        mask=pairs[hi%2025];
        if(!mask || (mask&left)!=mask)return;
        left^=mask;hi/=2025;
    }
    if(hi>=45 || BIT(hi)!=left)return;
    W m=F+22*(first+tail)+d;
    if(num%22 || m%44*(m%44+1)%44!=22)abort();
    ++hits;
    printf("hit %u %d %llu %llu %llu\n",twelfth,d,tail,(U)(m>>64),(U)m);
    fflush((void*)0);
    if(!best || best>m)best=m;
}
static void walk(I j,U freeSet,U carry,U slope,U high,U allowed){
    ++nodes[j];
    U options=freeSet;
    if(j==8){
        I parity=(d==-1 || d==10 || d==11);
        options&=allowed&odd[(parity^twelfth^(I)high)&1];
    }
    while(options){
        U bit=options&(-options);options-=bit;
        U x=(U)__builtin_ctzll(bit);
        U z=carry+slope*x;
        if(j<5)z+=484*x*x*b[j];
        U y=z%45,other=BIT(y);
        if(!(other&(freeSet^bit)))continue;
        U rest=freeSet^bit^other, add=high+x*b[j];
        if(j==8){
            if(!(ban[y]&bit)){++nodes[9];finish(add,rest);}
        }else{
            U ok=allowed&~(ban[x]|ban[y]);
            if(ok)walk(j+1,rest,z/45,slope+(j<5 ? 968*x*b[j]:0),add,ok);
        }
    }
}
int main(void){
    b[0]=1;
    for(I i=1;i<=11;i++)b[i]=45*b[i-1];
    if(b[9]!=Z || F%44!=33 || 88*F+1!=K)abort();
    for(U x=12;x<=43;x++){
        odd[x%2]|=BIT(x);
        for(U y=12;y<=43;y++)if(x!=y)pairs[x*45+y]=BIT(x)|BIT(y);
    }
    const int offsets[]={-1,0,10,11,21};
    for(twelfth=12;twelfth<=LAST;twelfth++){
        first=(W)(ASC*45+twelfth)*Z;
        U freeSet=POOL^BIT(twelfth);
        for(I i=0;i<5;i++){
            d=offsets[i];
            origin=22*first-F+d;
            prepare(freeSet);
            if(possible){
                for(U x=12;x<=43;x++){
                    if(!(freeSet&BIT(x)))continue;
                    U a=(U)(F%Z+d+22*x);
                    U rem=(U)(((W)a*(a+1))%Z), y=rem%45;
                    if(!(BIT(y)&(freeSet^BIT(x))))continue;
                    U ok=possible&~(ban[x]|ban[y]);
                    if(ok)walk(1,freeSet^BIT(x)^BIT(y),rem/45,22*(2*a+1),x,ok);
                }
            }
            printf("# digit %u d %d eligible %u complete %llu hits %llu\n",twelfth,d,
                   (I)__builtin_popcountll(possible),passes,hits);
            fflush((void*)0);
        }
        if(best)break;
    }
    for(I j=1;j<=9;j++)printf("# depth %u nodes %llu\n",j,nodes[j]);
    printf("root %llu %llu\n",(U)(best>>64),(U)best);
    return 0;
}
