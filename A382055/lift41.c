/* Independent base-41 replay. Lift root residues by choosing a low product
   digit first, then deduce the accompanying high digit of the product. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern int fflush(void *);
extern void abort(void);
#endif

typedef unsigned long long U;
typedef long long S;
typedef unsigned __int128 W;
#define RADIX 41
#define HALF 13422659310152401ULL
#define UNIT ((W)HALF*HALF)
#define CENTER ((UNIT-1)/80)
static U p[11],front, by_depth[10], hits, before_parity;
static unsigned add_digit[41][41], prior_digit[41][41],delta;
static W best;
static inline unsigned mod(S x) {
    S r=x%41;
    return (unsigned)(r<0?r+41:r);
}
static inline U mark(unsigned v){return (U)1<<v;}

/* Compute the product in two 10-digit limbs. If m = aH+b, then
   F(m) = a^2 H^2 + a(2b+1)H + b(b+1). */
static inline void check(U suffix,U r,U unused) {
    W front19=(W)front*p[9]+suffix;
    W m=CENTER+20*front19+delta;
    if(m%40*(m%40+1)%40!=20)return;
    ++by_depth[9]; /* Report the comparable count after the parity test. */
    U b=m%HALF,a=m/HALF;
    if(b%p[9]!=r)abort();
    W cross=(W)a*(2*b+1);
    W lo=(cross%HALF)*HALF+(W)b*(b+1);
    W hi=(W)a*a+cross/HALF;
    if(lo>=UNIT){lo-=UNIT;++hi;}
    if(hi!=front19)return;
    U middle=lo/p[9];
    for(unsigned t=0;t<11;t++){
        U k=mark(middle%41);
        if(!(unused&k))return;
        unused-=k;
        middle/=41;
    }
    if(unused || middle)abort();
    printf("hit %u %llu %llu %llu\n",delta,suffix,(U)(m>>64),(U)m);
    fflush((void*)0);
    ++hits;
    if(!best || m<best)best=m;
}

/* Inputs r and high are already chosen residues modulo 41^j of the root
   and of the leading block respectively. carry = floor(F(r)/41^j).
   gap = (r - (CENTER mod 41^9) - delta - 20*high) / 41^j. */
static void lift(unsigned j,U r,U high,U carry,S gap,U pool) {
    ++by_depth[j];
    U opts=pool;
    unsigned c=carry%41, g=mod(gap);
    while(opts){
        unsigned y=(unsigned)__builtin_ctzll(opts);
        opts&=opts-1;
        unsigned x=add_digit[c][y];
        unsigned v=prior_digit[g][x];
        if(v==y || !(pool&mark(v)))continue;
        U next=pool^mark(y)^mark(v);
        U rt=r+p[j]*x, pt=high+p[j]*v;
        if(j==8){
            ++before_parity;
            check(pt,rt,next);
        }else{
            U z=carry+(2*r+1)*x+p[j]*x*x;
            S t=gap+(S)x-20*(S)v;
            if(t%41 || z%41!=y)abort();
            lift(j+1,rt,pt,z/41,t/41,next);
        }
    }
}
int main(void){
    p[0]=1;
    for(unsigned i=1;i<=10;i++)p[i]=41*p[i-1];
    for(unsigned i=1;i<=10;i++)front=41*front+i;
    U pool=0;
    for(unsigned k=11;k<=39;k++)pool|=mark(k);
    if(p[10]!=HALF)abort();
    for(unsigned g=0;g<41;g++)
        for(unsigned x=0;x<41;x++)
            prior_digit[g][x]=((g+x)*39)%41; /* 20^(-1) mod 41 is 39. */
    for(delta=0;delta<20;delta++){
        U base=(U)(CENTER%p[9])+delta;
        U q=(U)(CENTER%20)+delta;
        if(q*(q+1)%20!=0)continue;
        for(U x=0;x<41;x++){
            unsigned y=x*(x+1)%41, v=mod(((S)x-(S)base)*39);
            if(y==v || !(pool&mark(y)) || !(pool&mark(v)))continue;
            unsigned deriv=(unsigned)((2*x+1)%41);
            if(!deriv)abort(); /* A zero derivative forces y = 10. */
            for(unsigned c=0;c<41;c++){
                U seen=0;
                for(unsigned i=0;i<41;i++){
                    unsigned t=(c+i*deriv)%41;
                    add_digit[c][t]=i;
                    seen|=mark(t);
                }
                if(seen!=mark(41)-1)abort();
            }
            S diff=(S)x-(S)base-20*(S)v;
            if(diff%41)abort();
            lift(1,x,v,x*(x+1)/41,diff/41,pool^mark(y)^mark(v));
        }
        printf("# d %u cumulative paths %llu hits %llu\n",delta,by_depth[9],hits);
        fflush((void*)0);
    }
    printf("# before_parity %llu\n",before_parity);
    for(unsigned i=1;i<=9;i++)printf("# depth %u nodes %llu\n",i,by_depth[i]);
    printf("root %llu %llu\n",(U)(best>>64),(U)best);
    return 0;
}
