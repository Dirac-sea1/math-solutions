/* Base 42, direct prefix-interval enumeration. The driver streams a
   15-digit anchor and its exact overshoot, in lexicographic order. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int scanf(const char *, ...);
extern int printf(const char *, ...);
extern int fflush(void *);
extern void abort(void);
#endif
typedef unsigned long long U;
typedef unsigned I;
typedef unsigned __int128 W;
#define B 42u
#define MOD 41u
#define R 130691232u
#define INV (R-(R-1)/MOD)
#define R3 74088u
#define K5 ((W)R)
#define K8 (K5*R3)
#define K11 (K8*R3)
#define K14 (K11*R3)
#define K17 (K14*R3)
#define K20 (K17*R3)
#define K23 (K20*R3)
#define UNIT (K20*42)
#define ALL ((1u<<30)-1)
#define WIDTH 128
typedef struct {I mask,key;} Slot;
static Slot wheel[22000000];
static I group[R3],map[R/WIDTH+2],slots;
static U anchors,cells,roots,classes;
static W best;
_Static_assert(42ULL*42*42*42*42==R && R3==42*42*42,"powers");
static inline I digit(I d){return d>=11 && d<=40?1u<<(d-11):0;}
static inline I last5(I x){
    I mask=0;
    for(I j=0;j<5;j++){
        I k=digit(x%B);
        if(!k || (mask&k))return 0;
        mask|=k;
        x/=B;
    }
    return mask;
}
static void init(void){
    for(I k=0;k<R3;k++){
        I x=digit(k%42),y=digit(k/42%42),z=digit(k/1764);
        group[k]=x&&y&&z&&x!=y&&y!=z&&x!=z ? x|y|z:~0u;
    }
    I v=0;
    for(I j=0;j<R;j++){
        if(j%WIDTH==0)map[j/WIDTH]=slots;
        I mask=last5((U)v*(v+1)%R);
        if(mask){
            if(slots>=sizeof(wheel)/sizeof(wheel[0]))abort();
            wheel[slots++]=(Slot){mask,j};
        }
        v+=MOD;if(v>=R)v-=R;
    }
    printf("# entries %u\n",slots);fflush((void*)0);
}
static inline I loc(I i){
    if(i==R)return slots;
    I a=map[i/WIDTH];
    while(a<slots && wheel[a].key<i)a++;
    return a;
}
static inline int suffix(W z,I seen){
    /* Each ratio starts with a 64-bit quotient approximation.
       The discarded low bits can only increase this quotient by one. */
#define TOP(c,s) { I t=(I)((U)(z>>(s))/(U)((c)>>(s))); W a=(W)t*(c); \
    if(a>z){--t;a-=(c);} I m=group[t]; if(seen&m)return 0; \
    z-=a; seen|=m; }
    TOP(K20,61)
    TOP(K17,44)
    TOP(K14,28)
    TOP(K11,12)
#undef TOP
    U v=(U)z/R;
    I m=group[v/R3];
    if(seen&m)return 0;
    seen|=m;
    m=group[v%R3];
    return !(seen&m) && (seen|m)==ALL;
}
static inline void clip(I j,I n,I extra,I used,W anchor,W rem,W slope){
    I start=loc(j),stop=loc(j+n);
    for(I k=start;k<stop;k++){
        I seen=wheel[k].mask;
        if(used&seen)continue;
        I d=extra+(wheel[k].key-j)*MOD;
        W z=rem+(W)d*(slope+d);
        if(suffix(z,seen|used)){
            W m=anchor+d;
            if(!best||m<best)best=m;
        }
    }
}
static inline I boundary(W A,W r,I target){
    W t=(UNIT>>12)*target-(r>>12);
    I x=(I)(t/(A>>12));
    W diff=r+(W)x*(A+x)-(W)target*UNIT;
    if(diff>>127){diff+=A+2u*x+1;++x;}
    if(diff>=A+2u*x-1){diff-=A+2u*x-1;--x;}
    if(diff>=A+2u*x-1 || x>=(1u<<30))abort();
    return x;
}
static void scan(W m,W r,I used){
    W A=2*m+1;
    if(A<((W)1<<106) || A>=((W)1<<108) || r>=A-1 || !used)abort();
    I start=(I)(m%R),res=(I)(m%MOD);
    for(I x=11;x<=40;x++){
        I b=digit(x);
        if(b&used)continue;
        for(I y=11;y<=40;y++){
            I c=digit(y); if((used|b)&c)continue;
            I mask=used|b|c;
            I q=x*42+y;
            I lo=boundary(A,r,q*1764+473);
            I hi=boundary(A,r,q*1764+1721);
            W z=r+(W)lo*(A+lo)-(W)q*K23;
            if(hi<=lo || hi-lo>250000 || z>=K23)abort();
            ++cells; roots+=hi-lo;
            I f=(res+lo)%MOD;
            for(I a=0;a<2;a++){
                I delta=(41+40*a-f)%MOD;
                I length=(hi-lo+40-delta)/MOD;
                I j=(I)(((U)start+lo+delta)*INV%R);
                I n=length>R-j?R-j:length;
                classes+=length;
                clip(j,n,delta,mask,m+lo,z,A+2*lo);
                if(n<length)clip(0,length-n,delta+MOD*n,mask,m+lo,z,A+2*lo);
            }
            if(best)return;
        }
    }
}
int main(void){
    init();
    U hi,lo,rhi,rlo;
    I mask;
    while(scanf("%llu %llu %llu %llu %u",&hi,&lo,&rhi,&rlo,&mask)==5){
        ++anchors;
        scan(((W)hi<<64)|lo,((W)rhi<<64)|rlo,mask);
        if(best)break;
        if(anchors%20000==0){printf("# checked %llu cells %llu\n",anchors,cells);fflush((void*)0);}
    }
    printf("# anchors %llu cells %llu window %llu classes %llu\n",anchors,cells,roots,classes);
    printf("root %llu %llu\n",(U)(best>>64),(U)best);
    return 0;
}
