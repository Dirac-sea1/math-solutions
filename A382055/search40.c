/* Exact base-40 pronic permutation search. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
/* Stand-alone Clang toolchains may supply the C runtime without its headers. */
extern int printf(const char *, ...);
extern int scanf(const char *, ...);
extern int fflush(void *);
extern void abort(void);
#endif
typedef unsigned long long U;
typedef unsigned int I;
typedef unsigned __int128 W;
#define B 40u
#define N 38u
#define FIX 9u
#define STEP 39u
#define PERIOD 102400000u
#define INV (PERIOD - (PERIOD-1)/STEP)
#define TOTAL_MASK ((1u<<(N-FIX))-1u)
#define BAND 64u
#define B5 ((W)PERIOD)
#define B10 (B5*B5)
#define B20 (B10*B10)
#define B22 (B20*1600)
#define B21 (B20*40)
_Static_assert(B5==40ULL*40*40*40*40 && B22==B20*B*B, "powers");
typedef struct { I mask, j; } Choice;
static Choice choices[24000000];
static I index0[PERIOD/BAND+1], count;
static I group[64000];
static U anchors,intervals,window_count,terms;
static W best;
static inline I bit(I d) {
    return d>FIX && d<=N ? 1u<<(d-FIX-1) : 0;
}
static inline I group5(I v){
    I m=0;
    for(int k=0;k<5;k++) {
        I a=bit(v%B);
        if(!a || (m&a))return 0;
        m|=a; v/=B;
    }
    return m;
}
static void build(void){
    for(I i=0;i<64000;i++){
        I p=bit(i%40), q=bit((i/40)%40), r=bit(i/1600);
        group[i]=p&&q&&r&&p!=q&&q!=r&&p!=r ? (p|q|r):~0u;
    }
    I a=0;
    for(I j=0;j<PERIOD;j++){
        if(j%BAND==0)index0[j/BAND]=count;
        I m=group5((U)a*(a+1)%PERIOD);
        if(m) {
            if(count>=sizeof(choices)/sizeof(*choices))abort();
            choices[count++]=(Choice){m,j};
        }
        a+=STEP;
        if(a>=PERIOD)a-=PERIOD;
    }
    index0[PERIOD/BAND]=count;
    printf("# wheel %u\n",count);fflush((void*)0);
}
static inline I lower(I j) {
    I i=index0[j/BAND];
    while(i<count && choices[i].j<j)++i;
    return i;
}
static inline int all_digits(W z,I seen){
    /* z is exactly the remaining 22-digit block. Its last 5 digits were
       checked by the residue wheel. Divide by powers of 40, one group at a time. */
#define THREE(k,c) { I a=(I)((U)(z>>(3*(k)))/(U)(c)); I p=group[a]; if(p&seen)return 0; seen|=p; z-=(W)a*(c)<<(3*(k)); }
    THREE(19,19073486328125ULL)
    THREE(16,152587890625ULL)
    THREE(13,1220703125ULL)
    THREE(10,9765625ULL)
    THREE(7,78125ULL)
#undef THREE
    I u=(I)((U)z/PERIOD);
    I a=bit(u/40),b=bit(u%40);
    return (a|b|seen)==TOTAL_MASK;
}
static inline void scan(I L,I H,I j0,I h0,I used,W A,W off,W m0){
    const Choice *end=choices+lower(H);
    for(const Choice *it=choices+lower(L);it<end;it++){
        I mask=it->mask;
        if(mask&used)continue;
        I h=h0+(it->j-j0)*STEP;
        W z=(W)h*(A+h)+off;
        if(all_digits(z,mask|used)) {
            W m=m0+h;
            if(!best || m<best)best=m;
        }
    }
}
static inline I start(W A,W r,W target){
    if(target<=r)return 0;
    W t=target-r;
    I x=(I)(t/A);
    if((W)x*(A+x)<t)++x;
    /* x is exact, since every offset is < 2^32 and A > 2^64. */
    return x;
}
static inline void solve(W m0,W r,I used){
    W A=2*m0+1;
    if(A<((W)1<<80) || A<=(B22*1600>>32) || r>=A)abort();
    I m39=(I)(m0%STEP);
    I base0=(I)((m0%PERIOD)*INV%PERIOD);
    for(I x=FIX+1;x<=N;x++){
        if(used&bit(x))continue;
        I u=used|bit(x);
        for(I y=FIX+1;y<=N;y++){
            if(u&bit(y))continue;
            I current=u|bit(y);
            I t=x*B+y;
            W b=(W)t*B22;
            I lo=start(A,r,b+(FIX+1)*B21);
            I hi=start(A,r,b+39*B21);
            if(hi<lo)abort();
            intervals++;window_count+=hi-lo;
            I res=(lo+m39)%STEP;
            I jbase=(base0+(U)lo*INV)%PERIOD;
            static const I cls[4]={0,12,26,38};
            for(I a=0;a<4;a++){
                I extra=(cls[a]+STEP-res)%STEP;
                I h0=lo+extra;
                if(h0>=hi)continue;
                I j=(jbase+(U)extra*INV)%PERIOD;
                I n=(hi-h0+STEP-1)/STEP;
                terms+=n;
                I n1=n>PERIOD-j ? PERIOD-j:n;
                /* Unsigned arithmetic subtracts the fixed leading value modulo 2^128.
                   The true suffix lies in [0,40^22), so this gives its exact value. */
                scan(j,j+n1,j,h0,current,A,r-b,m0);
                if(n>n1)scan(0,n-n1,0,h0+n1*STEP,current,A,r-b,m0);
            }
            if(best)return;
        }
    }
}
int main(void){
    build();
    U a,b,c,d; I used;
    int e;
    while((e=scanf("%llu %llu %llu %llu %u",&a,&b,&c,&d,&used))==5){
        anchors++;
        solve(((W)a<<64)|b,((W)c<<64)|d,used);
        if(best)break;
        if((anchors%10000)==0){
            printf("# checked %llu intervals %llu\n",anchors,intervals);fflush((void*)0);
        }
    }
    if(!best && e!=-1)return 3;
    printf("# anchors %llu intervals %llu window %llu classes %llu\n",anchors,intervals,window_count,terms);
    printf("root %llu %llu\n",(U)(best>>64),(U)best);
    return 0;
}
