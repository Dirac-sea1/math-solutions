/* Independent full replay for A382055(40). Work from a product upper
   endpoint and a descending prefix tree. No floating-point operations. */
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
typedef unsigned long long u64;
typedef unsigned u32;
typedef unsigned __int128 uint128;
#define MOD 102400000u
#define TEN 10485760000000000ULL
#define LIMIT 480000
#define RSHIFT 12
#define BUCKETS ((MOD>>RSHIFT)+1)
#define ALPHABET ((1u<<28)-1)
#define UNIT ((uint128)TEN*TEN*1600)
static unsigned dims[39], idx[39][BUCKETS], allowed[39][4];
static struct low_entry { u32 low, digits; } table[39][LIMIT];
static unsigned flags2[1600], flags3[64000];
static u64 blocks, pairs, roots, complete, hits;
static uint128 least;
static u32 flag(u32 x,unsigned k) {
    unsigned v=0;
    for(unsigned i=0;i<k;i++){
        unsigned s=x%40;
        if(s<11 || s>38 || (v&(1u<<(s-11))))return 0;
        v|=1u<<(s-11); x/=40;
    }
    return v;
}
static void init(void){
    for(u32 j=0;j<1600;j++)flags2[j]=flag(j,2);
    for(u32 j=0;j<64000;j++)flags3[j]=flag(j,3);
    for(u32 hi=0;hi<39;hi++){
        u32 nc=0;
        for(u32 r=0;r<39;r++)if(((hi+r)*(hi+r+1))%39==0){
            if(nc>=4)abort();
            allowed[hi][nc++]=r;
        }
        if(nc!=4)abort();
    }
    for(u32 i=0;i<MOD;i++){
        u32 f=flag((u64)i*(i+1)%MOD,5);
        if(f){
            u32 r=i%39;
            if(dims[r]>=LIMIT)abort();
            table[r][dims[r]++]=(struct low_entry){i,f};
        }
    }
    u32 total=0;
    for(unsigned r=0;r<39;r++){
        u32 j=0; total+=dims[r];
        for(u32 i=0;i<BUCKETS;i++){
            while(j<dims[r] && table[r][j].low<(i<<RSHIFT))++j;
            idx[r][i]=j;
        }
    }
    printf("# tail_slots %u\n",total);fflush((void*)0);
}
static inline int remaining(u64 v,u32 taken){
    for(int j=0;j<6;j++){
        unsigned p=flags2[v%1600];
        if(!p || (taken&p))return 0;
        taken|=p; v/=1600;
    }
    return v==0 && taken==ALPHABET;
}
/* x = Q*40^5 + u. The block following the lowest five digits of
   x(x+1) is (Q*(2u+1)+floor(u(u+1)/40^5)) mod 40^5. */
static inline void part(uint128 Q,u32 low,u32 high,u32 taken,
                        uint128 m,uint128 a,uint128 complement) {
    u64 q=(u64)(Q%MOD);
    u32 b=Q%39;
    uint128 top=Q*MOD;
    for(unsigned c=0;c<4;c++){
        u32 r=allowed[b][c];
        const struct low_entry *it=table[r]+idx[r][low>>RSHIFT];
        const struct low_entry *end=table[r]+dims[r];
        for(;it<end && it->low<high;it++){
            u32 z=it->low;
            if(z<low || (it->digits&taken))continue;
            u32 used=taken|it->digits;
            u32 next=((u64)z*(z+1)/MOD+(2*z+1)*q)%MOD;
            u32 e=flags2[next%1600];
            if(!e || (e&used))continue;
            used|=e;
            e=flags3[next/1600];
            if(!e || (e&used))continue;
            used|=e;
            uint128 y=top+z, h=m-y;
            uint128 suffix=complement-h*(a-h);
            if(suffix>=UNIT)abort();
            if(suffix%TEN!=(uint128)next*MOD+(u64)z*(z+1)%MOD)abort();
            complete++;
            if(remaining((u64)(suffix/TEN),used)){
                printf("hit %llu %llu\n",(u64)(y>>64),(u64)y);
                fflush((void*)0);
                if(!least || least>y)least=y;
                hits++;
            }
        }
    }
}
/* Smallest h with e+h*(a-h) >= t. Exact integer correction. */
static inline u32 offset(uint128 t,uint128 e,uint128 a){
    if(e>=t)return 0;
    uint128 gap=t-e;
    u32 d=(u32)(gap/a);
    while((uint128)d*(a-d)<gap)++d;
    if(d && (uint128)(d-1)*(a-(d-1))>=gap)abort();
    return d;
}
static void prefix(uint128 m,uint128 slack,u32 seen,uint128 last) {
    uint128 a=2*m+1;
    if((a>>90)==0 || slack>a+1)abort();
    for(unsigned i=1;i<=28;i++){
        unsigned bit=1u<<(28-i);
        if(seen&bit)continue;
        uint128 floor=(uint128)i*UNIT;
        u32 left=offset(floor,slack,a),right=offset(floor+UNIT,slack,a);
        if(left>=right)abort();
        uint128 lo=m-right+1,hi=m-left+1;
        if(hi>last+1)hi=last+1;
        if(lo>=hi)continue;
        uint128 start=lo/MOD,stop=(hi-1)/MOD;
        if(stop>start+1)abort();
        pairs++;roots+=(u64)(hi-lo);
        uint128 w=floor+UNIT-1-slack;
        if(start==stop){
            part(start,(u32)(lo-start*MOD),(u32)(hi-start*MOD),seen|bit,m,a,w);
        }else{
            part(start,(u32)(lo-start*MOD),MOD,seen|bit,m,a,w);
            part(stop,0,(u32)(hi-stop*MOD),seen|bit,m,a,w);
        }
    }
}
int main(void) {
    init();
    u64 mh,ml,eh,el,l0,l1;
    unsigned mask;
    if(scanf("%llu %llu",&l0,&l1)!=2)return 1;
    uint128 last=((uint128)l0<<64)+l1;
    int rc;
    while((rc=scanf("%llu%llu%llu%llu%u",&mh,&ml,&eh,&el,&mask))==5){
        prefix(((uint128)mh<<64)+ml,((uint128)eh<<64)+el,mask,last);
        ++blocks;
        if(blocks%250000==0){printf("# blocks %llu intervals %llu\n",blocks,pairs);fflush((void*)0);}
    }
    if(rc!=-1)return 2;
    printf("# blocks %llu intervals %llu roots %llu full %llu hits %llu\n",blocks,pairs,roots,complete,hits);
    printf("min %llu %llu\n",(u64)(least>>64),(u64)least);
    return 0;
}
