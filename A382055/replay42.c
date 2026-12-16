/* A382055(42). Independent upper-end replay with a digit-lifted
   suffix index. Python supplies the exact upper endpoint for each
   fifteen-digit prefix. This program tests all roots in each cell. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int scanf(const char *, ...);
extern int printf(const char *, ...);
extern int fflush(void *);
extern void abort(void);
#endif
typedef unsigned I;
typedef unsigned long long U;
typedef unsigned __int128 W;
#define B 42u
#define STEP 41u
#define T 74088u
#define Q 130691232u
#define H ((U)Q*Q)
#define K ((W)H*H*T)
#define ALL ((1u<<30)-1)
#define BLOCKS ((Q+4095)/4096)
#define TABLE (BLOCKS*STEP)
#define CAP 15000000u
typedef struct { I r,mask; } Record;
static Record records[CAP];
static I offsets[TABLE+1],cursor[TABLE],triple[T],two[1764],power[6];
static U anchors,cells,roots,tests,hits;
static W best;
static inline I flag(I d){
    return d>10 && d<41 ? 1u<<(40-d):0;
}
static inline I bucket(I c,I r){
    return c*BLOCKS+(r>>12);
}
/* Lift the low root a by appending x in position j. carry is
   floor(a*(a+1)/42^j). Every 5-digit root occurs at most once. */
static void lift(I j,I a,I carry,I used,I phase){
    for(I x=0;x<B;x++){
        U w=carry+(U)(2*a+1)*x+(U)power[j]*x*x;
        I bit=flag((I)(w%B));
        if(!bit || (bit&used))continue;
        I r=a+power[j]*x;
        if(j<4){
            lift(j+1,r,(I)(w/B),used|bit,phase);
            continue;
        }
        I b=bucket(r%STEP,r);
        if(!phase)offsets[b+1]++;
        else{
            I idx=cursor[b]++;
            if(idx>=offsets[b+1] || idx>=CAP)abort();
            records[idx]=(Record){r,used|bit};
        }
    }
}
static void init(void){
    power[0]=1;
    for(I i=1;i<=5;i++)power[i]=power[i-1]*B;
    if(power[5]!=Q || power[3]!=T)abort();
    for(I i=0;i<1764;i++){
        I a=flag(i/B),b=flag(i%B);
        if(a && b && a!=b)two[i]=a|b;
    }
    for(I i=0;i<T;i++){
        I a=flag(i/1764),b=two[i%1764];
        if(a && b && !(a&b))triple[i]=a|b;
    }
    lift(0,0,0,0,0);
    for(I k=0;k<TABLE;k++){
        offsets[k+1]+=offsets[k];
        cursor[k]=offsets[k];
    }
    if(offsets[TABLE]>CAP)abort();
    lift(0,0,0,0,1);
    for(I k=0;k<TABLE;k++)if(cursor[k]!=offsets[k+1])abort();
    printf("# lifted %u\n",offsets[TABLE]);fflush((void*)0);
}
/* Inspect thirteen higher positions from low to high, in 3-digit chunks. */
static inline int high(W z,I pool,I r,I next5){
    W v=z/H;
    I a=triple[v%T];
    if(!a || (pool&a)!=a)return 0;
    pool^=a;
    U u=(U)(v/T);
    for(I i=0;i<3;i++){
        a=triple[u%T];
        if(!a || (pool&a)!=a)return 0;
        pool^=a;u/=T;
    }
    if(!pool || u>=B || flag((I)u)!=pool)return 0;
    if(z%H!=(U)next5*Q+(U)r*(r+1)%Q)abort();
    return 1;
}
static inline void slice(I rr,I size,I large,I residue,I discard,I pool,W m,W z){
    for(I k=0;k<2;k++){
        /* m = uQ+r and Q = 1 mod 41. Require m = 0 or -1 mod 41. */
        I c=(41-residue+40*k)%41;
        I lo=offsets[bucket(c,rr+1-size)],hi=offsets[bucket(c,rr)+1];
        for(I j=lo;j<hi;j++){
            I bits=records[j].mask;
            if((pool&bits)!=bits)continue;
            I r=records[j].r;
            if(rr-r>=size)continue;
            I freeSet=pool^bits;
            I a=(I)(((U)r*(r+1)/Q+(U)(2*r+1)*large)%Q);
            I g=triple[a%T];
            if(!g || (freeSet&g)!=g)continue;
            freeSet^=g;
            g=two[a/T];
            if(!g || (freeSet&g)!=g)continue;
            ++tests;
            I delta=discard+rr-r;
            W tail=z-(W)delta*(2*m+1-delta);
            if(high(tail,freeSet^g,r,a)){
                W x=m-delta;
                if(x%STEP!=0 && x%STEP!=40)abort();
                ++hits;
                printf("hit %llu %llu\n",(U)(x>>64),(U)x);fflush((void*)0);
                if(!best || best>x)best=x;
            }
        }
    }
}
typedef struct { I delta; W gap; } Edge;
/* A=2a+1. Locate the smallest d with e+d(A-d) >= count*K.
   The precomputed quotient and remainder avoid a count*K product. */
static inline Edge endpoint(I count,W unit,W mod,W e,W A){
    W t=count*mod+A-e;
    I d=(I)(count*unit+t/A);
    W j=A-t%A;
    W square=(W)d*d;
    if(j<square){j+=A;++d;square=(W)d*d;}
    W gap=j-square;
    if(d>=(1u<<30) || gap>=A-2*d+1 || (W)d*(A-d)+e-(W)count*K!=gap)abort();
    return (Edge){d,gap};
}
static void scan(W a,W e,I pool){
    W A=2*a+1;
    if(A<((W)1<<106) || A>=((W)1<<108) || e>A)abort();
    W unit=K/A,mod=K%A;
    if(unit!=234356)abort();
    for(I x=40;x>=11;x--){
        I bx=flag(x);if(!(pool&bx))continue;
        for(I y=40;y>=11;y--){
            I by=flag(y);if(!(pool&by) || by==bx)continue;
            I n=1763-x*42-y;
            Edge l=endpoint(n,unit,mod,e,A), h=endpoint(n+1,unit,mod,e,A);
            I width=h.delta-l.delta;
            if(width<234356 || width>234357)abort();
            W m=a-l.delta,z=K-1-l.gap;
            if(z<(W)(width-1)*(2*m+2-width) || z>=(W)width*(2*m+1-width))abort();
            W div=m/Q;I r=(I)(m%Q),u=div%Q,c=div%41;
            I here=width<r+1?width:r+1;
            ++cells;roots+=width;
            slice(r,here,u,c,0,pool^bx^by,m,z);
            if(here<width)slice(Q-1,width-here,(u+Q-1)%Q,(c+40)%41,here,pool^bx^by,m,z);
        }
    }
}
int main(void){
    init();
    U ha,la,he,le;
    I pool;
    while(scanf("%u %llu %llu %llu %llu",&pool,&ha,&la,&he,&le)==5){
        ++anchors;
        scan(((W)ha<<64)+la,((W)he<<64)+le,pool);
        if(anchors%20000==0){
            printf("# checked %llu cells %llu hits %llu\n",anchors,cells,hits);
            fflush((void*)0);
        }
    }
    printf("# parents %llu intervals %llu positions %llu tests %llu hits %llu\n",
           anchors,cells,roots,tests,hits);
    printf("root %llu %llu\n",(U)(best>>64),(U)best);
    return 0;
}
