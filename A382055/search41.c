/* Search the lexicographically first base-41 pronic with digits 1 through 39.
   The first nine digits are fixed. A hit in this block certifies that smaller
   solutions cannot lie outside it. All arithmetic is integral. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern int fflush(void *);
extern void abort(void);
#endif
typedef unsigned long long U64;
typedef unsigned U32;
typedef unsigned __int128 W;
typedef __int128 S;
#define B 41u
#define Q5 115856201u
#define Q10 ((U64)Q5*Q5)
#define Q20 ((W)Q10*Q10)
#define R ((Q20-1)/40)
#define F ((Q20-1)/80)
#define L 33620u
#define PRONIC ((W)Q20*1681)
#define BLOCK 256u
#define SIZE 24000000u
#define INV (Q5-(Q5-1)/40)
#define GOOD ((1u<<30)-1)
#ifndef STOPAT
#define STOPAT 0ULL
#endif
static U32 residues[4]={4,19,20,35};
static U32 pairs[1681],triples[68921];
static U32 offsets[Q5/BLOCK+2],nslots;
typedef struct { U32 key,mask; } Slot;
static Slot slots[SIZE];
static U64 anchors, families, roots;
static W best;
static U32 bits(U32 x,U32 n){
    U32 a=0;
    for(U32 i=0;i<n;i++){
        U32 d=x%B; x/=B;
        if(d<10 || d>39 || ((1u<<(d-10))&a))return 0;
        a|=1u<<(d-10);
    }
    return a;
}
static void init(void){
    for(unsigned i=0;i<1681;i++)pairs[i]=bits(i,2);
    for(unsigned i=0;i<68921;i++)triples[i]=bits(i,3);
    U32 m=0;
    for(U32 i=0;i<Q5;i++){
        if(i%BLOCK==0)offsets[i/BLOCK]=nslots;
        unsigned flag=bits((U64)m*(m+1)%Q5,5);
        if(flag){
            if(nslots>=SIZE)abort();
            slots[nslots++]=(Slot){i,flag};
        }
        m+=40; if(m>=Q5)m-=Q5;
    }
    printf("# wheel %u\n",nslots);fflush((void*)0);
}
static inline U32 position(U32 t){
    U32 at=offsets[t/BLOCK];
    while(at<nslots && slots[at].key<t)at++;
    return at;
}
static inline int tail(W z,U32 used) {
    if(z>=PRONIC)return 0;
    W x=z/Q10;
    for(unsigned i=0;i<4;i++){
        U32 s=triples[x%68921u];
        if(!s || (s&used))return 0;
        used|=s; x/=68921u;
    }
    return !x && used==GOOD;
}
static inline void segment(U32 left,U32 right,U32 d0,U32 used,W m,W e,U64 low){
    const Slot *end=slots+position(right);
    for(const Slot *s=slots+position(left);s<end;s++){
        if(s->mask&used)continue;
        U32 d=(s->key-left)*40+d0;
        U64 x=low+d;
        U32 r=x%Q5;
        U64 v=x/Q5;
        U32 a=((U64)r*(r+1)/Q5+(2*r+1)*v)%Q5;
        U32 f=used|s->mask;
        U32 u=pairs[a%1681];
        if(!u || (u&f))continue;
        f|=u;
        u=triples[a/1681];
        if(!u || (u&f))continue;
        W z=e+(W)d*(m+m+1+d);
        if(tail(z,f|u)){
            W y=m+d;
            if(!best || best>y)best=y;
        }
    }
}
/* If P is a prefix of 17 places, k = 20*P*41^2 - (41^20-1)/80.
   Then (R+k)(R+k+1) - P*41^22 = (39*F+20*k^2+19*k)/20 = e. */
static inline void cell(W p,U32 used){
    S k=(S)(p*L)-(S)F;
    if(k<-((S)1<<43) || k>((S)1<<59))abort();
    W m=(W)((S)R+k);
    W e=(W)((S)39*(S)F+k*(20*k+19))/20;
    if(e>=10*Q20*B || e+L*(m+m+1+L)<PRONIC)abort();
    U64 low=m%Q10;
    unsigned base=(low%Q5)*INV%Q5;
    unsigned t=(unsigned)(m%40);
    families++;
    for(U32 i=0;i<4;i++){
        U32 d=(residues[i]+40-t)%40;
        U32 l=(base+(U64)d*INV)%Q5;
        U32 n=(L-d+39)/40;
        roots+=n;
        U32 h=n>Q5-l ? Q5-l:n;
        segment(l,l+h,d,used,m,e,low);
        if(h<n)segment(0,n-h,d+40*h,used,m,e,low);
    }
}
static void tree(W p,unsigned depth,unsigned taken){
    if(depth==15){
        anchors++;
        for(unsigned d=10;d<=39;d++){
            unsigned bit=1u<<(d-10); if(taken&bit)continue;
            for(unsigned j=10;j<=39;j++){
                unsigned a=1u<<(j-10);
                if((taken|bit)&a)continue;
                cell((p*41+d)*41+j,taken|bit|a);
                if(best)return;
            }
        }
        if(anchors%50000==0){printf("# checked %llu cells %llu\n",anchors,families);fflush((void*)0);}
        return;
    }
    for(unsigned k=10;k<=39;k++){
        unsigned bit=1u<<(k-10);
        if(taken&bit)continue;
        tree(p*41+k,depth+1,taken|bit);
        if(best || (STOPAT&&anchors>=STOPAT))return;
    }
}
int main(void){
    init();
    W p=0;
    for(unsigned j=1;j<=9;j++)p=41*p+j;
    tree(p,9,0);
    printf("# anchors %llu cells %llu residues %llu\n",anchors,families,roots);
    printf("root %llu %llu\n",(U64)(best>>64),(U64)best);
    return 0;
}
