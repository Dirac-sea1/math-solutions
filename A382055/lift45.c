/* OEIS A382055 at base 45. Independent low-digit traversal.
   Read the endpoint-certified cells from verify45.py. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern int scanf(const char *, ...);
extern int fflush(void *);
extern void abort(void);
#endif
typedef unsigned long long U;
typedef long long S;
typedef unsigned __int128 W;
typedef unsigned I;
static U b[12], rootset[45][45], choices[45], base_digit[45][45];
static U visits[9],complete,hits,groups,nonunit,win;
static W front,center,best;
static I first,second,parity;
static int d;
static inline U bit(unsigned x){return 1ULL<<x;}
static inline I residue(S a){S r=a%45;return (I)(r<0 ? r+45:r);}
static inline void finish(U partial,U r,U pool){
    W P=front+partial;
    W m=center+22*P;
    if(d<0)m-=(I)(-d);else m+=(I)d;
    if(m%b[8]!=r || (P&1)!=parity || m%44*(m%44+1)%44!=22)abort();
    ++complete;
    /* Compute m(m+1) in 11-place limbs. */
    U h=b[11], u=(U)(m/h), v=(U)(m%h);
    W cross=(W)u*(2*v+1)+(W)v*(v+1)/h;
    W hi=(W)u*u+cross/h;
    if(hi!=P)return;
    U lo=(U)((W)v*(v+1)%h)/b[8];
    U mid=(U)(cross%h);
    for(I i=0;i<3;i++){
        U x=bit(lo%45);
        if(!(x&pool))return;
        pool^=x;lo/=45;
    }
    for(I i=0;i<11;i++){
        U x=bit(mid%45);
        if(!(x&pool))return;
        pool^=x;mid/=45;
    }
    if(pool || mid || lo)abort();
    printf("hit %u %d %llu %llu %llu\n",first,d,(U)(P%b[9]),(U)(m>>64),(U)m);
    fflush((void*)0);
    ++hits;
    if(!best || m<best)best=m;
}
static void descend(I j,U r,U high,S gap,U carry,U pool){
    ++visits[j];
    I c=carry%45, g=residue(gap);
    U lowchoices=pool&choices[c];
    while(lowchoices){
        I y=(I)__builtin_ctzll(lowchoices);lowchoices&=lowchoices-1;
        U roots=rootset[c][y];
        while(roots){
            I x=(I)__builtin_ctzll(roots);roots&=roots-1;
            U v=base_digit[g][x];
            if(v==y || !(pool&bit((I)v)))continue;
            U nextpool=pool^bit(y)^bit((I)v);
            U next=high+v*b[j], rt=r+x*b[j];
            if(j==7){
                if(((first+second+next)&1)!=parity)continue;
                ++visits[8];
                finish(next,rt,nextpool|win);
            }else{
                U z=carry+(2*r+1)*x+b[j]*x*x;
                S t=gap+x-22*(S)v;
                if(t%45 || z%45!=y)abort();
                descend(j+1,rt,next,t/45,z/45,nextpool);
            }
        }
    }
}
static void cell(void){
    ++groups;
    U all=0;
    for(I k=12;k<=43;k++)all|=bit(k);
    if(first<12 || first>43 || second<12 || second>43 || first==second ||
       parity>1 || d< -23 || d>44 || ((all^bit(first)^bit(second))&win)!=win)abort();
    U pool=all^bit(first)^bit(second)^win;
    W p=0;
    for(I i=1;i<=11;i++)p=45*p+i;
    front=((p*45+first)*45+second)*b[8];
    S intercept=(S)(center%b[8])+d;
    for(S r=0;r<45;r++){
        I y=(I)(r*(r+1)%45), v=residue((r-intercept)*43);
        if(v==y || !(pool&bit(y)) || !(pool&bit(v)))continue;
        I deriv=(I)(2*r+1)%45;
        if(deriv%3==0 || deriv%5==0)++nonunit;
        for(I c=0;c<45;c++){
            choices[c]=0;
            for(I target=0;target<45;target++)rootset[c][target]=0;
            for(I x=0;x<45;x++){
                I target=(c+deriv*x)%45;
                rootset[c][target]|=bit(x);
                choices[c]|=bit(target);
            }
        }
        S diff=r-intercept-22*v;
        if(diff%45)abort();
        descend(1,(U)r,v,diff/45,(U)(r*(r+1)/45),pool^bit(y)^bit(v));
    }
}
int main(void){
    b[0]=1;
    for(I i=1;i<=11;i++)b[i]=45*b[i-1];
    center=((W)b[11]*b[11]-1)/88;
    for(I g=0;g<45;g++)
        for(I q=0;q<45;q++)base_digit[g][q]=((g+q)*43)%45;
    I prev=0;
    while(scanf("%u %u %d %u %llu",&first,&second,&d,&parity,&win)==5){
        if(prev && first!=prev){
            printf("# through %u cells %llu complete %llu hits %llu\n",prev,groups,complete,hits);
            fflush((void*)0);
        }
        prev=first;
        cell();
    }
    printf("# through %u cells %llu complete %llu hits %llu\n",prev,groups,complete,hits);
    printf("# nonunit starts %llu\n",nonunit);
    for(I i=1;i<=8;i++)printf("# depth %u nodes %llu\n",i,visits[i]);
    printf("root %llu %llu\n",(U)(best>>64),(U)best);
    return 0;
}
