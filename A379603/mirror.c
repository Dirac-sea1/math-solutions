/* Independent replay of the A379603 odd-length bound. Enumerate y
   directly from both ends. A finite-state transducer checks 2y-q-1. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern int fflush(void *);
extern void abort(void);
#endif
typedef unsigned long long U;
typedef unsigned __int128 W;
typedef unsigned I;
#define NB 10077696u
#define CAP 14000000u
#define BASE 100000000u
#define RAD 10000u
static W pow10[39];
static I go[8][10],down[3][10],small[10],good[10000],locations[NB+1];
static U leading[CAP],count[39],joined[39],passed[39],hits[39];
static I rear[CAP],q,H,K,mark,nb,total,last,first;
static inline void save(W x,I code,I pass){
    if(!pass){
        ++locations[code+1];
        return;
    }
    I where=--locations[code+1];
    if(where>=total)abort();
    W D=x/pow10[K];
    rear[where]=(I)(D%BASE);
    leading[where]=(U)(D/BASE);
}
/* If the high i-digit prefix of y is x, the normalized square starts
   with (x+theta)^2/10^i, 0<=theta<1. The first i-3 digits after q
   therefore equal floor(x^2/10^i) after removing q. */
static void top(I state,W x,W rem,W p,I depth,I key,I pass){
    if(depth==H){save(x,key,pass);return;}
    W P=10*p;
    for(I d=0;d<=9;d++){
        I ns=go[state][d];if(!ns)continue;
        W X=x*10+d;
        W t=100*rem+20*d*x+d*d;
        if(t<6*P || t>=10*P)continue;
        W rest=t-(t>=8*P?(t>=9*P?9:8):(t>=7*P?7:6))*P;
        if(100*(rest+2*X+1)<66*P)continue;
        top(ns,X,rest,P,depth+1,(key*6+small[d])%nb,pass);
    }
}
static void tops(I pass){
    for(I x=0;x<=167;x++){
        I st=go[go[go[2][x/100]][x/10%10]][x%10];
        if(!st || x*x/1000!=q || x*x%1000+2*x+1<660)continue;
        I code=(small[x/100]*36+small[x/10%10]*6+small[x%10])%nb;
        top(st,x,x*x%1000,1000,3,code,pass);
    }
}
static inline I block(I n){return good[n%RAD] && good[n/RAD];}
/* Work in groups of four decimal digits, multiplying one diagonal
   at a time and checking it as soon as the outgoing carry is known. */
static void whole(I i,W low,I idx){
    I r[17]={0};
    I k=0;
    while(low){r[k++]=(I)(low%RAD);low/=RAD;}
    W D=((W)leading[idx]*BASE+rear[idx])*pow10[i%4];
    k=i/4;
    while(D){if(k>=17)abort();r[k]+=(I)(D%RAD);D/=RAD;k++;}
    for(k=0;k<16;k++)if(r[k]>=RAD){r[k]-=RAD;++r[k+1];}
    if(r[16])abort();
    I w=H-K+i, length=2*w-3;
    U carry=0;
    for(k=0;k<32;k++){
        U diag=carry;
        I firstj=k>=16?k-15:0;
        I lastj=k>=16?15:k;
        for(I j=firstj;j<=lastj;j++)diag+=(U)r[j]*r[k-j];
        I part=(I)(diag%RAD);
        carry=diag/RAD;
        if(4*k+4<=length){
            if(!good[part])return;
        }else{
            for(I a=0;a<4;a++){
                I pos=4*k+a;
                if(pos<length){
                    if(part%10<6)return;
                }else{
                    I e=pos==length?q%10:pos==length+1?q/10:0;
                    if(part%10!=e)return;
                }
                part/=10;
            }
        }
    }
    if(carry)abort();
    ++hits[i];
    printf("hit %u %u ",q,w);
    int a=15;
    while(a>0 && !r[a])--a;
    printf("%u",r[a]);
    while(a>0){--a;printf("%04u",r[a]);}
    printf("\n");fflush((void*)0);
}
static inline void match(I i,W low,W carry,I key){
    ++count[i];
    I start=locations[key+1],end=key+1<nb?locations[key+2]:total;
    if(start>end || end>total)abort();
    if(start==end)return;
    joined[i]+=end-start;
    if(i<8){
        for(I j=start;j<end;j++){++passed[i];whole(i,low,j);}
        return;
    }
    U t=2*(U)(low%BASE),v=(U)(carry%BASE);
    for(I j=start;j<end;j++){
        U z=t*rear[j]+v;
        if(!block((I)(z%BASE)))continue;
        ++passed[i];
        whole(i,low,j);
    }
}
static void lower(I i,W y,W carry,I state,I key){
    if(i>=first)match(i,y,carry,key);
    if(i==last)return;
    for(I d=0;d<=9;d++){
        I tag=down[state][d];
        if(!tag)continue;
        W x=carry+2*d*y;
        if(x%10<6)continue;
        W next=x/10+pow10[i-1]*d*d;
        lower(i+1,y+pow10[i]*d,next,tag-1,key/6+mark*small[d]);
    }
}
static void scan(I h,I k,I low,I high,I c){
    q=c;H=h;K=k;
    first=low-(h-k);last=high-(h-k);
    if(h>35 || k<1 || k>9 || h-k>26 || h<=k || first<k+2 || last>38 || first>last)abort();
    mark=1;for(I j=1;j<K;j++)mark*=6;
    nb=6*mark;
    for(I j=0;j<=nb;j++)locations[j]=0;
    tops(0);
    for(I j=0;j<nb;j++)locations[j+1]+=locations[j];
    total=locations[nb];
    if(!total)return;
    if(total>CAP)abort();
    tops(1);
    if(locations[1])abort();
    for(I j=0;j<39;j++)count[j]=joined[j]=passed[j]=hits[j]=0;
    printf("index %u %u %u %u\n",q,H,K,total);fflush((void*)0);
    for(int y=0;y<100;y++){
        int z=y*y%100, a=2*y-(int)q-1;
        if(z/10<6 || z%10<6)continue;
        int st=a<0?-1:a/100;
        int t=a-100*st;
        if(t/10>=4 || t%10>=4)continue;
        lower(2,(I)y,(I)(y*y/100),(I)(st+1),0);
    }
    for(I i=first;i<=last;i++)
        printf("count %u %u %llu %llu %llu %llu\n",q,i+h-k,count[i],joined[i],passed[i],hits[i]);
    fflush((void*)0);
}
#ifndef LIMIT
#define LIMIT 64
#endif
int main(void){
    pow10[0]=1;
    for(I i=1;i<=38;i++)pow10[i]=pow10[i-1]*10;
    for(I i=0;i<RAD;i++)good[i]=(i%10>=6 && i/10%10>=6 && i/100%10>=6 && i/1000>=6);
    for(int d=0;d<=9;d++)for(int a=-1;a<=1;a++){
        int t=2*d+a;
        int c=t<0?-1:t/10;
        if(t-10*c>3)continue;
        if(d%5>2)abort();
        small[d]=(I)(d/5*3+d%5);
        down[a+1][d]=(I)(c+2);
        for(I s=1;s<=7;s++)if(s&(1u<<(c+1)))go[s][d]|=1u<<(a+1);
    }
    scan(3,1,5,6,2);scan(3,1,5,6,3);
    for(I i=0;i<=27;i++){
        scan(5,2,7,13,i);
        if(!total)continue;
        printf("quotient %u %u\n",i,total);
        scan(10,4,14,21,i);
        scan(19,6,22,31,i);
        scan(26,8,32,40,i);
        scan(35,9,41,LIMIT,i);
    }
}
