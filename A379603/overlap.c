/* A379603. Exhaust the candidate quotients of odd lengths by
   matching decimal prefixes and suffixes in a shared strip. */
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
#define BASE 1000000000u
#define CAP 10500000u
#define SLOTS 1048576u
static W ten[39];
static I offsets[SLOTS+1],cursor[SLOTS];
static U packed[CAP],low_count[40],joined[40],passed[40],hits[40];
static I q,H,J,gapdigits,mask,start,stop;
static unsigned char good3[1000];
static inline I add(I t,I d){return (t>>2)|(d<<(2*J-2));}
static void record(W x,W code,I pass){
    I key=(I)code&mask;
    if(!pass){++offsets[key+1];return;}
    I idx=cursor[key]++;
    if(idx>=offsets[key+1] || idx>=CAP)abort();
    W upper=x/ten[J];
    U high=(U)(code>>(2*(J+9)));
    if(high>>32)abort();
    packed[idx]=(high<<32)|(U)(upper%BASE);
}
/* X is a leading decimal word of A, i places, p=10^i.
   r=250 X^2 - v*100*p where v denotes the selected quotient and
   the first i-2 digits of the lower square block. */
static void extend_high(W p,W x,W r,W code,I i,I pass){
    if(i==H){record(x,code,pass);return;}
    W P=p*10;
    for(I d=0;d<=3;d++){
        W X=10*x+d;
        W u=100*r+5000*x*d+250*d*d;
        if(u<600*P || u>=1000*P)continue;
        W R=u-(u>=800*P?(u>=900*P?900:800):(u>=700*P?700:600))*P;
        if(R+180*X+33>=66*P)extend_high(P,X,R,4*code+d,i+1,pass);
    }
}
static void high_pass(I pass){
    for(int a=0;a<4;a++)for(int b=0;b<4;b++){
        int x=10*a+b;
        int r=250*x*x-(int)q*10000;
        if(r>=10000 || r+180*x+33<6600)continue;
        if(r<0)abort();
        extend_high(100,(I)x,(I)r,(I)(4*a+b),2,pass);
    }
}
static void build(void){
    for(I i=0;i<=mask+1;i++)offsets[i]=0;
    high_pass(0);
    for(I i=0;i<=mask;i++){
        offsets[i+1]+=offsets[i];
        cursor[i]=offsets[i];
    }
    if(offsets[mask+1]>CAP)abort();
    high_pass(1);
    for(I i=0;i<=mask;i++)if(cursor[i]!=offsets[i+1])abort();
    printf("index %u %u %u %u\n",q,H,J,offsets[mask+1]);fflush((void*)0);
}
static inline I nine(I z){
    return good3[z%1000] && good3[z/1000%1000] && good3[z/1000000];
}
/* Exact square of y=u+5*D*10^(i-1) using 9-digit limbs. */
static void inspect(I i,W u,U entry){
    U digit[8]={0},sq[16]={0};
    U part=entry>>32,dec=0;
    for(int k=15;k>=0;k--)dec=10*dec+((part>>(2*k))&3);
    W d=(W)dec*BASE+(I)entry;
    W extra=5*d*ten[(i-1)%9];
    I k=0;
    while(u){digit[k++]=(U)(u%BASE);u/=BASE;}
    k=(i-1)/9;
    while(extra){
        if(k>=8)abort();
        digit[k++]+=(U)(extra%BASE);extra/=BASE;
    }
    for(k=0;k<7;k++){digit[k+1]+=digit[k]/BASE;digit[k]%=BASE;}
    if(digit[7]>=BASE)abort();
    for(k=0;k<8;k++)for(I j=0;j<8;j++)sq[k+j]+=digit[k]*digit[j];
    for(k=0;k<15;k++){sq[k+1]+=sq[k]/BASE;sq[k]%=BASE;}
    I width=i+gapdigits, length=2*width-3, limbs=length/9;
    for(k=0;k<limbs;k++)if(!nine((I)sq[k]))return;
    for(k=0;k<length%9;k++){
        if(sq[limbs]%10<6)return;
        sq[limbs]/=10;
    }
    /* A two-digit quotient can straddle two limbs. */
    U quo=sq[limbs]+sq[limbs+1]*(U)ten[9-length%9];
    if(quo!=q)return;
    for(k=limbs+2;k<16;k++)if(sq[k])return;
    ++hits[i];
    printf("hit %u %u ",q,width);
    int top=7;
    while(top && digit[top]==0)--top;
    printf("%llu",digit[top]);
    while(top>0){--top;printf("%09llu",digit[top]);}
    printf("\n");fflush((void*)0);
}
static inline void match(I i,W y,W carry,I tag){
    ++low_count[i];
    I begin=offsets[tag],end=offsets[tag+1];
    joined[i]+=end-begin;
    if(begin==end)return;
    if(i<11){
        for(I k=begin;k<end;k++){++passed[i];inspect(i,y,packed[k]);}
        return;
    }
    U a=(U)(y%BASE),c=(U)(carry%BASE);
    for(I k=begin;k<end;k++){
        U code=packed[k];
        if(!nine((I)((c+a*(I)code)%BASE)))continue;
        ++passed[i];
        inspect(i,y,code);
    }
}
/* y=(A_low+q+1)/2, carry=floor(y^2/10^i). An extension by d
   adds 5*d*10^(i-1) to y. At i>=3 the new digit is (carry+d*y)%10. */
static void extend_low(I i,W y,W carry,I tag){
    if(i>=start)match(i,y,carry,tag);
    if(i==stop)return;
    W Y=5*ten[i-1],Z=25*ten[i-2];
    for(I d=0;d<4;d++){
        W z=carry+y*d;
        if(z%10<6)continue;
        extend_low(i+1,y+Y*d,(z+Z*d*d)/10,add(tag,d));
    }
}
static void scan(I hh,I jj,I a,I b,I qq){
    H=hh;J=jj;q=qq;gapdigits=H-J;
    start=a-gapdigits;stop=b-gapdigits;mask=(1u<<(2*J))-1;
    if(J<1 || J>10 || H<2 || H>35 || J>=H || gapdigits>25 ||
       start<3 || stop>39 || start>stop || start<J ||
       (a-H<4 && (a-H!=3 || q>25)))abort();
    for(I i=0;i<40;i++)low_count[i]=joined[i]=passed[i]=hits[i]=0;
    build();
    for(I t=0;t<=333;t++){
        if(t%10>3 || (t/10)%10>3 || (t+q+1)%2)continue;
        I y=(t+q+1)/2;
        if(!good3[y*y%1000])continue;
        I tag=add(add(add(0,t%10),t/10%10),t/100);
        extend_low(3,y,y*y/1000,tag);
    }
    for(I i=start;i<=stop;i++)
        printf("count %u %u %llu %llu %llu %llu\n",q,i+gapdigits,low_count[i],joined[i],passed[i],hits[i]);
    fflush((void*)0);
}
#ifndef MAXW
#define MAXW 64
#endif
int main(void){
    ten[0]=1;
    for(I i=1;i<=38;i++)ten[i]=10*ten[i-1];
    for(I i=0;i<1000;i++)good3[i]=i%10>=6 && i/10%10>=6 && i/100>=6;
    scan(2,1,5,6,2);
    scan(2,1,5,6,3);
    for(I j=0;j<=27;j++){
        q=j;H=2;J=1;mask=3;
        for(I k=0;k<=4;k++)offsets[k]=0;
        high_pass(0);
        I n=offsets[1]+offsets[2]+offsets[3]+offsets[4];
        if(!n)continue;
        printf("quotient %u %u\n",j,n);
        scan(3,1,7,12,j);
        scan(8,3,13,20,j);
        scan(16,5,21,29,j);
        scan(25,8,30,38,j);
        scan(35,10,39,MAXW,j);
    }
    return 0;
}
