/* Exhaustive residual tests for the genuine common-entrance construction. */
extern int printf(const char*,...);
extern int atoi(const char*);
typedef unsigned long long Count;
typedef unsigned Mask;
static unsigned char ds[100000];
static int g,h,p,limit,lo,hi;
static Count cells[10],deep[10];
static int latest[32],largest[32];
static Count terms;
static Mask lost;
static int ex[32];
static int s(int x){return ds[x%100000]+ds[x/100000];}

static Mask test(int i,int H,int v,Mask need){
    int N=i<7?180:(i==7?80000:(i==8?480000:4600000));
    int B=54;
    int initial=s(h)+s(v);
    for(int u=0;u<=2*B && need;u++){
        int b=(u%2==0?-u/2:u/2+1);
        if((g+b-p)%9)continue;
        int z=v;
        for(int j=0;j<N;j++){
            int d=b+s(h+j*g)+s(z)-initial;
            terms++;
            if(d>=lo && d<=hi && (need & (1u<<d))){
                if(j>latest[d])latest[d]=j;
                if(i>largest[d])largest[d]=i;
                need ^= 1u<<d;
                if(!need)break;
            }
            z+=d;
            if(z<0 || z>=H)break;
        }
    }
    return need;
}

static void visit(int i,int H,int v,Mask need){
    need &= ~lost;
    if(!need)return;
    cells[i]++;
    need=test(i,H,v,need);
    if(!need)return;
    deep[i]++;
    if(i==limit){
        for(int t=lo;t<=hi;t++)if(need & (1u<<t))ex[t]=v;
        lost |= need;
    }else{
        for(int j=0;j<10;j++)visit(i+1,10*H,v+j*H,need);
    }
}
int main(int argc,char**argv){
    if(argc!=6)return 1;
    g=atoi(argv[1]);int ht=atoi(argv[2]);limit=atoi(argv[3]);
    lo=atoi(argv[4]);hi=atoi(argv[5]);
    if(g<=0 || g>100 || ht<0 || ht>100 || limit<4 || limit>9 || lo<0 || hi<lo || hi>31)return 2;
    for(int i=1;i<100000;i++)ds[i]=ds[i/10]+i%10;
    Mask targets=0;
    for(int t=lo;t<=hi;t++)if((g+t)%3)targets |= 1u<<t;
    for(h=0;h<=ht;h++)for(p=1;p<9;p++)if(p%3){
        Mask prev=lost;
        for(int u=0;u<10000;u++)visit(4,10000,u,targets);
        for(int t=lo;t<=hi;t++)if((prev^lost)&(1u<<t))
            printf("failure,%d,%d,%d,%d,%d\n",g,h,p,t,ex[t]);
    }
    for(int i=4;i<=limit;i++)printf("depth,%d,%llu,%llu\n",i,cells[i],deep[i]);
    for(int t=lo;t<=hi;t++)if((targets&~lost)&(1u<<t))
        printf("passed,%d,%d,%d,%d,%d\n",g,ht,t,largest[t],latest[t]);
    printf("terms,%llu\n",terms);
    return 0;
}
