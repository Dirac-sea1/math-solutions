/* Independent complemented scan. Process one unweighted phase slice at a
   time and count its leaf cells with weight 10^(9-level). */
extern int printf(const char *, ...);
extern int atoi(const char *);
typedef unsigned long long U64;
static unsigned char s4[10000];
static unsigned char sc[800000];
static int base, phase, h, earliest_max;
static U64 count[26], work, nodes;
static int score(int x) {
    return s4[x%10000]+s4[x/10000%10000]+x/100000000;
}
static int power[10] = {1,10,100,1000,10000,100000,1000000,10000000,100000000,1000000000};

/* A local state is the deficit below the right end minus one.
   At the very first step the additive tag is the signed value b. */
static int verify(int level,int w,int todo) {
    int H = power[level], initial = score(w);
    int max = (level <= 6 ? 180 : (level==7 ? 50000 : (level==8 ? 240000 : 800000)));
    int tag = 0;
    while ((base+tag)%9 != phase) ++tag;
    ++nodes;
    for (int round=0; round<(level>=7?2:1); ++round) {
        int steps=round==0?180:max;
        for (int choice=0; choice<14; ++choice) {
            int b = choice<7 ? tag+9*choice : tag-9*(choice-6);
            if (b < -54 || b > 54) continue;
            int z=w, adj=b+initial-score(h);
            for (int n=0; n<steps; ++n) {
                int change=score(z)-adj-sc[n];
                ++work;
                if (change >= -25 && change <= -13 && (todo & (1<<(-change)))) {
                    if ((base-change)%9 != (phase*(1<<(n%6)))%9) return 3;
                    count[-change]+=power[9-level];
                    if(n>earliest_max) earliest_max=n;
                    todo-=1<<(-change);
                    if(!todo)return 0;
                }
                z+=change;
                if (z<0 || z>=H) break;
            }
        }
    }
    if(level==9) {
        printf("unfinished %d %d %d %d %d\n",base,h,phase,w,todo);
        return 4;
    }
    for (int i=0; i<10; ++i) {
        int failed=verify(level+1,w+i*H,todo);
        if (failed) return failed;
    }
    return 0;
}

int main(int argc,char **argv){
    if(argc!=2)return 1;
    for(int j=1;j<10000;j++) s4[j]=(unsigned char)(j%10+j/10%10+j/100%10+j/1000);
    base=atoi(argv[1]);
    if (base<1 || base>9) return 2;
    int all=base==1?(1<<13):0;
    for(int s=21;s<=25;s++)if((base+s)%3)all+=1<<s;
    for (h=0;h<=base;h++) {
        for(int n=0;n<800000;n++)sc[n]=(unsigned char)score(h+n*base);
        for (phase=1;phase<9;phase++)if(phase%3!=0) {
            for (int w=0;w<10000;w++) {
                int rc=verify(4,w,all);
                if(rc)return rc;
            }
        }
    }
    for(int s=13;s<=25;s++)if(all & (1<<s)){
        if (count[s] != (U64)6*(base+1)*1000000000)return 5;
    }
    printf("checked,%d,%llu,%d,%llu\n",base,nodes,earliest_max,work);
    return 0;
}
