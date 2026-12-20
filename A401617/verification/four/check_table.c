/* Independent table checker. Uses direct ranges and does not generate a fixed point. */
#include "audit.h"
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
typedef struct stream FILE;
extern FILE *fopen(const char *,const char *);
extern int fclose(FILE *);
extern int fgetc(FILE *);
extern unsigned long long fread(void *,unsigned long long,unsigned long long,FILE *);
extern int printf(const char *,...);
extern void *calloc(unsigned long long,unsigned long long);
extern void exit(int);
#endif

typedef unsigned int uint;
enum {dead=4, rows=7*base+3};
typedef struct {uint w[6];} vector;
typedef struct {int last,first,second;} summary;
static int number[base][5][5];
static summary info[rows];
static vector table[rows][grid], layer1[rows][grid], layer2[rows][grid];
static const uint wt[6]={100000,83928,54369,100000,83928,54369};
static void demand(int cond){if(!cond)exit(10);}

static void load_table(void){
    FILE *f=fopen("bounds.bin","rb");
    demand(f!=0);
    for(int k=0;k<grid;k++)for(int r=0;r<6;r++)table[0][k].w[r]=wt[r];
    for(int j=1;j<rows;j++){
        uint id[3];
        demand(fread(id,sizeof(uint),3,f)==3);
        demand(id[0]<base && id[1]>=1 && id[1]<=4 && id[2]>=1 && id[2]<=4);
        int d=id[0],p=id[1],q=id[2];
        demand((p!=dead || q!=dead) && (d+1==base?
                 (p==q || p==dead || q==dead):(p==1 || q==1)));
        demand(number[d][p][q]==0);
        number[d][p][q]=j;
        info[j]=(summary){d,p,q};
        demand(fread(table[j],sizeof(vector),grid,f)==grid);
        for(int k=0;k<grid;k++)for(int r=0;r<6;r++){
            uint x=table[j][k].w[r];
            demand(x<=wt[r]);
            if(p==dead && k+bottom<=grid)demand(x==wt[r]);
        }
    }
    demand(fgetc(f)==-1 && fclose(f)==0);
}

/* Construct a row of all subcells and record the states of adjacent pairs. */
static void cells(summary s,int g,int *out){
    int p[2*base],d[2*base];
    for(int i=0;i<2*g;i++){
        d[i]=(s.last+(i>=g))%base;
        p[i]=i<g?s.first:s.second;
        if(g!=1){
            if(p[i]!=dead)p[i]=(i%base==d[i]?p[i]+1:1);
            d[i]=i%base;
        }
    }
    for(int i=0;i<2*g;i++){
        int q=i+1<2*g?p[i+1]:(d[i]==base-1 && p[i]!=dead?p[i]:1);
        out[i]=number[d[i]][p[i]][q];
        demand(out[i]!=0 || (p[i]==dead && q==dead));
    }
}

static uint push(uint sum,uint w){
    long long r=(long long)10000*sum-(long long)w*price;
    if(r<=0)return 0;
    if(r>=16500LL*w)return w;
    return (uint)((r-1)/16500+1);
}
static void verify_path(int count,const int schedule[][3]){
    vector (*src)[grid]=table;
    for(int i=count-1;i>=0;i--){
        vector (*dest)[grid]=src==layer1?layer2:layer1;
        int g=schedule[i][0],low=schedule[i][1],high=schedule[i][2];
        demand((g==base || g==1) && 0<=low && low<=high && high<=grid);
        for(int k=0;k<grid;k++)dest[0][k]=table[0][k];
        for(int j=1;j<rows;j++){
            int addr[2*base];
            cells(info[j],g,addr);
            for(int k=0;k<grid;k++){
                uint a[3]={0},c[3]={0};
                for(int t=g*k;t<g*(k+1);t++){
                    vector *v=&src[addr[t/grid]][t%grid];
                    for(int r=0;r<3;r++)if(v->w[3+r]>a[r])a[r]=v->w[3+r];
                }
                for(int t=g*k+low;t<g*(k+1)+high && t<2*g*grid;t++){
                    vector *v=&src[addr[t/grid]][t%grid];
                    for(int r=0;r<3;r++)if(v->w[r]>c[r])c[r]=v->w[r];
                }
                for(int r=0;r<3;r++){
                    dest[j][k].w[r]=push(a[0]+(r==2?0:c[r+1]),wt[r]);
                    dest[j][k].w[r+3]=push(c[0]+(r==2?0:a[r+1]),wt[r]);
                }
            }
        }
        src=dest;
    }
    for(int j=0;j<rows;j++)for(int k=0;k<grid;k++)for(int r=0;r<6;r++)
        demand(src[j][k].w[r]<=table[j][k].w[r]);
    printf("PASS path %d inequalities %d\n",count,rows*grid*6);
}
int main(void){
    load_table();
    verify_path(sizeof(shorter)/sizeof(shorter[0]),shorter);
    verify_path(sizeof(longer)/sizeof(longer[0]),longer);
    int p=number[0][1][1],q=number[1][1][1];
    uint left=table[p][grid-1].w[3],right=table[q][grid/2-1].w[1];
    if(table[q][0].w[3]>left)left=table[q][0].w[3];
    if(table[q][grid/2].w[1]>right)right=table[q][grid/2].w[1];
    uint upper=push(left+right,wt[0]);
    demand(upper<=ceiling);
    printf("PASS base %d root %u\n",base,upper);
    return 0;
}
