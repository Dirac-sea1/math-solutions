/* Four-run verification. Compile with a generated phase.h in the include path.
   All arithmetic in the pressure recursion is integral. */
#include "phase.h"
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
/* Lean's bundled Windows x64 C runtime has the functions but no stdio.h. */
typedef struct stream FILE;
extern FILE *fopen(const char *,const char *);
extern int fclose(FILE *);
extern unsigned long long fwrite(const void *,unsigned long long,unsigned long long,FILE *);
extern int printf(const char*,...);
extern int atoi(const char*);
extern int fflush(FILE*);
extern void *calloc(unsigned long long,unsigned long long);
extern void exit(int);
#endif
typedef unsigned int U;
typedef unsigned long long Ul;
#define NS 160
static int nS,tag[24][5][5],sd[NS],P[NS],Q[NS],X[NS][64],Y[NS][2];
static const U W[4]={0,100000,83928,54369};

static inline U mx(U a,U b){return a>b?a:b;}
static void set(int d,int p,int q){
 int i=++nS;
 tag[d][p][q]=i;sd[i]=d;P[i]=p;Q[i]=q;
}
static int lookup(int d,int p,int q){
 if(p==4&&q==4)return 0;
 if(!tag[d][p][q]){printf("bad pair %d %d %d\n",d,p,q);exit(1);}
 return tag[d][p][q];
}
/* Run length after appending i % b in the relevant coarse cell. */
static int sub(int s,int i){
 int p=i<b?P[s]:Q[s],d=(sd[s]+i/b)%b;
 return p==4?4:(i%b==d?p+1:1);
}
/* P and Q describe consecutive cells. 4 denotes a dead prefix.
   Index 0 denotes two dead cells. */
static void states(void){
 for(int d=0;d<b-1;d++){
  for(int p=1;p<=4;p++)set(d,p,1);
  for(int q=2;q<=4;q++)set(d,1,q);
 }
 for(int i=1;i<4;i++){set(b-1,i,i);set(b-1,4,i);set(b-1,i,4);}
 for(int s=1;s<=nS;s++){
  for(int i=0;i<2*b;i++){
   int p=sub(s,i),q=i==2*b-1?(p==4?1:p):sub(s,i+1);
   X[s][i]=lookup(i%b,p,q);
  }
  Y[s][0]=s;
  int d=(sd[s]+1)%b;
  Y[s][1]=lookup(d,Q[s],d==b-1&&Q[s]!=4?Q[s]:1);
 }
}

typedef struct { U x[6]; } node;
typedef struct { U x[3]; } side;
static node *D,*E,*B,*A;
static side *lefts,*rights;
static node full={{100000,83928,54369,100000,83928,54369}};

static inline U price(U x,int i){
    U y=x*10000, a=cost*W[i];
    if (y<=a) return 0;
    U v=(y-a+lam-1)/lam;
    return v>W[i]?W[i]:v;
}
/* The three states 1,2,3 with a fixed last bit. */
static inline side envelope(const node *w,int n,int start){
    side v={{0,0,0}};
    for(int j=0;j<n;j++)
        for(int i=0;i<3;i++)v.x[i]=mx(v.x[i],w[j].x[start+i]);
    return v;
}
static inline node combine(side a,side c){
    node u={{price(a.x[0]+c.x[1],1),price(a.x[0]+c.x[2],2),price(a.x[0],3),
             price(a.x[1]+c.x[0],1),price(a.x[2]+c.x[0],2),price(c.x[0],3)}};
    return u;
}
/* Children use the refined grid of g subcells per old cell.
   For input bin k the left bins start at g*k and end before g*(k+1).
   The corresponding right range starts at g*k+lo and ends before g*(k+1)+hi. */
static void step(int g,int lo,int hi){
    int n=N/g, shift=lo/g, first=lo%g, span=g+hi-lo;
    if(N%g || lo<0 || hi>N || hi<lo || span>N)exit(3);
    for(int s=0;s<=nS;s++){
        node *w=D+s*N;
        for(int k=0;k<n;k++){
            lefts[s*n+k]=envelope(w+k*g,g,3);
            int j=k*g+first;
            rights[s*n+k]=envelope(w+j,j+span>N?N-j:span,0);
        }
    }
    for(int s=1;s<=nS;s++){
        int *T=g==1?Y[s]:X[s];
        node *out=E+s*N;
        for(int i=0;i<g;i++){
            side *a=lefts+T[i]*n;
            int k=0;
            while(k<n){
                int pos=i*n+k+shift,j=pos/n,start=pos%n;
                int cnt=n-start<n-k?n-start:n-k;
                side *c=rights+T[j]*n+start;
                int u=0;
                while(u<cnt && (start+u)*g+first+span<=N){
                    out[i*n+k+u]=combine(a[k+u],c[u]);
                    u++;
                }
                for(;u<cnt;u++){
                    side z=c[u];
                    int over=(start+u)*g+first+span-N;
                    if(j+1<2*g){
                        side tail=envelope(D+T[j+1]*N,over,0);
                        for(int t=0;t<3;t++)z.x[t]=mx(z.x[t],tail.x[t]);
                    }
                    out[i*n+k+u]=combine(a[k+u],z);
                }
                k+=cnt;
            }
        }
    }
    node *temp=D;D=E;E=temp;
}

static Ul length;
static void run(int count, const int path[][3]){
    for(Ul i=0;i<length;i++)D[i]=B[i];
    for(int j=count-1;j>=0;j--)step(path[j][0],path[j][1],path[j][2]);
    for(Ul i=0;i<length;i++)
        for(int r=0;r<6;r++)A[i].x[r]=mx(A[i].x[r],D[i].x[r]);
}
int main(int argc,char **argv){
    states();
    length=(Ul)(nS+1)*N;
    D=calloc(length,sizeof(node)); E=calloc(length,sizeof(node));
    A=calloc(length,sizeof(node)); B=calloc(length,sizeof(node));
    lefts=calloc(length,sizeof(side));rights=calloc(length,sizeof(side));
    if(!D||!E||!A||!B||!lefts||!rights)return 2;
    for(int k=0;k<N;k++){
        D[k]=E[k]=B[k]=full;
        for(int s=1;s<=nS;s++)if(P[s]==4&&k+minR<=N)B[s*N+k]=full;
    }
    printf("base %d grid %d charge %d rows %d lambda %d\n",b,N,cost,nS,lam);
    for(int it=1;it<=(argc>1?atoi(argv[1]):6);it++){
        for(Ul i=0;i<length;i++)A[i]=B[i];
        run(sizeof(path1)/sizeof(path1[0]),path1);
        run(sizeof(path2)/sizeof(path2[0]),path2);
        Ul changes=0;
        U diff=0;
        for(Ul i=0;i<length;i++)for(int r=0;r<6;r++){
            U v=A[i].x[r]-B[i].x[r];
            if(v)changes++;
            diff=mx(diff,v);
        }
        node *tmp=B;B=A;A=tmp;
        U left=mx(B[tag[0][1][1]*N+N-1].x[3],B[tag[1][1][1]*N].x[3]);
        U right=mx(B[tag[1][1][1]*N+N/2-1].x[1],B[tag[1][1][1]*N+N/2].x[1]);
        U top=price(left+right,1);
        printf("iteration %d increases %llu maximum %u children %u %u root %u\n",
             it,changes,diff,left,right,top);
        fflush(0);
        if(!changes && top<100000){
            FILE *file=fopen("bounds.bin","wb");
            if(!file)return 6;
            for(int s=1;s<=nS;s++){
                U header[3]={(U)sd[s],(U)P[s],(U)Q[s]};
                if(fwrite(header,sizeof(U),3,file)!=3 ||
                   fwrite(B+s*N,sizeof(node),N,file)!=N)return 6;
            }
            return fclose(file)?6:0;
        }
        if(top==100000)return 5;
    }
    return 4;
}

