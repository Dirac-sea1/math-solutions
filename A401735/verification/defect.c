
/*
 * Direct side enumeration at the one-cell test, with an independent mex
 * at every site, including the deliberately incorrect site in the variant.
 * Works with GCC and Clang. All arrays are zero-based.
 */
#ifdef BUNDLED
int printf(const char*,...);
#else
#include <stdio.h>
#endif

enum { N=1780 };
typedef unsigned long long Mask;
typedef unsigned char Grid[N][N];
static Grid reference, variant;
static int side(Grid a,int x,int y,int d) {
    int c=a[x-d][y];
    return c==a[x][y-d] && c==a[x-d][y-d]?c:-1;
}
static int fill(Grid a,int change) {
    int errors=0, first15=0, firstAP=0, count[64]={0}, seen[N]={0};
    for (int x=0;x<N;x++) for (int y=0;y<=x;y++) {
        Mask used=0;
        for (int d=1;d<=y;d++) {
            int c=side(a,x,y,d);
            if (c>=64) return 1;
            if (c>=0) used|=1ULL<<c;
        }
        int value=0;
        while (value<64 && ((used>>value)&1)) ++value;
        if (value>=64) return 2;
        if (change && x==1711 && y==1711) {
            if (value!=14 || side(a,x,y,24)!=13) return 3;
            value=13;
        }
        if ((used & ((1ULL<<value)-1))!=((1ULL<<value)-1)) return 4;
        if ((used>>value)&1) {
            ++errors;
            if (!(change && x==1711 && y==1711)) return 5;
        }
        if (value>=15 && !first15) {
            if (x!=1779 || y!=1779 || value!=15) return 6;
            first15=1;
        }
        a[x][y]=a[y][x]=value;
        ++count[value];
        if (!first15 && value==14 && y<x) {
            seen[x-y]=1;
            for (int q=1;q<=x;q++) if (seen[q])
                for (int p=1;p<q && q+q-p<=x;p++)
                    if (!firstAP && seen[p] && seen[q+q-p]) {
                        firstAP=1;
                        printf("first AP after (%d,%d), gaps %d %d %d\n",x,y,p,q,q+q-p);
                        if (!change || x!=1779 || y!=1735 || p!=4 || q!=24) return 7;
                    }
        }
    }
    printf("fault=%d failures=%d counts(13..15)=%d %d %d gaps",change,errors,
           count[13],count[14],count[15]);
    for (int i=1;i<N;i++) if(seen[i]) printf(" %d",i);
    printf("\n");
    if (errors!=change || firstAP!=change || !first15) return 8;
    if (count[13]!=896 || count[14]!=130 || count[15]!=1) return 9;
    return 0;
}
int main(void) {
    int status=fill(reference,0);
    if (status) return status;
    status=fill(variant,1);
    if (status) return status;
    int diffs=0;
    for (int x=0;x<N;x++) for (int y=0;y<=x;y++) {
        if(reference[x][y]!=variant[x][y]) {
            printf("changed (%d,%d) %d -> %d\n",x,y,reference[x][y],variant[x][y]);
            if (y!=1711 || (x!=1711 && x!=1735)) return 10;
            ++diffs;
        }
    }
    if (diffs!=2 || reference[1735][1711]!=13 || variant[1735][1711]!=14) return 11;
    int count=0;
    for (int d=1;d<=1711;d++) {
        if (reference[1735-d][1711]>=13 && reference[1735][1711-d]>=13 &&
            reference[1735-d][1711-d]>=13) {
            if (d!=24 || reference[1735-d][1711]!=14 ||
                reference[1735][1711-d]!=13 || reference[1735-d][1711-d]!=13) return 12;
            ++count;
        }
    }
    if (count!=1 || variant[1731][1727]!=14 || variant[1779][1735]!=14) return 13;
    printf("one previous-layer triple at (1735,1711), side 24, colours 14 13 13\n");
    return 0;
}
