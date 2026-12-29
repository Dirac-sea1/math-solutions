/*
 * Scan A401735 by colour and then by column.  This is a C implementation
 * of the reverse-row / antidiagonal idea in Alper Ferudun's OEIS A401737
 * code. The emitted masks, prefix stream and checks are for the positive
 * gap question only. The zero layer uses the A401735 disjoint-bit test.
 *
 * Usage: forward N H PATH
 * Emit the first H cells in each threshold set T >= c (c >= 10) to PATH.
 * Columns: c, x, y, indicator of T(x,y) > c. The summary is on stdout.
 */
#ifdef BUNDLED
typedef unsigned long long U;
typedef void FILE;
int printf(const char*,...);
void* calloc(U,U);
void* memset(void*,int,U);
void* memcpy(void*,const void*,U);
int atoi(const char*);
int fflush(void*);
FILE *fopen(const char *,const char*);
int fprintf(FILE*,const char*,...);
int fclose(FILE *);
#else
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>
typedef unsigned long long U;
_Static_assert(ULLONG_MAX == 18446744073709551615ULL, "Requires 64-bit U");
#endif

#define SET(row,i) ((row)[(i)>>6] |= 1ULL<<((i)&63))

int main(int argc, char **argv) {
    if (argc!=4) return 1;
    int n=atoi(argv[1]), limit=atoi(argv[2]);
    if (n<2 || n>120000 || limit<0) return 1;
    int words=((n+63)>>6)+4, base=(words-3)*64;
    U size=(U)n*words;
    U *r=calloc(size,8), *s=calloc(2*size,8), *left=calloc(size,8);
    U *av=calloc(words,8), *before=calloc(words,8);
    FILE *f=fopen(argv[3],"w");
    if (!r || !s || !left || !av || !before || !f) return 2;
    U zeros=0;
    for (int x=0; x<n; ++x) {
        U *l=left+(U)x*words;
        for (int y=0; y<=x; ++y) {
            if (x&y) SET(l,y);
            else ++zeros;
        }
    }
    printf("0 1 1 %llu 0\n",zeros);
    for (int c=1; c<n; ++c) {
        memset(r,0,8*size);
        memset(s,0,16*size);
        int stopx=-1, stopy=-1, written=0;
        U total=0;
        for (int x=0; x<n; ++x) {
            U *l=left+(U)x*words, *rx=r+(U)x*words;
            int first=0,last=x>>6;
            while (first<=last && !l[first]) ++first;
            if (first>last) continue;
            while (!l[last]) --last;
            memcpy(av+first,l+first,8*(last-first+1));
            int emit=c>=10 && written<limit;
            if (emit) memcpy(before+first,av+first,8*(last-first+1));
            for (int w=first; w<=last; ++w) while (av[w]) {
                int y=(w<<6)+__builtin_ctzll(av[w]);
                U *z=s+(U)(x+y)*words, *q=r+(U)y*words;
                /* Mark the current cell and its transpose before testing
                 * later sites. This includes the possible tip (x,x). */
                SET(rx,base-y);
                SET(q,base-x);
                SET(z,x);
                SET(z,y);
                l[w]^=av[w]&-av[w];
                ++total;
                /* At i >= y, z tests (x+y-i,i) and q tests (x+y-i,y).
                 * At i=y the intersection also clears the current bit. */
                int offset=base-x-y+64*w;
                int shift=offset&63;
                U *a=av+w,*t=z+w,*b=q+(offset>>6);
                for (int j=0; j<=last-w; ++j) {
                    U aligned=(b[j]>>shift) | ((b[j+1]<<(63-shift))<<1);
                    a[j]&=~(t[j] & aligned);
                }
            }
            if (stopx<0) {
                int j=first;
                while (j<=last && !l[j]) ++j;
                if (j<=last) {stopx=x; stopy=64*j+__builtin_ctzll(l[j]);}
            }
            if (emit) for (int j=first; j<=last && written<limit; ++j) {
                for (U u=before[j]; u && written<limit; u&=u-1) {
                    int i=__builtin_ctzll(u);
                    if (fprintf(f,"%d\t%d\t%d\t%d\n",c,x,64*j+i,(int)((l[j]>>i)&1))<0)
                        return 4;
                    ++written;
                }
            }
        }
        printf("%d %d %d %llu %d\n",c,stopx,stopy,total,written);
        fflush(0);
        if (stopx<0) break;
    }
    return fclose(f)==0?0:5;
}
