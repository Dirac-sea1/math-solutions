/* Uniform overshoots for A065075. C17, no nonstandard runtime required. */
#if defined(__STDC_HOSTED__) && __STDC_HOSTED__ && !defined(LEAN_CLANG)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern void *malloc(__SIZE_TYPE__);
extern void free(void *);
extern int atoi(const char *);
#endif

typedef unsigned int U;
static U digits(U x) {
    U s=0;
    while (x) { s+=x%10; x/=10; }
    return s;
}

int main(int argc, char **argv) {
    if (argc!=4) return 1;
    const U L=(U)atoi(argv[1]), K=(U)atoi(argv[2]), W=(U)atoi(argv[3]);
    if (L<1 || L>6 || K<=L || K>24 || W<1 || W>90) return 2;
    U M=1;
    for (U i=0;i<L;i++) M*=10;
    /* At level l, row i is E(M+i,l,.) on [0,Z).
       Parent rows are overwritten in ascending i, after their last use.
       The grid is closed since M+i+9*l < Z in every row. */
    const U R=W+9*(K-L), Z=M+W+9*K;
    U *map[320];
    U *next=malloc((__SIZE_TYPE__)Z*sizeof(U));
    U *sum=malloc((__SIZE_TYPE__)M*sizeof(U));
    if (!next || !sum || R>320) return 3;
    for (U t=0;t<Z;t++) next[t]=0;
    for (U t=0;t<M;t++) sum[t]=digits(t);
    for (U i=0;i<R;i++) {
        map[i]=malloc((__SIZE_TYPE__)Z*sizeof(U));
        if (!map[i]) return 4;
        /* Every non-skipped M-block takes exactly one jump, even at M+i=M. */
        for (U t=0;t<M;t++) map[i][t]=t+i+sum[t];
        for (U t=M;t<Z;t++) map[i][t]=t-M;
    }
    free(sum);
    U stamp=0;
    for (U l=L+1;l<=K;l++) {
        U n=W+9*(K-l);
        for (U i=0;i<n;i++) {
            U *a=map[i];
            /* Cache the other nine children for each distinct first exit.
               Offsets fit in 20 bits. At most 4095 row updates per epoch. */
            if (++stamp==4096) {
                for (U v=0;v<Z;v++) next[v]=0;
                stamp=1;
            }
            for (U t=0;t<Z;t++) {
                U x=a[t], v=next[x];
                if ((v>>20)!=stamp) {
                    U y=x;
                    for (U j=1;j<=9;j++) y=map[i+j][y];
                    v=next[x]=(stamp<<20)|y;
                }
                a[t]=v & 1048575u;
            }
        }
        for (U i=n;i<n+9;i++) free(map[i]);
    }
    printf("d,k,B,count,min,max,phase,first,last\n");
    for (U i=0;i<W;i++) {
        const U d=M+i, B=d+9*K;
        U low=Z, high=0, count=0;
        for (U t=0;t<B;t++) if ((d+t)%3) {
            U x=map[i][t];
            if (x>=B || !((d+1+x)%3)) return 5;
            if (x<low) low=x;
            if (x>high) high=x;
            count++;
        }
        U phase=0, first=0, last=0;
        if (low==high) {
            last=d+1+digits(low);
            first=last-9*((d-1)/9);
            phase=last%9;
        }
        printf("%u,%u,%u,%u,%u,%u,%u,%u,%u\n",d,K,B,count,low,high,phase,first,last);
        free(map[i]);
    }
    free(next);
    return 0;
}

