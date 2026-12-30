// gcc -O0 -S -fcf-protection=none -fno-asynchronous-unwind-tables -fno-stack-protector fifth.c
long fifth(long x) {
    long y = x * x;
    return y * y * x;
}
