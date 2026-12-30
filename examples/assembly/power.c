// gcc -O0 -S -fcf-protection=none -fno-asynchronous-unwind-tables -fno-stack-protector power.c
long power(long n, long x) {
    long r = 1;
    while (n) {
        if (n % 2) r *= x;
        x *= x;
        n /= 2;
    }
    return r;
}
