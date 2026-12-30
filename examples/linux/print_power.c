/* Prints 3 to the 5th, with nothing but Linux system calls. */
static long syscall3(long n, long a, long b, long c) {
    long r;
    __asm__ volatile ("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c) : "rcx", "r11", "memory");
    return r;
}

static long power(long n, long x) {
    long r = 1;
    while (n) { if (n & 1) r *= x; x *= x; n >>= 1; }
    return r;
}

static void print(long v) {
    char text[24];
    int at = 24;
    text[--at] = '\n';
    do { text[--at] = '0' + v % 10; v /= 10; } while (v);
    syscall3(1, 1, (long)(text + at), 24 - at);
}

void _start(void) {
    print(power(5, 3));
    syscall3(60, 0, 0, 0);
}
