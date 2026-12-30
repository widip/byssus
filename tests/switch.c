// A switch that gcc turns into a table of addresses, and functions called through pointers.
static long syscall3(long n, long a, long b, long c) {
    long r;
    __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c) : "rcx", "r11", "memory");
    return r;
}

static long calculate(long op, long a, long b) {
    switch (op) {
    case 0: return a + b;
    case 1: return a - b;
    case 2: return a * b;
    case 3: return a & b;
    case 4: return a | b;
    case 5: return a ^ b;
    case 6: return b - 7 * a;
    }
    return -1;
}

static long twice(long x) { return 2 * x; }
static long next(long x) { return x + 1; }
static long square(long x) { return x * x; }
static long (*const table[])(long) = {twice, next, square};

void _start(void) {
    char out[10];
    for (long i = 0; i < 9; i++) {
        long (*volatile f)(long) = table[i % 3];
        out[i] = 'a' + (f(calculate(i, 12, 5)) & 15);
    }
    out[9] = '\n';
    syscall3(1, 1, (long)out, 10);
    syscall3(60, 3, 0, 0);
}
