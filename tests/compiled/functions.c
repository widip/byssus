long power(long n,long x){ long r=1; while(n){ if(n&1) r*=x; x*=x; n>>=1;} return r; }
long power5(long x){return x*x*x*x*x;}
long fact(long n){ return n<2?1:n*fact(n-1);}
long fib(long n){ return n<2?n:fib(n-1)+fib(n-2);}
long gcd(long a,long b){ while(b){ long t=a%b; a=b; b=t;} return a;}
long collatz(long n){ long c=0; while(n!=1 && c<1000){ n = n&1 ? 3*n+1 : n/2; c++;} return c;}
static const int tab[8]={3,1,4,1,5,9,-2,6};
long look(long i){ return tab[i&7]; }
long sum(long n){ long s=0; for(long i=0;i<n;i++) s+=tab[i&7]*i; return s;}
long sieve(long n){ char a[64]; for(int i=0;i<64;i++)a[i]=1; long c=0; if(n>64)n=64; for(long i=2;i<n;i++){ if(a[i]){c++; for(long j=i*i;j<n;j+=i)a[j]=0;}} return c;}
long mix(long a,long b,long c){ unsigned x=a; int y=b; return (x>>3)^(y<<5)|(c>>(a&15))+(x/7u)+(y%(int)((c&15)+1)) + (a*(__int128)b>>64);}
unsigned long slen(const char*s){ unsigned long n=0; while(s[n]) n++; return n;}
long hello(void){ return slen("hello, world");}
long bits(unsigned long x){ long c=0; while(x){x&=x-1;c++;} return c;}
int isqrt(int n){ int r=0; while((r+1)*(r+1)<=n) r++; return r;}
