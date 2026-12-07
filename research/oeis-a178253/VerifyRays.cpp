#include <gmpxx.h>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <numeric>
using Z=mpz_class;
static int bitlen(const Z& x){return mpz_sizeinbase(x.get_mpz_t(),2);}
static bool odd(const Z& x){return mpz_popcount(x.get_mpz_t())%2==1;}
struct Acc {
 Z v,t,h;
 void step(int a,int b,int c){
  mpz_mul_2exp(t.get_mpz_t(),v.get_mpz_t(),a);
  mpz_mul_2exp(h.get_mpz_t(),v.get_mpz_t(),b);
  mpz_add(t.get_mpz_t(),t.get_mpz_t(),h.get_mpz_t());
  mpz_mul_2exp(h.get_mpz_t(),v.get_mpz_t(),c);
  mpz_add(v.get_mpz_t(),v.get_mpz_t(),h.get_mpz_t());
  mpz_add(v.get_mpz_t(),v.get_mpz_t(),t.get_mpz_t());
 }
 int witness(int a,int b,int s,int limit){
    v=1;
    for(int m=1;m<=limit;m++){step(a,b,a+b+s);if(odd(v))return m;}
    return 0;
 }
};
constexpr int maxm=64;
int main(int argc,char**argv){
 int first=argc>1?atoi(argv[1]):1,last=argc>2?atoi(argv[2]):22;
 Acc acc;
 if(first==1){
  int largest=0, cases=0;
  for(int b=1;b<=97;b++)for(int a=1;a<b;a++)for(int s:{-3,3}){
   if(b>=a+b+s)continue;
   int m=acc.witness(a,b,s,maxm);if(!m)return 3;
   largest=std::max(m,largest);cases++;
  }
  fprintf(stderr,"small box %d %d\n",cases,largest);
 }
 for(int i=first;i<=last;i++) for(int j=0;j<=i;j++){
  if(std::gcd(i,j)!=1)continue;
  for(int d=-97;d<=97;d++){
   if((!j && d<=0) || (i==j && d>=0))continue;
   int a0,b0;
   if(!j){a0=d;b0=0;}
   else{
     a0=0;while((i*a0-d)%j || i*a0<d)++a0;
     b0=(i*a0-d)/j;
   }
   for(int s:{-3,3}){
    if(!j && a0+s<=0)continue;
    Z sum=(Z(1)<<3)+(Z(1)<<(3+a0))+(Z(1)<<(3+b0))+(Z(1)<<(3+a0+b0+s));
    int L=bitlen(sum), n=maxm*L;
    int m=acc.witness(a0+j*n,b0+i*n,s,maxm);
    if(!m){fprintf(stderr,"no stable witness %d %d %d %d\n",i,j,d,s);return 2;}
    int count=0, largest=0, bad=0;
    for(n=0;n<m*L;n++){
     int a=a0+j*n,b=b0+i*n;
     if(!(0<a && a<b && b<a+b+s))continue;
     ++count; int e=acc.witness(a,b,s,maxm);
     if(!e){fprintf(stderr,"failed at %d %d %d\n",a,b,s);bad++;}
     largest=std::max(largest,e);
    }
    printf("%d %d %d %d %d %d %d %d %d %d %d\n",i,j,d,s,a0,b0,L,m,count,largest,bad);
   }
  }
  fflush(stdout);
 }
}
