// Exact modular orbit and rotation types for Frobenius acting on the 40 three-cycles.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>

using Poly = std::vector<int>;
using Counts = std::array<int,3>;
struct Field {
    int p;
    int mod(long long v) const { v %= p; return int(v<0 ? v+p : v); }
    void trim(Poly& a) const { while (!a.empty() && a.back()==0) a.pop_back(); }
    int inverse(int a) const {
        assert(a); int u=1, n=p-2;
        while(n) { if(n%2) u=mod(1LL*u*a); a=mod(1LL*a*a); n/=2; }
        return u;
    }
    Poly subtract(Poly a,const Poly& b) const {
        a.resize(std::max(a.size(),b.size()));
        for(size_t i=0;i<b.size();i++) a[i]=mod(a[i]-b[i]);
        trim(a); return a;
    }
    Poly divmod(Poly a,const Poly& b, Poly* quot=nullptr) const {
        assert(!b.empty()); int inv=inverse(b.back());
        if(quot) quot->assign(std::max(0,int(a.size())-int(b.size())+1),0);
        while(a.size()>=b.size()) {
            int offset=int(a.size()-b.size()), t=mod(1LL*inv*a.back());
            if(quot) (*quot)[offset]=t;
            for(size_t i=0;i<b.size();i++) a[i+offset]=mod(a[i+offset]-1LL*t*b[i]);
            trim(a);
        }
        return a;
    }
    Poly multiply(const Poly& a,const Poly& b,const Poly& modulus={}) const {
        if(a.empty() || b.empty()) return {};
        std::vector<long long> tmp(a.size()+b.size()-1);
        for(size_t i=0;i<a.size();i++) for(size_t j=0;j<b.size();j++) tmp[i+j]+=1LL*a[i]*b[j];
        if(!modulus.empty()) {
            assert(modulus.back()==1);
            int d=int(modulus.size())-1;
            for(int i=int(tmp.size())-1;i>=d;i--) {
                int t=mod(tmp[i]);
                for(int j=0;j<d;j++) tmp[i-d+j]-=1LL*t*modulus[j];
            }
            if(int(tmp.size())>d) tmp.resize(d);
        }
        Poly c; for(auto x:tmp) c.push_back(mod(x)); trim(c); return c;
    }
    Poly power(Poly a,int n,const Poly& modulus={}) const {
        Poly r={1};
        while(n) {
            if(n%2) r=multiply(r,a,modulus);
            n/=2; if(n) a=multiply(a,a,modulus);
        }
        return r;
    }
    int gcd_degree(Poly a, Poly b) const {
        while(!b.empty()) { auto c=divmod(a,b); a=b; b=c; }
        return int(a.size())-1;
    }
    bool profile() const {
        const Poly x={0,1}; std::array<Poly,4> f; f[0]=x;
        for(int j=1;j<=3;j++) { f[j]=power(f[j-1],5); f[j][0]=mod(f[j][0]+3); }
        Poly q; auto rem=divmod(subtract(f[3],x),subtract(f[1],x),&q);
        assert(rem.empty() && q.size()==121);
        Poly derivative(120); for(int i=1;i<=120;i++) derivative[i-1]=mod(1LL*i*q[i]);
        trim(derivative);
        if(gcd_degree(q,derivative) || gcd_degree(q,subtract(f[1],x))) return false;
        Poly frob=x; std::array<Counts,41> cycles{}; int total=0;
        for(int k=1;k<=40 && total<40;k++) {
            frob=power(frob,p,q); Counts points;
            for(int j=0;j<3;j++) points[j]=gcd_degree(q,subtract(frob,f[j]));
            for(int l=1;l<k;l++) if(k%l==0)
                for(int t=0;t<3;t++) points[(k/l*t)%3]-=3*l*cycles[l][t];
            for(int t=0;t<3;t++) {
                assert(points[t]>=0 && points[t]%(3*k)==0);
                cycles[k][t]=points[t]/(3*k); total+=k*cycles[k][t];
            }
        }
        assert(total==40); std::cout<<p;
        for(int k=1;k<=40;k++) for(int t=0;t<3;t++)
            if(cycles[k][t]) std::cout<<" "<<k<<","<<t<<","<<cycles[k][t];
        std::cout<<std::endl; return true;
    }
};
int main(int argc,char**argv) {
    int limit=argc>1?std::stoi(argv[1]):750;
    for(int p=7;p<=limit;p++) {
        bool prime=true; for(int j=2;j*j<=p;j++) if(p%j==0) prime=false;
        if(prime) Field{p}.profile();
    }
}
