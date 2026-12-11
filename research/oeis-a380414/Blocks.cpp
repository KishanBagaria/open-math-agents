#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

// Independently verify adjacent overlapping blocks by propagating sets of tails.
int main(int argc,char** argv) {
    if (argc!=3) return 2;
    const unsigned N=std::stoul(argv[1]), first=1110, width=128;
    if(N<first || N>200000) throw std::runtime_error("expected endpoint in 1110..200000");
    const unsigned limit=24'000'000, powerLimit=4'000'000;
    std::vector<unsigned> f(limit+1), primes, q;
    std::vector<bool> pp(powerLimit+1);
    f[1]=1;
    for (unsigned m=2; m<=limit; ++m) {
        if (!f[m]) { f[m]=m-1; primes.push_back(m); if(m<=powerLimit) pp[m]=true; }
        if(m<=powerLimit && pp[m]) q.push_back(m);
        for (unsigned p:primes) {
            if(p>limit/m) break;
            unsigned j=p*m;
            if(m%p==0) {
                f[j]=p*f[m];
                if(j<=powerLimit) pp[j]=pp[m];
                break;
            }
            f[j]=(p-1)*f[m];
        }
    }
    if(q.size()<N) throw std::runtime_error("missing prime powers");
    std::uint64_t evaluations=0;
    auto step=[&](unsigned a, unsigned b) {
        ++evaluations;
        std::uint64_t m=std::uint64_t(a)+b;
        if(m<=limit) return f[m];
        if(m>UINT32_MAX) throw std::overflow_error("input overflow");
        unsigned y=unsigned(m),v=y;
        for(unsigned p:primes) {
            if(std::uint64_t(p)*p>y) break;
            if(y%p==0) {v-=v/p; do{y/=p;}while(y%p==0);}
        }
        if(y>1) v-=v/y;
        return v;
    };
    unsigned seed=0;
    for(unsigned j=first;j;--j) seed=step(q[j-1],seed);
    if(seed!=4) throw std::runtime_error("anchor differs from four");
    std::ofstream out(argv[2]);out.exceptions(std::ios::badbit|std::ios::failbit);
    out<<"first,last,common_depth,common_tail\n";
    unsigned blocks=0, earliest=N, longest=0;
    for(unsigned left=first;left<N;left+=width) {
        unsigned right=std::min(N,left+width), j=right;
        std::vector<unsigned> s{0};
        while(j>left || s.size()!=1) {
            if(j==0) throw std::runtime_error("different outputs in block starting "+std::to_string(left));
            --j;
            for(auto& x:s) x=step(q[j],x);
            if(j>=left) s.push_back(0);
            std::sort(s.begin(),s.end());
            s.erase(std::unique(s.begin(),s.end()),s.end());
        }
        out<<left<<','<<right<<','<<j<<','<<s[0]<<'\n';
        earliest=std::min(j,earliest);longest=std::max(right-j,longest);++blocks;
    }
    std::cout<<"anchor "<<first<<" value "<<seed<<" last "<<N<<" blocks "<<blocks
             <<" minimum_common_depth "<<earliest<<" longest_sweep "<<longest
             <<" evaluations "<<evaluations<<'\n';
}
