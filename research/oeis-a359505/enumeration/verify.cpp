#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
using i64 = std::int64_t;

class Marks {
public:
    explicit Marks(u32 maximum) : bytes(u64(maximum)/8+1) {}
    bool at(u32 i) const { return bytes[i/8] & (1u << (i%8)); }
    void add(u32 i) { bytes[i/8] |= 1u << (i%8); }
    void drop(u32 i) { bytes[i/8] &= ~(1u << (i%8)); }
    bool empty() const { return std::all_of(bytes.begin(),bytes.end(),[](auto x){return x==0;}); }
private:
    std::vector<unsigned char> bytes;
};

static void require(bool yes, const char* msg) {
    if (!yes) { std::cerr << "verification failed: " << msg << '\n'; std::exit(1); }
}
static u32 read_record(std::FILE* f) {
    u32 value=0;
    for (int shift=0; shift<28; shift+=7) {
        int c=std::fgetc(f);
        require(c!=EOF, "certificate ended early");
        value |= u32(c & 127) << shift;
        if (!(c&128)) return value;
    }
    require(false,"invalid certificate record");
    return 0;
}
static bool squarefree_small(u32 n) {
    for (u32 t=2; u64(t)*t<=n; ++t) if (n%(t*t)==0) return false;
    return n!=0;
}
static u32 inverse(u32 a,u32 p) {
    // Compute the coefficient of a in Bezout's identity using Euclidean division.
    i64 r=p,s=a,u=0,v=1;
    while (s) {
        i64 q=r/s, nr=r-q*s, nu=u-q*v;
        r=s; s=nr; u=v; v=nu;
    }
    require(r==1,"candidate has no modular inverse");
    return u<0 ? u+p : u;
}
int main(int argc,char** argv) {
    require(argc==3,"usage: verify LIMIT CERTIFICATE");
    u64 requested=std::stoull(argv[1]);
    require(requested>=11 && requested<=2000000000ULL,"unsupported limit");
    u32 limit=requested;
    std::FILE* f=std::fopen(argv[2],"rb");
    require(f,"cannot read certificate");
    // A single unsegmented sieve of odd numbers, independent of the segmented generator.
    Marks composite(limit/2);
    for (u32 d=3; u64(d)*d<=limit; d+=2)
        if (!composite.at(d/2))
            for (u64 x=u64(d)*d; x<=limit; x+=2*d) composite.add(x/2);
    Marks must_be_squarefree(limit), must_have_square_factor(limit);
    u64 primecount=0, witnessed=0, newrange=0, distinct_lower_tests=0;
    u32 largest=0, hardest=0, first_b=0, largest_ties=0, lastprime=0;
    std::vector<u32> maximal_primes;
    std::vector<std::pair<u32,u32>> checkpoints={
        {10,4}, {100,25}, {1000,168}, {10000,1229}, {65536,6542},
        {100000,9592}, {1000000,78498}, {10000000,664579},
        {100000000,5761455}, {1000000000,50847534}, {2000000000,98222287}};
    std::size_t next_check=0;
    auto check_before=[&](u64 next) {
        while (next_check<checkpoints.size() && checkpoints[next_check].first<next) {
            require(primecount==checkpoints[next_check].second,"prime counting checkpoint mismatch");
            ++next_check;
        }
    };
    for (u32 p=2; p<=limit; p+=(p==2?1:2)) {
        if (p!=2 && composite.at(p/2)) continue;
        check_before(p);
        ++primecount;
        lastprime=p;
        u32 a=read_record(f);
        if (!a) {
            require(p==2 || p==3 || p==11,"unexpected exceptional prime");
            for (u32 x=2;x<p;++x) for (u32 y=x;y<p;++y)
                require(!(squarefree_small(x) && squarefree_small(y) &&
                    std::gcd(x,y)==1 && x*y%p==1),"falsely recorded exceptional prime");
            continue;
        }
        require(a>=2 && a<p && squarefree_small(a),"invalid smaller factor");
        u32 b=inverse(a,p);
        require(a<=b && b<p && std::gcd(a,b)==1 && u64(a)*b%p==1,"invalid inverse pair");
        must_be_squarefree.add(b);
        for (u32 x=2;x<a;++x) {
            if (!squarefree_small(x)) continue;
            u32 y=inverse(x,p);
            if (x<=y && std::gcd(x,y)==1) {
                must_have_square_factor.add(y);
                ++distinct_lower_tests;
            }
        }
        ++witnessed;
        if (p>100000000) ++newrange;
        if (a>largest) {
            largest=a;hardest=p;first_b=b;largest_ties=0;
            maximal_primes.clear();
        }
        if (a==largest) { ++largest_ties; maximal_primes.push_back(p); }
    }
    check_before(u64(limit)+1);
    require(std::fgetc(f)==EOF && !std::ferror(f),"trailing certificate records or read error");
    std::fclose(f);
    // Use all integer squares, without trusting the generator's prime table. Check
    // selected inverses have no square divisor, and each smaller viable inverse has one.
    for (u32 d=2;u64(d)*d<=limit;++d) {
        u64 square=u64(d)*d;
        for (u64 y=square; y<=limit; y+=square) {
            require(!must_be_squarefree.at(y),"selected partner has a square divisor");
            must_have_square_factor.drop(y);
        }
    }
    require(must_have_square_factor.empty(),"a smaller eligible factor was skipped");
    std::cout<<"verified limit="<<limit<<" prime_count="<<primecount<<" last_prime="<<lastprime
             <<" witnesses="<<witnessed<<" new_range_witnesses="<<newrange
             <<" blocked_smaller_pairs="<<distinct_lower_tests<<" exceptions=2,3,11\n";
    std::cout<<"maximal_min_a="<<largest<<" occurrences="<<largest_ties
             <<" first_p="<<hardest<<" first_b="<<first_b<<" all_maximizers=";
    for (auto p:maximal_primes) std::cout<<p<<" ";
    std::cout<<'\n';
}
