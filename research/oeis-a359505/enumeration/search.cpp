#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

// Build a certificate in increasing prime order. Each record is the smallest
// eligible a, unsigned LEB128. Zero records occur exactly for p=2,3,11.
using u32 = std::uint32_t;
using u64 = std::uint64_t;
struct Bits {
    explicit Bits(u32 last) : words((u64(last) + 64) / 64) {}
    bool get(u32 i) const { return (words[i >> 6] >> (i & 63)) & 1; }
    void set(u32 i) { words[i >> 6] |= u64(1) << (i & 63); }
    std::vector<u64> words;
};

static void fail(const char* why) { std::cerr << why << '\n'; std::exit(1); }
static void put_record(std::FILE* f, u32 a) {
    while (a >= 128) { if (std::fputc((a & 127) | 128, f) == EOF) fail("write failed"); a >>= 7; }
    if (std::fputc(a, f) == EOF) fail("write failed");
}

struct Factor {
    u32 a;
    std::vector<u32> t; // each entry solves p*t = -1 mod a, or is zero
};

int main(int argc, char** argv) {
    if (argc != 3) fail("usage: search LIMIT CERTIFICATE");
    u64 requested = std::stoull(argv[1]);
    if (requested < 11 || requested > 2000000000ULL) fail("limit must be in 11..2000000000");
    u32 limit = requested;
    std::FILE* f = std::fopen(argv[2], "wb");
    if (!f) fail("cannot create certificate");
    std::vector<u32> base;
    for (u32 p=2; u64(p)*p<=limit; ++p) {
        bool prime=true;
        for (u32 q : base) {
            if (q*q>p) break;
            if (p%q==0) { prime=false; break; }
        }
        if (prime) base.push_back(p);
    }
    Bits nonsquarefree(limit);
    for (u32 p : base) {
        u64 pp=u64(p)*p;
        for (u64 b=pp; b<=limit; b+=pp) nonsquarefree.set(b);
    }
    std::vector<Factor> factors;
    for (u32 a=2; a<=std::min<u32>(512,limit); ++a) {
        if (nonsquarefree.get(a)) continue;
        Factor factor{a, std::vector<u32>(a)};
        for (u32 r=1; r<a; ++r)
            for (u32 t=1; t<a; ++t)
                if ((r*t+1)%a==0) { factor.t[r]=t; break; }
        factors.push_back(std::move(factor));
    }
    u64 primes=0, solved=0, above=0, previous=0, tail=0, previous_prime=0;
    u32 best_a=0, hardest_p=0, hardest_b=0;
    std::vector<u64> hist(513);
    auto process = [&](u32 p) {
        ++primes;
        previous_prime=p;
        u32 chosen=0, partner=0;
        for (const auto& factor : factors) {
            u32 a=factor.a;
            if (a>=p) break;
            u32 t=factor.t[p%a];
            if (!t) continue;
            u32 b=(u64(t)*p+1)/a;
            if (a>b || std::gcd(a,b)!=1 || nonsquarefree.get(b)) continue;
            if (b>=p || u64(a)*b%p!=1) fail("invalid generator witness");
            chosen=a;
            partner=b;
            break;
        }
        if (!chosen && p!=2 && p!=3 && p!=11) {
            std::cerr << "no witness with a<=512, p=" << p << '\n';
            std::exit(2);
        }
        if (chosen) {
            ++solved; ++hist[chosen];
            if (p>65536) ++above;
            if (p<=100000000) ++previous; else ++tail;
            if (chosen>best_a) {
                best_a=chosen; hardest_p=p; hardest_b=partner;
                std::cout << "new_max p=" << p << " a=" << chosen << " b=" << partner << '\n';
            }
        }
        put_record(f,chosen);
    };
    process(2);
    constexpr u32 span=1u<<20;
    std::vector<unsigned char> composite(span);
    for (u32 lo=3; lo<=limit;) {
        u32 count=std::min(span,(limit-lo)/2+1);
        u64 hi=u64(lo)+2*(count-1);
        std::fill_n(composite.begin(),count,0);
        for (u32 p : base) {
            if (p==2) continue;
            if (u64(p)*p>hi) break;
            u64 first=std::max<u64>(u64(p)*p, ((u64(lo)+p-1)/p)*p);
            if (!(first&1)) first+=p;
            for (u64 i=(first-lo)/2; i<count; i+=p) composite[i]=1;
        }
        for (u32 i=0; i<count; ++i) if (!composite[i]) process(lo+2*i);
        lo+=2*count;
    }
    if (std::fclose(f)!=0) fail("close failed");
    std::cout << "limit=" << limit << " prime_count=" << primes << " last_prime=" << previous_prime
              << " witnesses=" << solved << " p_gt_65536=" << above << " p_le_1e8=" << previous
              << " p_gt_1e8=" << tail << " exceptions=2,3,11\n";
    std::cout << "maximal_min_a=" << best_a << " first_p=" << hardest_p << " b=" << hardest_b << '\n';
    std::cout << "smallest_a_histogram";
    for (u32 a=2;a<hist.size();++a) if (hist[a]) std::cout << " " << a << ":" << hist[a];
    std::cout << '\n';
}
