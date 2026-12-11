#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

// Each column of last stores the previous endpoint's tail at that depth.
int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const unsigned count = std::stoul(argv[1]);
    if (count < 1 || count > 200000) throw std::runtime_error("supported term count is 1..200000");
    constexpr unsigned limit = 16'000'000;
    std::vector<unsigned> totient(limit + 1);
    std::iota(totient.begin(), totient.end(), 0u);
    std::vector<unsigned> primes, powers;
    for (unsigned p = 2; p <= limit; ++p) {
        if (totient[p] != p) continue;
        if (p <= 100000) primes.push_back(p);
        for (unsigned j = p; j <= limit; j += p) totient[j] -= totient[j] / p;
        for (std::uint64_t m = p; m <= 4'000'000; m *= p) powers.push_back(m);
    }
    std::sort(powers.begin(), powers.end());
    if (powers.size() < count) throw std::runtime_error("prime-power table too short");
    std::uint64_t evaluations=0, slow=0;
    unsigned peak=0;
    auto phi = [&](unsigned x) {
        ++evaluations;
        peak=std::max(peak,x);
        if (x <= limit) return totient[x];
        ++slow;
        unsigned y=x, value=x;
        for (unsigned p : primes) {
            if (std::uint64_t(p)*p>y) break;
            if (y%p != 0) continue;
            value-=value/p;
            do {y/=p;} while (y%p==0);
        }
        if (y>1) value-=value/y;
        return value;
    };
    std::vector<unsigned> last(count+1,0);
    std::ofstream out(argv[2]); out.exceptions(std::ios::badbit | std::ios::failbit);
    for (unsigned n=1;n<=count;++n) {
        unsigned tail=0;
        for (unsigned j=n;j>0;--j) {
            std::uint64_t argument=std::uint64_t(powers[j-1])+tail;
            if (argument>UINT32_MAX) throw std::overflow_error("totient input overflow");
            tail=phi(unsigned(argument));
            if (tail==last[j-1]) break;
            last[j-1]=tail;
        }
        out<<last[0]<<'\n';
    }
    std::cout<<"terms "<<count<<" last_prime_power "<<powers[count-1]<<" evaluations "<<evaluations
             <<" large_inputs "<<slow<<" peak_input "<<peak<<'\n';
}
