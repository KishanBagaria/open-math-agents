#include <algorithm>
#include <array>
#include <chrono>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using U = uint64_t;
using Wide = __uint128_t;
constexpr U base = 10000000000ULL;
constexpr U split = 100000;
struct Value { U hi, lo; };
constexpr Value endpoint{4000200052ULL,9377945765ULL};
constexpr Value boundary{2111111111ULL,1111111111ULL};
constexpr Wide encode(Value v) { return Wide(v.hi)*base+v.lo; }
constexpr Wide B=encode(boundary);
std::array<Wide,21> tens;
std::array<U,21> nines;
std::array<U,split> products;
std::vector<U> offsets;
void enumerate(unsigned places, Wide prefix, U weight) {
    const Wide first=prefix*tens[places];
    if(first>=B || first+tens[places]-1+Wide(weight)*nines[places]<B) return;
    if(places==0) {
        offsets.push_back(U(first+weight-B));
        return;
    }
    for(unsigned digit=0;digit<10;digit++)
        enumerate(places-1,10*prefix+digit,weight*std::max(1u,digit));
}
bool equal(Value a,Value b) {return a.hi==b.hi && a.lo==b.lo;}
bool above(Value a,Value b) {return a.hi>b.hi || (a.hi==b.hi && a.lo>b.lo);}
U mix(U x) {
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
int main(int argc,char** argv) {
    setvbuf(stdout,nullptr,_IOLBF,0);
    tens[0]=nines[0]=1;
    for(size_t i=1;i<tens.size();i++) {tens[i]=10*tens[i-1];nines[i]=9*nines[i-1];}
    products[0]=1;
    for(U i=1;i<split;i++) products[i]=products[i/10]*std::max<U>(1,i%10);
    enumerate(20,0,1);
    auto raw=offsets.size();
    std::sort(offsets.begin(),offsets.end());
    offsets.erase(std::unique(offsets.begin(),offsets.end()),offsets.end());
    std::printf("Enumerated %zu crossing inputs and %zu distinct crossing values.\n",raw,offsets.size());
    if(raw!=7745960 || offsets.size()!=7742602) return 3;
    // Store full exact values. A cache entry is added only after its orbit has succeeded.
    constexpr U count=1ULL<<23;
    std::vector<Value> cache(count,{0,0}), pending;
    U steps=0,seeds=0;
    const unsigned stride=argc==2?std::strtoul(argv[1],nullptr,10):1;
    if(!stride)return 4;
    for(size_t j=offsets.size();j>0;) {
        --j;
        if(j%stride)continue;
        auto z=offsets[j];
        Value v{boundary.hi+(boundary.lo+z)/base,(boundary.lo+z)%base};
        U savedHi=0,highWeight=0;
        pending.clear();
        while(!equal(v,endpoint)) {
            if(above(v,endpoint)){std::printf("FAIL at offset %" PRIu64 "\n",z);return 1;}
            if(((v.lo+53*v.hi) & 63)==17) {
                auto pos=mix(v.lo+170000041ULL*v.hi)&(count-1);
                if(equal(cache[pos],v))break;
                pending.push_back(v);
            }
            if(v.hi!=savedHi) {
                highWeight=products[v.hi/split]*products[v.hi%split];
                savedHi=v.hi;
            }
            const U delta=highWeight*products[v.lo/split]*products[v.lo%split];
            // All visited numbers have leading digit <= 4 and at most 20 digits.
            // Thus delta <= 4*9^19 and the sum below fits uint64_t.
            auto t=v.lo+delta;
            v={v.hi+t/base,t%base};
            ++steps;
        }
        for(Value key:pending)cache[mix(key.lo+170000041ULL*key.hi)&(count-1)]=key;
        if(++seeds%1000000==0)std::printf("Reached endpoint or prior verified path for %" PRIu64 " starts, %" PRIu64 " literal steps.\n",seeds,steps);
    }
    std::printf("PASS: %" PRIu64 " distinct starts, %" PRIu64 " literal steps, endpoint %" PRIu64 "%010" PRIu64 ".\n",seeds,steps,endpoint.hi,endpoint.lo);
}
