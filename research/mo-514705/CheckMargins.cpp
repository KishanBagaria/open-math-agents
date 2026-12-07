// Exhaustively check the local balances used in the 31-point product-weight argument.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>

int main() {
    using Mask = std::uint32_t;
    constexpr std::array<int,6> base{0,1,3,8,12,18};
    std::set<Mask> windows, members{0};
    for (int j = 0; j < 31; ++j) {
        Mask block = 0;
        for (int i : base) block |= Mask(1) << ((i + j) % 31);
        windows.insert(block);
        Mask pair = (Mask(1) << j) | (Mask(1) << ((j+1)%31));
        for (Mask s=block; s; s=(s-1)&block) {
            if (std::popcount(s)==1 || (s&pair)==pair) members.insert(s);
        }
    }
    int good=0, selected=0, low=31, lowestScore=1000;
    std::array<int,6> indices{0,1,2,3,4,5};
    for (;;) {
        Mask c=0;
        for (int i:indices) c|=Mask(1)<<i;
        std::array<int,6> b{};
        for (Mask s:members) {
            if ((s&c)!=s) continue;
            for (int i=0; i<6; ++i) b[i]+=((s>>indices[i])&1) ? -1 : 1;
        }
        int total=0;
        for (int v:b) { total+=v; low=std::min(low,v); }
        if (windows.count(c)) {
            ++selected;
            if(total != -2 || *std::max_element(b.begin(),b.end()) != 5)
                throw std::runtime_error("Unexpected selected-window score");
        } else {
            ++good;
            lowestScore=std::min(lowestScore,total);
            if (total < 22) throw std::runtime_error("Unselected window below 22");
        }
        int j=5;
        while (j>=0 && indices[j]==25+j) --j;
        if (j<0) break;
        ++indices[j];
        for (int k=j+1;k<6;++k) indices[k]=indices[k-1]+1;
    }
    std::cout << selected << " selected, " << good << " unselected; least unselected sum "
              << lowestScore << ", least coordinate balance " << low << '\n';
    if (selected!=31 || good!=736250 || low < -26) throw std::runtime_error("Coverage failed");
}
