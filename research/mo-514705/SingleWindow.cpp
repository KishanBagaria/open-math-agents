// Enumerate intersection-closed families containing the empty set on up to five points.
// Compile with c++ -O2 -std=c++17 SingleWindow.cpp, then run the resulting program.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

struct Search {
    int dimension, limit;
    std::uint64_t families = 0;
    int numerator = 1, denominator = 1;
    std::vector<int> example;

    void inspect(const std::vector<int>& sets) {
        ++families;
        int surplus = 0, deficit = 0;
        for (int i = 0; i < dimension; ++i) {
            int containing = 0;
            for (int s : sets) containing += (s >> i) & 1;
            int balance = int(sets.size()) - 2 * containing;
            surplus += std::max(balance, 0);
            deficit += std::max(-balance, 0);
        }
        if (!surplus && deficit) throw std::runtime_error("No positive weighting exists.");
        if (deficit * denominator > surplus * numerator) {
            int g = std::gcd(deficit, surplus);
            numerator = deficit / g;
            denominator = surplus / g;
            example = sets;
        }
    }

    void visit(int candidate, std::uint32_t mask, std::vector<int>& sets) {
        if (candidate == limit) {
            inspect(sets);
            return;
        }
        visit(candidate + 1, mask, sets);
        for (int s : sets) {
            if (!((mask >> (s & candidate)) & 1u)) return;
        }
        sets.push_back(candidate);
        visit(candidate + 1, mask | (std::uint32_t(1) << candidate), sets);
        sets.pop_back();
    }
};

int main() {
    std::array<int,5> num{1,1,2,3,14}, den{1,1,1,1,3};
    std::array<std::uint64_t,5> counts{2,8,90,4542,2747402};
    for (int d = 1; d <= 5; ++d) {
        Search s{d, 1 << d};
        std::vector<int> sets{0};
        s.visit(1, 1, sets);
        if (s.families != counts[d-1] || s.numerator != num[d-1] || s.denominator != den[d-1])
            throw std::runtime_error("Unexpected enumeration result.");
        std::cout << d << " points: " << s.families << " families, ratio "
                  << s.numerator << '/' << s.denominator << '\n';
    }
}
