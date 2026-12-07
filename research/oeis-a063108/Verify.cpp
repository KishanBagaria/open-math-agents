#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>

// Each orbit state uses an eight-digit high part and twelve-digit low part.
// The 128-bit type is used in the one-time enumeration of 20-digit integers.
using Word = std::uint64_t;
using Wide = __uint128_t;
constexpr Word split = 1'000'000'000'000ULL;
constexpr Wide barrier = Wide(21'111'111) * split + 111'111'111'111ULL;
constexpr Word tableSize = 1ULL << 23;

struct Point {
    Word high, low;
    bool operator==(Point b) const { return high == b.high && low == b.low; }
    bool operator<(Point b) const { return high < b.high || (high == b.high && low < b.low); }
};

constexpr Point goal{40'002'000, 529'377'945'765ULL};
std::array<Wide, 21> ten;
std::array<Word, 21> nine;
std::array<unsigned, 10000> digits;
std::vector<Word> offsets;

void crossingOffsets(unsigned h, Word prefixProduct, Wide first) {
    // The all-nine suffix simultaneously maximizes the integer and digit product.
    Wide top = first + ten[h] - 1;
    if (first >= barrier || top + Wide(prefixProduct) * nine[h] < barrier) return;
    if (h == 0) {
        offsets.push_back(Word(first + prefixProduct - barrier));
        return;
    }
    for (unsigned d = 0; d < 10; ++d)
        crossingOffsets(h-1, prefixProduct * std::max(d, 1u), first + d*ten[h-1]);
}

Word hashWord(Word x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    return x ^ (x >> 33);
}

int main() {
    ten[0] = nine[0] = 1;
    for (unsigned h = 1; h <= 20; ++h) {
        ten[h] = 10*ten[h-1];
        nine[h] = 9*nine[h-1];
    }
    for (unsigned i = 0; i < digits.size(); ++i) {
        unsigned p = 1;
        for (unsigned t = i; t; t /= 10) p *= std::max(t%10, 1u);
        digits[i] = p;
    }
    crossingOffsets(20, 1, 0);
    const std::size_t predecessorCount = offsets.size();
    std::sort(offsets.begin(), offsets.end());
    offsets.erase(std::unique(offsets.begin(), offsets.end()), offsets.end());
    std::printf("%zu predecessors, %zu distinct images\n", predecessorCount, offsets.size());
    if (predecessorCount != 7745960 || offsets.size() != 7742602) return 2;
    std::vector<Point> table(tableSize, Point{0,0});
    std::uint64_t steps = 0;
    std::size_t count = 0;
    for (Word offset : offsets) {
        const Wide start = barrier + offset;
        Point x{Word(start/split), Word(start%split)};
        Word cachedHigh = ~Word(0), highProduct = 0;
        while (!(goal < x)) {
            if (x == goal) break;
            const Word lo = x.low, hi = x.high;
            // Thinning and replacement affect runtime only. State equality
            // compares both full parts. A strictly increasing path cannot
            // revisit any key inserted earlier on the current path.
            Word selector = lo ^ (lo >> 11) ^ (lo >> 23) ^ (hi * 0x433ULL);
            if ((selector & 31) == 0) {
                auto &cell = table[hashWord(lo + 0x9e3779b97f4a7c15ULL*hi) & (tableSize-1)];
                if (cell == x) break;
                cell = x;
            }
            if (hi != cachedHigh) {
                cachedHigh = hi;
                highProduct = Word(digits[hi/10000])*digits[hi%10000];
            }
            // The unsigned sum is bounded by 10^12 + 9^20 < 2^64.
            const Word sum = lo + highProduct * digits[lo/100000000]
                * digits[(lo/10000)%10000] * digits[lo%10000];
            x = {hi + sum/split, sum%split};
            ++steps;
        }
        if (goal < x) {
            std::printf("Missed target from offset %llu\n", (unsigned long long) offset);
            return 1;
        }
        if (++count % 1000000 == 0) {
            std::printf("Passed %zu images\n",count);
            std::fflush(stdout);
        }
    }
    std::printf("PASS: %zu images, %llu recurrence steps\n",count,(unsigned long long)steps);
    return 0;
}
