// Exhaustive GF(4) validation of the commuting 3-by-3 Manin fiber distribution.
// Elements 0,1,a,a+1 have encodings 0,1,2,3 and a*a=a+1.
// Build with c++ -std=c++17 -O3 verify_gf4.cpp -o verify_gf4.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Matrix = std::array<unsigned char,9>;
using Basis = std::vector<Matrix>;
constexpr unsigned char product[4][4] = {{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
constexpr unsigned char inverse[4] = {0,1,3,2};
constexpr int matrix_count = 1<<18;

int encode(const Matrix& a) {
    int index = 0;
    for (int i=8; i>=0; --i) index=4*index+a[i];
    return index;
}

Matrix bracket(const Matrix& a, const Matrix& b) {
    Matrix out{};
    for(int i=0; i<3; ++i) for(int j=0; j<3; ++j) for(int k=0; k<3; ++k)
        out[3*i+j] ^= product[a[3*i+k]][b[3*k+j]] ^ product[b[3*i+k]][a[3*k+j]];
    return out;
}

// Reduce an array of vectors in GF(4)^9, retaining all pivot columns when needed.
int eliminate(Matrix* rows, int num_rows, int* pivots=nullptr) {
    int rank=0;
    for(int j=0; j<9; ++j) {
        int k=rank;
        while(k<num_rows && !rows[k][j]) ++k;
        if(k==num_rows) continue;
        std::swap(rows[rank],rows[k]);
        auto inv=inverse[rows[rank][j]];
        for(int c=j; c<9; ++c) rows[rank][c]=product[inv][rows[rank][c]];
        for(int r=0; r<num_rows; ++r) {
            if(r==rank || !rows[r][j]) continue;
            auto coeff=rows[r][j];
            for(int c=j; c<9; ++c) rows[r][c]^=product[coeff][rows[rank][c]];
        }
        if(pivots) pivots[rank]=j;
        ++rank;
    }
    return rank;
}

Basis centralizer(const Matrix& a) {
    std::array<Matrix,9> rows{};
    for(int j=0; j<9; ++j) {
        Matrix unit{}; unit[j]=1; Matrix image=bracket(a,unit);
        for(int r=0; r<9; ++r) rows[r][j]=image[r];
    }
    int pivots[9]{};
    int rank=eliminate(rows.data(),9,pivots);
    std::array<bool,9> used{};
    for(int i=0;i<rank;++i) used[pivots[i]]=true;
    Basis result;
    for(int c=0;c<9;++c) if(!used[c]) {
        Matrix v{}; v[c]=1;
        for(int i=0;i<rank;++i) v[pivots[i]]=rows[i][c];
        result.push_back(v);
    }
    return result;
}

#ifndef GF4_LIBRARY_ONLY
int main() {
    std::vector<Matrix> matrices(matrix_count);
    std::vector<Basis> bases(matrix_count);
    for(int i=0; i<matrix_count; ++i) {
        int v=i;
        for(auto& coordinate:matrices[i]) {coordinate=v%4; v/=4;}
        bases[i]=centralizer(matrices[i]);
    }
    std::array<std::uint64_t,19> histogram{};
    for(int a=0; a<matrix_count; ++a) {
        const auto& za=bases[a];
        std::vector<Matrix> commuting(1);
        commuting.reserve(1u<<(2*za.size()));
        for(const auto& basis:za) {
            auto size=commuting.size();
            for(int scalar=1; scalar<=3; ++scalar) for(std::size_t j=0;j<size;++j) {
                Matrix v=commuting[j];
                for(int k=0; k<9; ++k) v[k]^=product[scalar][basis[k]];
                commuting.push_back(v);
            }
        }
        for(const auto& b:commuting) {
            const auto& zb=bases[encode(b)];
            std::array<Matrix,18> image;
            int dimension=0;
            for(const auto& c:za) image[dimension++]=bracket(b,c);
            for(const auto& d:zb) image[dimension++]=bracket(matrices[a],d);
            int nullity=dimension-eliminate(image.data(),dimension);
            ++histogram[nullity];
        }
    }
    std::uint64_t pairs=0,quadruples=0;
    for(int d=0;d<=18;++d) if(histogram[d]) {
        std::cout<<"dimension "<<d<<" pairs "<<histogram[d]<<'\n';
        pairs+=histogram[d]; quadruples+=histogram[d]*(std::uint64_t(1)<<(2*d));
    }
    std::cout<<"pairs "<<pairs<<" quadruples "<<quadruples<<'\n';
    assert(histogram[6]==22679040 && histogram[8]==120960 && histogram[10]==105840 && histogram[18]==16);
    assert(pairs==22905856 && quadruples==1311313494016ULL);
}
#endif
