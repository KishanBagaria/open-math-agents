// Exhaustive GF(4) validation with arbitrary first coefficients. The only orbit
// reduction is ordinary conjugacy of the first matrix A. Every B is visited.
// c++ -std=c++17 -O3 verify_all_gf4.cpp -o verify_all_gf4
#define GF4_LIBRARY_ONLY
#include "verify_gf4.cpp"
#include <utility>

// Conjugate by I+s E_ij. This elementary operation is its own inverse in GF(4).
Matrix transvection(Matrix a, int i, int j, int s) {
    for(int c=0;c<3;++c) a[3*i+c]^=product[s][a[3*j+c]];
    for(int r=0;r<3;++r) a[3*r+j]^=product[s][a[3*r+i]];
    return a;
}

// Conjugate by diag(a,1,1), where a is a generator of GF(4)^*.
Matrix scaling(Matrix m) {
    for(int c=1;c<3;++c) m[c]=product[2][m[c]];
    for(int r=1;r<3;++r) m[3*r]=product[3][m[3*r]];
    return m;
}

int main() {
    std::vector<Matrix> matrices(matrix_count);
    std::vector<Basis> bases(matrix_count);
    for(int i=0; i<matrix_count; ++i) {
        int v=i;
        for(auto& coordinate:matrices[i]) {coordinate=v%4; v/=4;}
        bases[i]=centralizer(matrices[i]);
    }
    // The elementary matrices with s in the GF(2)-basis {1,a}, together with
    // the diagonal scaling, generate GL(3,4) by Gaussian elimination.
    std::vector<bool> visited(matrix_count);
    std::vector<std::pair<int,std::uint64_t>> representatives;
    for(int a=0;a<matrix_count;++a) if(!visited[a]) {
        std::vector<int> orbit{a}; visited[a]=true;
        auto insert=[&](const Matrix& x) {
            int b=encode(x);
            if(!visited[b]) {visited[b]=true; orbit.push_back(b);}
        };
        for(std::size_t k=0;k<orbit.size();++k) {
            const auto& m=matrices[orbit[k]];
            insert(scaling(m));
            for(int i=0;i<3;++i) for(int j=0;j<3;++j) if(i!=j)
                for(int s=1;s<=2;++s) insert(transvection(m,i,j,s));
        }
        representatives.emplace_back(a,orbit.size());
    }
    std::array<std::uint64_t,19> histogram{};
    for(const auto& [a,orbit_size]:representatives) {
        for(int b=0;b<matrix_count;++b) {
            std::array<Matrix,18> image;
            int dimension=0;
            for(const auto& c:bases[a]) image[dimension++]=bracket(matrices[b],c);
            for(const auto& d:bases[b]) image[dimension++]=bracket(matrices[a],d);
            int nullity=dimension-eliminate(image.data(),dimension);
            histogram[nullity]+=orbit_size;
        }
    }
    std::uint64_t pairs=0,quadruples=0;
    std::cout<<"orbits of first matrix "<<representatives.size()<<'\n';
    for(int d=0;d<=18;++d) if(histogram[d]) {
        std::cout<<"dimension "<<d<<" pairs "<<histogram[d]<<'\n';
        pairs+=histogram[d]; quadruples+=histogram[d]*(std::uint64_t(1)<<(2*d));
    }
    std::cout<<"pairs "<<pairs<<" quadruples "<<quadruples<<'\n';
    assert(pairs==std::uint64_t(matrix_count)*matrix_count);
}
