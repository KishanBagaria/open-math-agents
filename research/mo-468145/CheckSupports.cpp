// c++ -std=c++17 -O3 -Wall -Wextra -pedantic CheckSupports.cpp -o CheckSupports
// No external dependencies. Every fiber is computed from the three full matrix equations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Byte = unsigned char;
using Matrix = std::array<Byte,16>;
using Histogram = std::map<int,std::uint64_t>;
void require(bool condition) { if(!condition) throw std::runtime_error("verification failed"); }

struct Field {
    int q;
    Byte add[16][16]{},mul[16][16]{},neg[16]{},inv[16]{};
    Field(int size,int binary_modulus=0):q(size) {
        for(int x=0;x<q;++x) for(int y=0;y<q;++y) {
            if(!binary_modulus) {add[x][y]=(x+y)%q; mul[x][y]=(x*y)%q; continue;}
            add[x][y]=x^y;
            int a=x,b=y,r=0;
            while(b) {if(b&1) r^=a; b>>=1; a<<=1; if(a&q) a^=binary_modulus;}
            mul[x][y]=r;
        }
        for(int x=0;x<q;++x) for(int y=0;y<q;++y) {
            if(!add[x][y]) neg[x]=y;
            if(mul[x][y]==1) inv[x]=y;
        }
        for(int x=1;x<q;++x) require(mul[x][inv[x]]==1);
    }
    Byte difference(Byte a,Byte b) const {return add[a][neg[b]];}
};

int dimension(const Field& f,const Matrix& a,const Matrix& b,int n=4) {
    const int num=n*n;
    // The columns for C form ([A,C],0,[B,C]); those for D form (0,[B,D],[A,D]).
    Byte rows[48][32]{};
    for(int i=0;i<n;++i) for(int j=0;j<n;++j) for(int k=0;k<n;++k) {
        int ij=i*n+j, kj=k*n+j, ik=i*n+k;
        auto accumulate=[&](int row,int column,Byte coeff){rows[row][column]=f.add[rows[row][column]][coeff];};
        accumulate(ij,kj,a[ik]); accumulate(ij,ik,f.neg[a[kj]]);
        accumulate(num+ij,num+kj,b[ik]); accumulate(num+ij,num+ik,f.neg[b[kj]]);
        accumulate(2*num+ij,kj,b[ik]); accumulate(2*num+ij,ik,f.neg[b[kj]]);
        accumulate(2*num+ij,num+kj,a[ik]); accumulate(2*num+ij,num+ik,f.neg[a[kj]]);
    }
    int rank=0;
    for(int j=0;j<2*num;++j) {
        int k=rank; while(k<3*num && !rows[k][j]) ++k;
        if(k==3*num) continue;
        if(k!=rank) for(int c=j;c<2*num;++c) std::swap(rows[rank][c],rows[k][c]);
        for(int i=rank+1;i<3*num;++i) if(rows[i][j]) {
            Byte coeff=f.neg[f.mul[rows[i][j]][f.inv[rows[rank][j]]]];
            for(int c=j;c<2*num;++c) rows[i][c]=f.add[rows[i][c]][f.mul[coeff][rows[rank][c]]];
        }
        ++rank;
    }
    return 2*num-rank;
}

long long ipow(int b,int e) {long long r=1;while(e-->0)r*=b;return r;}
void report(const char* test,int q,const Histogram& h) {
    std::cout<<test<<" GF("<<q<<")";
    for(auto [d,num]:h) std::cout<<"  d"<<d<<"="<<num;
    std::cout<<'\n';
}

void chord_test(const Field& f,const std::array<int,4>& eigen,bool full_diagonal) {
    const int q=f.q; Matrix a{};
    for(int i=0;i<4;++i)a[5*i]=eigen[i];
    Histogram histogram;
    int variables=full_diagonal?7:5;
    for(long long mask=0;mask<ipow(q,variables);++mask) {
        long long t=mask; Matrix b{};
        auto next=[&](){int v=t%q;t/=q;return static_cast<Byte>(v);};
        for(int i=(full_diagonal?0:2);i<4;++i)b[5*i]=next();
        b[1]=b[6]=b[11]=1; b[2]=next(); b[7]=next(); b[3]=next();
        ++histogram[dimension(f,a,b)];
    }
    long long per=full_diagonal?q*q:1;
    long long n5=(q-1)*(q-1),n4=(q-1)*(3*q*q-6*q+5);
    require(histogram==Histogram{{3,per*(ipow(q,5)-n4-n5)},{4,per*n4},{5,per*n5}});
    report(full_diagonal?"chords / arbitrary diagonal":"chords / first two diagonal entries zero",q,histogram);
}

struct Union {
    std::array<int,6> p{0,1,2,3,4,5};
    int root(int i){while(p[i]!=i)i=p[i];return i;}
    bool unite(int i,int j){i=root(i);j=root(j);if(i==j)return false;p[i]=j;return true;}
};

// Return -1 for cyclic underlying graphs. Distinct orientations on each edge are explicit.
int forest_dimension(const Matrix& b) {
    int edge[4][4]{},num_edges=0,components=4; Union vertices,slopes;
    for(int i=0;i<4;++i) for(int j=i+1;j<4;++j) if(b[4*i+j]||b[4*j+i]) {
        if(!vertices.unite(i,j)) return -1;
        --components; edge[i][j]=edge[j][i]=num_edges++;
    }
    int groups=num_edges;
    for(int i=0;i<4;++i) for(int j=0;j<4;++j) for(int k=0;k<4;++k)
        if(i!=j && j!=k && i!=k && b[4*i+j] && b[4*j+k] && slopes.unite(edge[i][j],edge[j][k])) --groups;
    return 2*components+groups;
}

void split_forests(const Field& f) {
    Matrix a{}; for(int i=0;i<4;++i)a[5*i]=i;
    Histogram histogram;
    for(int code=0;code<4096;++code) for(int trial=0;trial<3;++trial) {
        Matrix b{}; int bits=code;
        for(int i=0;i<4;++i){b[5*i]=(2*i+trial)%f.q;
            for(int j=i+1;j<4;++j){int tag=bits%4; bits/=4;
                if(tag&1) b[4*i+j]=1+(2*i+j+trial)%(f.q-1);
                if(tag&2) b[4*j+i]=1+(i+2*j+trial)%(f.q-1);
            }
        }
        int expected=forest_dimension(b); if(expected<0)continue;
        require(dimension(f,a,b)==expected); ++histogram[expected];
    }
    report("split forests / three weight choices",f.q,histogram);
}

Matrix product(const Field& f,const Matrix& a,const Matrix& b) {
    Matrix c{};
    for(int i=0;i<4;++i)for(int j=0;j<4;++j)for(int k=0;k<4;++k)
        c[4*i+j]=f.add[c[4*i+j]][f.mul[a[4*i+k]][b[4*k+j]]];
    return c;
}
Matrix inverse_matrix(const Field& f,Matrix a) {
    Matrix inv{};for(int i=0;i<4;++i)inv[5*i]=1;
    for(int j=0;j<4;++j){int k=j;while(k<4&&!a[4*k+j])++k;require(k<4);
        for(int c=0;c<4;++c){std::swap(a[4*j+c],a[4*k+c]);std::swap(inv[4*j+c],inv[4*k+c]);}
        Byte scale=f.inv[a[5*j]];
        for(int c=0;c<4;++c){a[4*j+c]=f.mul[scale][a[4*j+c]];inv[4*j+c]=f.mul[scale][inv[4*j+c]];}
        for(int i=0;i<4;++i)if(i!=j){Byte coeff=f.neg[a[4*i+j]];
            for(int c=0;c<4;++c){a[4*i+c]=f.add[a[4*i+c]][f.mul[coeff][a[4*j+c]]];
                inv[4*i+c]=f.add[inv[4*i+c]][f.mul[coeff][inv[4*j+c]]];}
        }
    }
    return inv;
}
void nonsplit_forests() {
    Field k(2), ext(16,0b10011); // x^4+x+1
    Matrix a{};a[1]=a[6]=a[11]=a[12]=a[13]=1;
    Matrix p{},diagonal{};Byte lambda=2;
    for(int j=0;j<4;++j){Byte power=1;for(int i=0;i<4;++i){p[4*i+j]=power;power=ext.mul[power][lambda];}
        diagonal[5*j]=lambda;lambda=ext.mul[lambda][lambda];}
    require(product(ext,a,p)==product(ext,p,diagonal));
    Matrix inv=inverse_matrix(ext,p); Histogram histogram;
    for(int code=0;code<65536;++code){Matrix b{};for(int j=0;j<16;++j)b[j]=(code>>j)&1;
        int wanted=forest_dimension(product(ext,product(ext,inv,b),p)); if(wanted<0)continue;
        require(dimension(k,a,b)==wanted); ++histogram[wanted];}
    require(histogram==Histogram{{6,240},{8,16}}); report("irreducible quartic / all B",2,histogram);
}

int main() {
    Field f4(4,0b111),f5(5),f7(7);
    chord_test(f4,{0,1,2,3},true);chord_test(f5,{0,1,2,3},true);
    chord_test(f7,{0,1,2,3},false);chord_test(f7,{0,2,6,3},false);
    split_forests(f4);split_forests(f5);split_forests(f7);nonsplit_forests();
}
