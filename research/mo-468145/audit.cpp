// Exhaustively audit the commuting contribution of three-dimensional Manin matrices.
// Build: c++ -std=c++17 -O2 audit.cpp -o audit && ./audit
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using Mat = std::array<int,9>;
using Histogram = std::map<int,std::int64_t>;
using Integer = std::int64_t;

int reduce(int a, int p) { return (a%p+p)%p; }
int encode(const Mat& m, int p) {
  int n=0;
  for (int i=8;i>=0;--i) n=n*p+m[i];
  return n;
}
int power(int p,int e) {
  int n=1; while(e-->0) n*=p; return n;
}
std::vector<Mat> matrices(int p) {
  std::vector<Mat> result(power(p,9));
  for(std::size_t i=0;i<result.size();++i) {
    int u=static_cast<int>(i);
    for(auto& x:result[i]) { x=u%p; u/=p; }
  }
  return result;
}
Mat bracket(const Mat& a,const Mat& b,int p) {
  Mat c{};
  for(int i=0;i<3;++i) for(int j=0;j<3;++j) {
    int sum=0;
    for(int k=0;k<3;++k) sum+=a[3*i+k]*b[3*k+j]-b[3*i+k]*a[3*k+j];
    c[3*i+j]=reduce(sum,p);
  }
  return c;
}
Integer weight(const Histogram& h,int p) {
  Integer sum=0;
  for(auto [dimension,count]:h) sum+=count*power(p,dimension);
  return sum;
}
void print(const char* name,const Histogram& hist,int p) {
  Integer pairs=0;
  std::cout<<name;
  for(auto [dim,n]:hist) { std::cout<<" dim"<<dim<<"="<<n; pairs+=n; }
  std::cout<<" pairs="<<pairs<<" weighted="<<weight(hist,p)<<"\n";
}
// No rank computation or conjugacy assumptions. Examine every ordered A,B,C,D
// satisfying [A,C]=[B,D]=0, and directly test [A,D]=[C,B]. Work in F2.
Histogram literal_binary(Histogram& all) {
  const auto ms=matrices(2);
  constexpr int size=512;
  std::vector<std::array<int,size>> products(size);
  std::vector<std::vector<int>> centralizers(size);
  for(int a=0;a<size;++a) for(int b=0;b<size;++b) {
    products[a][b]=encode(bracket(ms[a],ms[b],2),2);
    if(products[a][b]==0) centralizers[a].push_back(b);
  }
  Integer full=0;
  Histogram hist;
  for(int a=0;a<size;++a) for(int b=0;b<size;++b) {
    int count=0;
    for(int c:centralizers[a]) for(int d:centralizers[b])
      count+=products[a][d]==products[c][b];
    full+=count;
    int dim=0;
    while(power(2,dim)<count) ++dim;
    if(power(2,dim)!=count) throw std::runtime_error("nonlinear binary fiber");
    ++all[dim];
    if(products[a][b]==0) ++hist[dim];
  }
  std::cout<<"F2 all A,B (including noncommuting), literal quadruples="<<full<<"\n";
  print("F2 literal commuting",hist,2);
  print("F2 literal all",all,2);
  return hist;
}
// Conjugate by I+E_ij. Group orbits give a partition with equivalent fibers;
// completeness only needs a permutation group, not a conjugacy classification.
Mat conjugate(Mat m,int i,int j,int p) {
  for(int k=0;k<3;++k) m[3*i+k]=reduce(m[3*i+k]+m[3*j+k],p);
  for(int k=0;k<3;++k) m[3*k+j]=reduce(m[3*k+j]-m[3*k+i],p);
  return m;
}
using Columns = std::array<Mat,9>;
Columns operator_columns(const Mat& a,int p) {
  Columns cols{};
  for(int k=0;k<9;++k) { Mat e{}; e[k]=1; cols[k]=bracket(a,e,p); }
  return cols;
}
// Column rank of the 27-by-18 linear matrix for (C,D) -> ([A,C],[B,D],[B,C]+[A,D]).
int dimension(const Columns& a,const Columns& b,int p) {
  using Column=std::array<int,27>;
  std::array<Column,27> basis{};
  int rank=0;
  for(int k=0;k<18;++k) {
    Column c{};
    for(int j=0;j<9;++j) {
      if(k<9) { c[j]=a[k][j]; c[18+j]=b[k][j]; }
      else { c[9+j]=b[k-9][j]; c[18+j]=a[k-9][j]; }
    }
    for(int i=0;i<27;++i) {
      if(c[i]==0) continue;
      if(basis[i][i]!=0) {
        const int lead=c[i];
        for(int j=i;j<27;++j) c[j]=reduce(c[j]-lead*basis[i][j],p);
      } else {
        // Every nonzero element in F2 or F3 is its own inverse.
        const int inverse=c[i];
        for(int j=i;j<27;++j) basis[i][j]=reduce(inverse*c[j],p);
        ++rank; break;
      }
    }
  }
  return 18-rank;
}
Histogram exhaustive_rank(int p,Histogram& all) {
  auto ms=matrices(p);
  std::vector<Columns> ad;
  for(const auto& a:ms) ad.push_back(operator_columns(a,p));
  std::vector<bool> seen(ms.size());
  Histogram hist;
  std::size_t covered=0,orbits=0;
  for(std::size_t a=0;a<ms.size();++a) {
    if(seen[a]) continue;
    seen[a]=true; ++orbits;
    std::vector<int> queue{static_cast<int>(a)};
    for(std::size_t t=0;t<queue.size();++t)
      for(int i=0;i<3;++i) for(int j=0;j<3;++j) if(i!=j) {
        const int n=encode(conjugate(ms[queue[t]],i,j,p),p);
        if(!seen[n]) { seen[n]=true;queue.push_back(n); }
      }
    covered+=queue.size();
    for(std::size_t b=0;b<ms.size();++b) {
      int d=dimension(ad[a],ad[b],p);
      all[d]+=queue.size();
      if(bracket(ms[a],ms[b],p)==Mat{}) hist[d]+=queue.size();
    }
  }
  if(covered!=ms.size()) throw std::runtime_error("incomplete partition");
  std::cout<<"F"<<p<<" first matrices="<<covered<<" orbits="<<orbits<<"\n";
  print("commuting rank",hist,p);
  print("all rank",all,p);
  return hist;
}
// The proposed stratum coefficients, used only after the exhaustive counts.
Histogram prediction(Integer q) {
  const Integer l=q*q+q+1;
  const Integer t=static_cast<Integer>(power(q,12))+q*(q-1)*l*l*(power(q,5)-power(q,3))
    +q*(power(q,9)-power(q,3));
  const Integer d18=q*q,d10=q*q*(q*q-1)*l*l,d8=2*q*q*l*(q*q-1)*(q*q-q);
  return {{6,t-d18-d10-d8},{8,d8},{10,d10},{18,d18}};
}
int main() {
  Histogram binary_all;
  const auto brute=literal_binary(binary_all);
  for(int p:{2,3}) {
    Histogram all;
    auto actual=exhaustive_rank(p,all), predicted=prediction(p);
    print("predicted",predicted,p);
    if(actual!=predicted || (p==2 && (actual!=brute || all!=binary_all))) return 1;
  }
  std::cout<<"All strata agree.\n";
}
