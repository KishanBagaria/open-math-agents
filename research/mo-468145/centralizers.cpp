// Independent replay for the commuting contribution. No orbit representatives, no
// classification and no 27-by-18 relation matrix. Build with c++ -std=c++17 -O2.
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using M=std::array<int,9>;
using Coordinates=std::vector<M>;
int mod(int x,int p) {return (x%p+p)%p;}
int code(const M& x,int p) {int n=0;for(int i=8;i>=0;--i)n=n*p+x[i];return n;}
int power(int p,int e) {int v=1;while(e-->0)v*=p;return v;}
M commutator(const M& a,const M& b,int p) {
 M c{};
 for(int i=0;i<3;++i) for(int k=0;k<3;++k) for(int j=0;j<3;++j)
   c[3*i+j]+=a[3*i+k]*b[3*k+j]-b[3*i+k]*a[3*k+j];
 for(auto& v:c)v=mod(v,p);
 return c;
}
// Reduced row echelon form: return list of pivot columns. Works for F2 or F3.
std::vector<int> reduce(Coordinates& rows,int p) {
 std::vector<int> pivots;
 for(int j=0;j<9;++j) {
  int i=pivots.size(),k=i;
  while(k<static_cast<int>(rows.size()) && rows[k][j]==0) ++k;
  if(k==static_cast<int>(rows.size()))continue;
  std::swap(rows[i],rows[k]);
  int inverse=rows[i][j];
  for(int c=j;c<9;++c)rows[i][c]=mod(inverse*rows[i][c],p);
  for(int r=0;r<static_cast<int>(rows.size());++r)if(r!=i && rows[r][j]!=0) {
   int x=rows[r][j];
   for(int c=j;c<9;++c)rows[r][c]=mod(rows[r][c]-x*rows[i][c],p);
  }
  pivots.push_back(j);
 }
 return pivots;
}
Coordinates centralizer(const M& a,int p) {
 Coordinates rows(9);
 for(int i=0;i<9;++i){
  M e{};e[i]=1;auto image=commutator(a,e,p);
  for(int j=0;j<9;++j)rows[j][i]=image[j];
 }
 auto pivots=reduce(rows,p);
 std::array<bool,9> used{};for(int j:pivots)used[j]=true;
 Coordinates basis;
 for(int c=0;c<9;++c)if(!used[c]){
  M w{}; w[c]=1;
  for(int i=0;i<static_cast<int>(pivots.size());++i)w[pivots[i]]=mod(-rows[i][c],p);
  basis.push_back(w);
 }
 return basis;
}
void audit(int p) {
 const int size=power(p,9);
 std::vector<M> mats(size);
 std::vector<Coordinates> bases;
 for(int a=0;a<size;++a) {
  int n=a;for(auto& c:mats[a]){c=n%p;n/=p;}
  bases.push_back(centralizer(mats[a],p));
 }
 std::map<int,std::int64_t> counts;
 for(int a=0;a<size;++a) {
  const auto& ac=bases[a];
  std::vector<M> elements(1);
  for(const M& e:ac) {
   const int old=elements.size();
   for(int multiple=1;multiple<p;++multiple)for(int j=0;j<old;++j) {
    M w=elements[j]; for(int k=0;k<9;++k)w[k]=mod(w[k]+multiple*e[k],p);
    elements.push_back(w);
   }
  }
  for(const M& b:elements){
   const auto& bc=bases[code(b,p)];
   Coordinates image;
   for(const M& c:ac)image.push_back(commutator(b,c,p));
   for(const M& d:bc)image.push_back(commutator(mats[a],d,p));
   int dim=static_cast<int>(ac.size()+bc.size()-reduce(image,p).size());
   ++counts[dim];
  }
 }
 std::int64_t total=0,pairs=0;
 std::cout<<"F"<<p;
 for(auto [d,c]:counts){total+=c*power(p,d);pairs+=c;std::cout<<" dim"<<d<<"="<<c;}
 std::cout<<" pairs="<<pairs<<" weighted="<<total<<"\n";
}
int main(){audit(2);audit(3);}
