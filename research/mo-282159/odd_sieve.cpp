#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>

// For each prime p, count all pairs (d,x_1) over F_p which reach
// x_p (x_p+d) != 0. Merge coincident trajectories while retaining multiplicity.
int main(int argc, char** argv) {
  const int bound=argc==2 ? std::atoi(argv[1]) : 2000;
  std::vector<bool> prime(bound+1,true);
  for (int p=2;p<=bound;++p) {
    if (!prime[p]) continue;
    for (int k=2*p;k<=bound;k+=p) prime[k]=false;
    std::vector<int> inv(p), square(p), active, next, count(p), second(p);
    inv[1]=1;
    for(int j=2;j<p;++j) inv[j]=p-(long long)(p/j)*inv[p%j]%p;
    long long bad=0;
    for(int d=0;d<p;++d) {
      active.clear();
      std::fill(count.begin(),count.end(),1);
      for(int x=0;x<p;++x) active.push_back(x);
      for(int x=0;x<p;++x) square[x]=(long long)x*(x+d)%p;
      for(int j=1;j<p;++j) {
        next.clear();
        for(int x:active) {
          int z=(x+(long long)square[x]*inv[j])%p;
          if(second[z]==0) next.push_back(z);
          second[z]+=count[x];
          count[x]=0;
        }
        count.swap(second);
        active.swap(next);
        if(active.size()==1 && square[active[0]]==0) break;
      }
      for(int x:active) if(square[x]!=0) bad+=count[x];
    }
    std::cout<<p<<" "<<bad<<"\n";
  }
}
