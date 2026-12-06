#include <iostream>
#include <vector>
#include <algorithm>
// Backward, starting with all residues that fail the divisibility test.
// For a preceding index j the reachable target products j*z form a table.
int main() {
  std::vector<int> expected{1,1,3,3,7,23,23,47,47,111};
  for(int e=1;e<=10;++e) {
    int M=1<<e, mask=M-1,worst=0;
    for(int d=0;d<M;++d) {
      std::vector<int> forbidden, previous;
      std::vector<char> values(M);
      for(int x=0;x<M;++x) if(x*(x+d)&mask) forbidden.push_back(x);
      int steps=0;
      while(!forbidden.empty()) {
        if(++steps>=M) return 1;
        int j=M-steps;
        std::fill(values.begin(),values.end(),false);
        for(int z:forbidden) values[(j*z)&mask]=true;
        previous.clear();
        for(int x=0;x<M;++x) if(values[(x*(x+j+d))&mask]) previous.push_back(x);
        previous.swap(forbidden);
      }
      worst=std::max(worst,steps);
    }
    if(worst!=expected[e-1]) return 2;
    std::cout<<M<<" "<<worst<<"\n";
  }
}
