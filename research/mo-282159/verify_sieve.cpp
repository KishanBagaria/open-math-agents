#include <vector>
#include <iostream>
#include <fstream>
#include <cstdlib>

int main(int argc,char** argv) {
    if(argc!=2) return 2;
    std::ifstream expected(argv[1]); int nextP; long long expectedFailures;
    int last=1, rows=0;
    while(expected>>nextP>>expectedFailures) {
        for(int p=last+1;p<=nextP;++p) {
            bool prime=true;
            for(int t=2;t*t<=p;++t) if(p%t==0){prime=false;break;}
            if(prime != (p==nextP)) return 3;
        }
        last=nextP; int p=nextP;
        std::vector<int> seen(p*p,-1), inverses(p), path;
        std::vector<char> result(p*p);
        for(int i=1;i<p;++i) {
            int a=1,e=p-2,b=i;
            while(e){if(e%2)a=(long long)a*b%p;b=(long long)b*b%p;e/=2;}
            inverses[i]=a;
        }
        long long failures=0;
        for(int d=0;d<p;++d) for(int a=0;a<p;++a) {
            path.clear();int x=a,stage=1,fail;
            while(true) {
                if(x==0 || x+d==p) {fail=0;break;}
                if(stage==p){fail=1;break;}
                const int loc=stage*p+x;
                if(seen[loc]==d){fail=result[loc];break;}
                path.push_back(loc);
                x=(long long)x*(x+stage+d)%p*inverses[stage]%p;
                ++stage;
            }
            failures+=fail;
            for(int loc:path){seen[loc]=d;result[loc]=fail;}
        }
        if(failures!=expectedFailures){std::cerr<<"Mismatch at "<<p<<"\n";return 4;}
        ++rows;
    }
    std::cout<<"Verified "<<rows<<" consecutive prime rows through "<<last<<"\n";
}
