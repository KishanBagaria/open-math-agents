#include <cstdio>
#include <string>
#include <iostream>
#include <algorithm>
#include <cstdint>
using V=__uint128_t;using U=uint64_t;
U a9[21];V a10[21];U seen,cap=10000000;
U dfs(int h,U P,V d){
 if((V)P*a9[h]<=d)return 0;
 if(P>=d+a10[h])return (U)a10[h];
 if(!h)return 1;
 U tot=0;V place=a10[h-1];
 for(int j=9;j>=0;j--){
     V v=d+(9-j)*place; U m=P*std::max(1,j);
     if((V)m*a9[h-1]<=v)break;
     tot+=dfs(h-1,m,v);if(tot>cap)return cap+1;
 }
 return tot;
}
U cross(std::string s){
 int h=s.size()-1;V suffix=0;
 for(char c:s)suffix=suffix*10+c-'0';
 U count=0,P=1;
 for(char c:s){
    int b=c-'0';suffix=suffix%a10[h];
    for(int j=b-1;j>=0;j--){
      V d=suffix+(b-1-j)*a10[h];U m=P*std::max(1,j);
      if((V)m*a9[h]<=d)break;
      count+=dfs(h,m,d);if(count>cap)return cap+1;
    }
    P*=std::max(1,b);h--;
 }
 return count;
}

int main(){
 a9[0]=a10[0]=1; for(int i=1;i<=20;i++){a9[i]=9*a9[i-1];a10[i]=10*a10[i-1];}
 for(int h=0;h<19;h++)std::cout<<h<<" "<<dfs(h,2,(a10[h]-1)/9)<<"\n";
 std::cout<<19<<" "<<dfs(19,1,(a10[19]-1)/9)<<"\n";
}
