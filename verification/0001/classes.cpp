// Compile: g++ -std=c++17 -O3 classes.cpp -o classes
// Generate one representative per isomorphism class, n<=8.
// Pair i<j has bit binom(j,2)+i. An extension only sets new high bits.
#include <bits/stdc++.h>
using namespace std;
int bit(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
int main(){
 vector<unsigned> reps={0};
 for(int n=2;n<=8;n++){
   int m=n*(n-1)/2, half=m/2; unsigned size=1u<<m;
   vector<uint64_t> seen((size+63)/64);
   // Lookup permutations chunk by chunk in 7-bit blocks
   struct Map{unsigned M[4][128];};
   vector<int> p(n);iota(p.begin(),p.end(),0);
   int cnt=1;for(int i=1;i<=n;i++)cnt*=i;
   vector<Map> perms(cnt); int idx=0;
   do{
     int im[28]={};
     for(int j=1;j<n;j++)for(int i=0;i<j;i++)im[bit(i,j)]=1u<<bit(p[i],p[j]);
     auto &M=perms[idx++].M;
     for(int d=0;d<4;d++)for(int a=1;a<128;a++)M[d][a]=M[d][a&(a-1)]|im[d*7+__builtin_ctz(a)];
   }while(next_permutation(p.begin(),p.end()));
   vector<unsigned> out;
   for(auto x:reps) for(unsigned nbr=0;nbr<(1u<<(n-1));nbr++){
     unsigned z=x|(nbr<<(m-n+1));
     if(seen[z>>6]>>(z&63)&1)continue;
     out.push_back(z);
     for(auto &pm:perms){
       auto &M=pm.M;
       unsigned w=M[0][z&127]|M[1][(z>>7)&127]|M[2][(z>>14)&127]|M[3][z>>21];
       seen[w>>6]|=1ull<<(w&63);
     }
   }
   size_t covered=0;for(auto a:seen)covered+=__builtin_popcountll(a);
   assert(covered==size);
   cerr<<n<<" classes="<<out.size()<<" coverage="<<covered<<"\n";
   reps.swap(out);
 }
 for(auto x:reps)cout<<x<<"\n";
}
