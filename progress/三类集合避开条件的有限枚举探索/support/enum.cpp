#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <fstream>
#include <cstdint>
using namespace std;
using Row=array<int,5>;
using Mask=__uint128_t;
vector<Row>P;
Mask avoid[5][5], other[120];
vector<Row> Y,Z;
vector<int>X;
int q;
long long ok[12],hits[12],graph[12];int best[6];
bool good(int x,Row &A){
 for(int u:A)for(int v:A)if(u!=v&&!(u&~v&~x))return 0;
 return 1;
}
bool some(Mask m){return m!=0;}
int bottom(Mask m){return uint64_t(m)?__builtin_ctzll(m):64+__builtin_ctzll(m>>64);}
bool compat(Mask M,Mask N){
 while(M){int a=bottom(M); if(N&other[a])return 1; M&=M-1;}
 return 0;
}
bool triple(Mask M,Mask N, Mask O){
 while(M){int a=bottom(M); if(compat(N&other[a],O&other[a]))return 1;M&=M-1;}
 return 0;
}
Row y,z,chosen;
Mask A[256],orig[256],pairs[256],prevv[7][6];
int one_more[256],pool[6][256],Yid,Zid;
void dfs(int d,int size,int used){
 ok[d]++; best[d]=max(best[d],size);
 if(d==5){
 if(used!=255)return;
 cerr<<"FOUND "<<q<<' '<<Yid<<' '<<Zid<<endl;for(auto w:{chosen,y,z}){for(int i:w)cerr<<i<<' ';cerr<<endl;}
 exit(0);
 }
 if(size+d<5)return;
 for(int r=0;r<=size+d-5;r++){
  int a=pool[d][r]; Mask m=orig[a]; bool bad=false;
  for(int j=0;j<d;j++){
   int b=chosen[j];
   m&=pairs[b&~a];
   prevv[d+1][j]=prevv[d][j]&pairs[a&~b];
   if(!m||!prevv[d+1][j]){bad=true;break;}
  }
  if(bad)continue;
  hits[d+1]++;
  prevv[d+1][d]=m;
  for(int j=0;!bad&&j<=d;j++)for(int k=0;k<j;k++){
    if(!compat(prevv[d+1][j],prevv[d+1][k])) {bad=true;break;}
    if(q==2&&d>=2)for(int l=0;l<k;l++)if(!triple(prevv[d+1][j],prevv[d+1][k],prevv[d+1][l])){bad=true;break;}
  }
  if(bad)continue;
  graph[d+1]++;
  int s=0;
  for(int t=r+1;t<size;t++){
   int b=pool[d][t];if((orig[b]&pairs[a&~b])&&(m&pairs[b&~a]))pool[d+1][s++]=b;
  }
  chosen[d]=a;
  dfs(d+1,s,used|a);
 }
}
int main(int argc,char**argv){
 q=atoi(argv[1]); Row v={0,1,2,3,4};do{P.push_back(v);}while(next_permutation(v.begin(),v.end()));
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)for(int k=0;k<120;k++)if (P[k][i]!=j)avoid[i][j]|=Mask(1)<<k;
 for(int k=0;k<120;k++){other[k]=~Mask(0);for(int i=0;i<5;i++)other[k]&=avoid[i][P[k][i]];}
 int n,h,t;cin>>n>>h>>t;Y.resize(n);Z.resize(h);X.resize(t);for(auto &u:Y)for(int &a:u)cin>>a;for(auto &u:Z)for(int &a:u)cin>>a;for(auto &x:X)cin>>x;
 for(Yid=0;Yid<n;Yid++){
  y=Y[Yid];vector<int> tx; for(int x:X)if(good(x,y))tx.push_back(x);
  for(Zid=0;Zid<h;Zid++){
   z=Z[Zid];bool bad=false;
   for(int i=0;i<5;i++)if(!good(y[i],z)||!good(z[i],y)){bad=true;break;}
   if(bad)continue;
   int size=0,cov=0;
   for(int x:tx)if(good(x,z)){
    Mask m=(Mask(1)<<120)-1;
    for(int i=0;i<5&&m;i++)for(int j=0;j<5;j++){
     int w=x|y[i]|z[j];
     for(int l=0;l<5;l++)if((l!=i&&!(y[l]&~w))||(l!=j&&!(z[l]&~w))){m&=avoid[i][j];break;}
    }
    if(m){orig[x]=m;cov|=x;pool[0][size++]=x;}
   }
   if(cov!=255||size<5)continue;
   for(int i=0;i<256;i++){Mask m=(Mask(1)<<120)-1;for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(!(i&~(y[a]|z[b])))m&=avoid[a][b];pairs[i]=m;}
   dfs(0,size,0);
  }
  if(Yid%20==0)cerr<<Yid<<" of "<<n<<" : "<<ok[0]<<" adm; "<<ok[2]<<' '<<ok[3]<<' '<<ok[4]<<' '<<ok[5]<<endl;
 }
 for(int i=0;i<=5;i++)cerr<<i<<" cnt:"<<ok[i]<<" h:"<<hits[i]<<" g:"<<graph[i]<<" max:"<<best[i]<<endl;
}
