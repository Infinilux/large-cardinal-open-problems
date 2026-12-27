// Independent finite check for Conjecture 1, n=5 and n=6.
// Uses every labelled graph and every labelled Prufer spanning tree.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>

static void run(int n) {
  int m=n*(n-1)/2, M=1<<m;
  int pair_index[6][6] = {};
  std::vector<std::pair<int,int>> ed;
  for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) {
    pair_index[i][j]=pair_index[j][i]=int(ed.size());
    ed.push_back({i,j});
  }
  std::vector<int> perm(n);
  std::iota(perm.begin(),perm.end(),0);
  std::vector<std::vector<unsigned short>> image;
  std::vector<int> perm_moved;
  do {
    int moved=0;
    for(int i=0;i<n;i++) moved+=(perm[i]!=i);
    perm_moved.push_back(moved);
    std::vector<unsigned short> tr(M,0);
    int bit_image[15]={};
    for(int i=0;i<m;i++) bit_image[i]=1<<pair_index[perm[ed[i].first]][perm[ed[i].second]];
    for(int x=1;x<M;x++) {
      int k=__builtin_ctz(unsigned(x));
      tr[x]=tr[x&(x-1)] | bit_image[k];
    }
    image.push_back(std::move(tr));
  } while(std::next_permutation(perm.begin(),perm.end()));
  // Prufer decoder
  int ppt=1;
  for(int i=0;i<n-2;i++)ppt*=n;
  std::vector<int> trees;
  for(int k=0;k<ppt;k++) {
    int tmp=k, seq[4]={}, degree[6]={};
    std::fill(degree,degree+n,1);
    for(int i=0;i<n-2;i++) {seq[i]=tmp%n;tmp/=n; ++degree[seq[i]];}
    int T=0;
    for(int i=0;i<n-2;i++){
      int v=0;while(degree[v]!=1)++v;
      T|=1<<pair_index[v][seq[i]];
      --degree[v];--degree[seq[i]];
    }
    int u=0;while(degree[u]!=1)++u;degree[u]=0;
    int v=0;while(degree[v]!=1)++v;
    T|=1<<pair_index[u][v];
    trees.push_back(T);
  }
  std::sort(trees.begin(),trees.end());
  assert(std::adjacent_find(trees.begin(),trees.end())==trees.end());
  int desired_max=0,bad_max=0, good_graphs=0,bad_graphs=0;
  int connected_nontrivial=0;
  for(int G=0;G<M;G++) {
    std::vector<int> aut;
    for(int p=1;p<int(image.size());p++) if(image[p][G]==G)aut.push_back(p);
    if(aut.empty())continue;
    bool desired=aut.size()==1&&perm_moved[aut[0]]==2;
    int count=0;
    bool connected=false;
    for(int T:trees) if((T&G)==T){
      connected=true;
      bool fixed=true;
      for(int p:aut) if(image[p][T]!=T) {fixed=false;break;}
      if(fixed)count++;
    }
    if(!connected) continue;
    connected_nontrivial++;
    int &best=desired?desired_max:bad_max;
    int &nb=desired?good_graphs:bad_graphs;
    if(count>best){best=count;nb=1;}
    else if(count==best)nb++;
  }
  std::cout<<"n="<<n<<" connected nontrivial graphs (labelled)="<<connected_nontrivial
           <<" desired max="<<desired_max<<" (attained by "<<good_graphs<<" graphs)"
           <<" other max="<<bad_max<<" (attained by "<<bad_graphs<<" graphs)\n";
  if(n==5) assert(desired_max==2 && bad_max==3); else assert(desired_max>bad_max);
}

int main() {run(5);run(6);}
