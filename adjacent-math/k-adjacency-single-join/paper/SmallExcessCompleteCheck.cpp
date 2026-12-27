// Complete small-basis certificate for E_4(5), E_4(6), E_4(7).
// All graphs labelled on their chosen adjacency basis are enumerated;
// only outside signatures (not arbitrary graph orders) are considered.
#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <vector>
using namespace std;
static int pc(int a){return __builtin_popcount(unsigned(a));}

// B are closed nonneighborhood masks of an original graph. Returns 0 if the
// full joined set is infeasible, 1 if it has a proper 4-generator, 2 if all
// join vertices are mandatory in every 4-generator.
static int join_type(const vector<int>& B) {
  int n=B.size(),forced=0,all=(1<<(n+1))-1;
  for(int i=0;i<n;i++){
    if(pc(B[i])<3)return 0;
    if(pc(B[i])==3)forced|=B[i]|(1<<n);
  }
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
    int c=(B[i]^B[j])|(1<<i)|(1<<j);
    if(pc(c)<4)return 0;
    if(pc(c)==4)forced|=c;
  }
  return forced==all?2:1;
}

static void check_bound(int s) {
  vector<pair<int,int>> edges;
  for(int i=0;i<s;i++)for(int j=i+1;j<s;j++)edges.push_back({i,j});
  long long good_basis=0, compatible_triples=0, feasible_10=0;
  int max_out=0;
  int M=(1<<s)-1;
  // Enumerate the complement of H[S]; closed nonneighborhoods include self.
  for(int mask=0;mask<(1<<edges.size());mask++){
    vector<int> A(s);
    for(int i=0;i<s;i++)A[i]=1<<i;
    for(int i=0;i<int(edges.size());i++)if(mask>>i&1){
      auto[u,v]=edges[i];A[u]|=1<<v;A[v]|=1<<u;
    }
    bool ok=true;
    for(int i=0;i<s&&ok;i++)for(int j=i+1;j<s;j++)
      if(pc((A[i]^A[j])|(1<<i)|(1<<j))<4){ok=false;break;}
    if(!ok)continue;
    ++good_basis;
    vector<int> candidates;
    for(int code=0;code<=M;code++){
      bool fit=true;
      for(int i=0;i<s;i++)
        if(pc((A[i]^code)|(1<<i))<4){fit=false;break;}
      if(fit)candidates.push_back(code);
    }
    // Enumerate all cliques in the finite compatibility graph on possible
    // outside signatures. Ascending indices avoid repeated signature sets.
    vector<int> chosen;
    function<void(int)> extend=[&](int i){
      max_out=max(max_out,int(chosen.size()));
      if(s==7&&chosen.size()==3){
        ++compatible_triples;
        // There are at most three edges among the three outside vertices,
        // so consider all eight possibilities for their complement.
        vector<int>B=A;
        for(int t=0;t<3;t++){
          B.push_back(chosen[t]|(1<<(s+t)));
          for(int j=0;j<s;j++)if(chosen[t]>>j&1)B[j]|=1<<(s+t);
        }
        for(int maskout=0;maskout<8;maskout++){
          vector<int>C=B;int e=0;
          for(int u=s;u<s+3;u++)for(int v=u+1;v<s+3;v++,e++)
            if(maskout>>e&1){C[u]|=1<<v;C[v]|=1<<u;}
          int type=join_type(C);
          if(type!=0)++feasible_10;
          assert(type!=2);
        }
      }
      for(int j=i;j<int(candidates.size());j++){
        bool fits=true;
        for(int x:chosen)if(pc(x^candidates[j])<4){fits=false;break;}
        if(fits){chosen.push_back(candidates[j]);extend(j+1);chosen.pop_back();}
      }
    };
    extend(0);
  }
  cout<<"basis size "<<s<<", admissible labelled basis graphs "<<good_basis
      <<", maximum outside signatures "<<max_out;
  if(s==7)cout<<", compatible triples "<<compatible_triples
              <<", feasible order-ten extensions "<<feasible_10
              <<", every feasible joined graph has a removable vertex";
  cout<<"\n";
  assert(max_out==(s==5?0:(s==6?1:3)));
}

static pair<int,int> dimensions(const vector<int>& B) {
  int n=B.size(),h=n+1,j=n+2;
  assert(join_type(B)!=0);
  for(int S=0;S<(1<<n);S++){
    bool ok=true;
    for(int u=0;u<n&&ok;u++)for(int v=u+1;v<n;v++)
      if(pc(S&((B[u]^B[v])|(1<<u)|(1<<v)))<4){ok=false;break;}
    if(!ok)continue;
    h=min(h,pc(S));
    for(int take_z=0;take_z<2;take_z++){
      bool works=true;
      for(int i=0;i<n;i++)if(pc(S&B[i])+take_z<4){works=false;break;}
      if(works)j=min(j,pc(S)+take_z);
    }
  }
  return {h,j};
}

int main(){
  for(int s=5;s<=7;s++)check_bound(s);
  vector<vector<int>> lower={{25,22,14,13,19},
                            {39,23,15,76,82,97,120},
                            {433,170,284,398,149,291,448,219,365}};
  for(int t=0;t<3;t++){
    auto [h,j]=dimensions(lower[t]);
    assert(h==t+5&&j-h==t+1);
    cout<<"lower witness "<<h<<" -> "<<j<<"\n";
  }
}
