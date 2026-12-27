// Integer verification of the finite coefficient assertion in
// ExactFiveToEightCrossIntersection.md. GCC/Clang with unsigned 128-bit integers.
// Build: g++ -std=c++17 -O2 ExactSmallCrossIntersectionCheck.cpp -o check-small
// Run:   ./check-small
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <vector>

using I = unsigned __int128;
using P = std::vector<I>;
using U = std::uint64_t;

I binom[64][64]{};
I pow2(int n) { assert(n>=0 && n<128); return I(1)<<n; }
I choose(int n,int j) {
    assert(0<=n && n<64);
    return j<0 || j>n ? 0 : binom[n][j];
}
U small_choose(U n,int j) {
    U c=1;
    for(int i=1;i<=j;++i) c=c*(n+1-i)/i;
    return c;
}
U multiset_count(U n,int k) {
    if(k==0) return 1;
    if(n==0) return 0;
    return small_choose(n+k-1,k);
}
struct Group { int p,q,s; std::vector<P> factor; };

int main() {
    for(int s=0;s<64;++s) {
        binom[s][0]=binom[s][s]=1;
        for(int j=1;j<s;++j) binom[s][j]=binom[s-1][j-1]+binom[s-1][j];
    }
    for(int l=5;l<=8;++l) {
        // Target T_l = binom(2*l,l) / 2^(2*l).
        const I T=choose(2*l,l);
        auto below=[&](const I &numerator,int exponent) {
            // All mass-cap exponents <=108 and l<=8. Its numerator is
            // <=6*2^exponent; thus the cross products are <2^127.
            assert(exponent<=108 && numerator<=6*pow2(exponent));
            return numerator*pow2(2*l)<T*pow2(exponent);
        };
        // 3/2 * M_s and 3/4 * M_R are the analytic upper bounds.
        int Smax=1; while(!below(3*choose(Smax,Smax/2),Smax+1)) ++Smax;
        --Smax;
        int Rmax=0; while(!below(3*choose(Rmax,Rmax/2),Rmax+2)) ++Rmax;
        --Rmax;
        assert((Smax==std::array<int,4>{22,26,32,36}[l-5]));
        assert((Rmax==std::array<int,4>{4,6,6,8}[l-5]));
        std::vector<Group> groups;
        for(int s=1;s<=Smax;++s) for(int p=0;p<=s;++p) {
            int q=s-p;
            Group G{p,q,s,std::vector<P>(2*l+1,P(l+1))};
            for(int t=-l;t<=l;++t) for(int j=0;j<=l;++j)
                G.factor[t+l][j]=choose(p,j+(t>0?t:0))*choose(q,j+(t<0?-t:0));
            groups.push_back(std::move(G));
        }
        const int N=groups.size();
        assert(N==Smax*(Smax+3)/2);

        for(auto pair : {std::array<int,2>{3,1},std::array<int,2>{4,2}}) {
            const int k=pair[0],h=pair[1];
            const I K=choose(k,h);
            std::vector<int> indices(k);
            U pruned=0, remaining=0, coefficients=0;
            // Scale surviving coefficient probabilities to a common dyadic denominator.
            // Check before doing any leaf arithmetic that the cap has restricted
            // its exponent to <=50. The cap tests above are safe independently.
            const int common=50;
            int maximum_exponent=0;
            I max_scaled=0;
            std::function<void(int,int,const I&,int)> enumerate =
            [&](int i,int start,const I& capnum,int capexp) {
                if(i<k) {
                    for(int j=start;j<N;++j) {
                        const int s=groups[j].s;
                        const I Mnum=choose(s,s/2);
                        // The point-mass product omits index 0. All remaining
                        // groups have size >=s, so M_s^{future} bounds them.
                        int future=k-i-(i==0?1:0);
                        I bound=capnum;
                        for(int a=0;a<future;++a) bound*=Mnum;
                        if(below(bound,capexp+future*s)) {
                            // Later j have no larger binomial point mass.
                            // Every nondecreasing completion from j is pruned.
                            pruned+=multiset_count(N-j,k-i);
                            break;
                        }
                        indices[i]=j;
                        if(i==0) enumerate(i+1,j,capnum,capexp);
                        else enumerate(i+1,j,capnum*Mnum,capexp+s);
                    }
                    return;
                }
                ++remaining;
                int total=0;for(int idx:indices) total+=groups[idx].s;
                assert(total+Rmax<=common);
                if(total+Rmax>maximum_exponent) maximum_exponent=total+Rmax;

                // coeff[w] = 2^total [u^w]S(u).
                P coeff(l+1);
                for(int t=-l;t<=l;++t) {
                    int cost=t>=0?h*t:(k-h)*(-t);
                    if(cost>l) continue;
                    int degree=l-cost;
                    P a(degree+1);a[0]=1;
                    for(int idx:indices) {
                        P b(degree+1);
                        for(int v=0;v<=degree;++v)
                            for(int j=0;j+v<=degree;++j)
                                b[j+v]+=a[v]*groups[idx].factor[t+l][j];
                        a=std::move(b);
                    }
                    for(int j=0;j<=degree;++j) coeff[j+cost]+=K*a[j];
                }
                for(int R=0;R<=Rmax;++R) {
                    I numerator=0;
                    for(int w=0;w<=l;++w) numerator+=coeff[w]*choose(R,l-w);
                    ++coefficients;
                    const int exponent=total+R;
                    if(!below(numerator,exponent)) {
                        std::cerr<<"target coefficient inequality failed: l="<<l
                                 <<" k="<<k<<" R="<<R<<"\n";
                        std::exit(1);
                    }
                    I scaled=numerator*pow2(common-exponent);
                    if(scaled>max_scaled) max_scaled=scaled;
                }
            };
            enumerate(0,0,K,0);
            U all=multiset_count(N,k);
            assert(pruned+remaining==all);
            assert(coefficients==U(Rmax+1)*remaining);
            int e=common;
            while(e>0 && (max_scaled & 1)==0) {max_scaled>>=1;--e;}
            std::cout<<"l="<<l<<" k="<<k<<" Smax="<<Smax<<" Rmax="<<Rmax
                     <<" candidates="<<all<<" pruned="<<pruned
                     <<" surviving="<<remaining<<" coefficients="<<coefficients
                     <<" max_exponent="<<maximum_exponent
                     <<" largest="<<U(max_scaled)<<"/"<<U(pow2(e))<<std::endl;
        }
    }
    std::cout<<"All integer checks passed.\n";
}
