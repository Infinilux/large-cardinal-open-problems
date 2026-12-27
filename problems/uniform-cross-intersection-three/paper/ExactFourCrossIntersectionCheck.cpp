// Complete integer-arithmetic check of the finite coefficient lemma in
// ExactFourCrossIntersection.md. No graph or set-family search is performed.
// Build: g++ -std=c++17 -O2 ExactFourCrossIntersectionCheck.cpp -o check-four
// Run:   ./check-four
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <vector>

using I = unsigned __int128;
using P = std::array<I,5>;

I binom[20][20]{};
I pow2(int n) { assert(0 <= n && n < 128); return I(1) << n; }
I choose(int n,int j) {
    assert(0 <= n && n < 20);
    return j < 0 || j > n ? 0 : binom[n][j];
}

// A group contains p positive and q complemented copies of one special bit.
struct Group { int p,q,s; std::array<P,9> factor; };

int main() {
    for(int s=0;s<20;++s) {
        binom[s][0]=binom[s][s]=1;
        for(int j=1;j<s;++j) binom[s][j]=binom[s-1][j-1]+binom[s-1][j];
    }
    // 3/2 times the point mass of a fair Binomial(19,1/2) is < 35/128.
    assert(I(3)*choose(19,9)*128 < I(2)*pow2(19)*35);
    // 3/4 times the largest point mass at ordinary R=5 is < 35/128.
    assert(I(3)*choose(5,2)*128 < I(4)*pow2(5)*35);

    std::vector<Group> groups;
    for(int s=1;s<=18;++s) for(int p=0;p<=s;++p) {
        int q=s-p;
        Group G{p,q,s,{}};
        for(int t=-4;t<=4;++t) for(int j=0;j<=4;++j)
            G.factor[t+4][j]=choose(p,j+(t>0?t:0))*choose(q,j+(t<0?-t:0));
        groups.push_back(G);
    }
    assert(groups.size()==189);

    for(auto pair : {std::array<int,2>{3,1},std::array<int,2>{4,2}}) {
        const int k=pair[0],r=pair[1];
        const I K=choose(k,r);
        std::vector<int> indices(k);
        std::uint64_t all=0, remaining=0, coefficients=0;
        // Largest verified coefficient as numerator divided by 2^76.
        I max_scaled=0;
        std::function<void(int,int)> enumerate = [&](int i,int start) {
            if(i<k) {
                // Nondecreasing group order removes only permutations of groups.
                for(int j=start;j<int(groups.size());++j) {
                    indices[i]=j;
                    enumerate(i+1,j);
                }
                return;
            }
            ++all;
            // All groups are sorted by s. Omit the first group from the
            // point-mass product, using sum_t pi_first(t) = 1.
            I capnum=K;
            int capexp=0,total=groups[indices[0]].s;
            for(int j=1;j<k;++j) {
                const auto &G=groups[indices[j]];
                capnum*=choose(G.s,G.s/2); capexp+=G.s; total+=G.s;
            }
            // If S(1)<35/128, all convolutions are already strictly smaller.
            if(capnum*128 < 35*pow2(capexp)) return;
            ++remaining;

            // coeff[w] is 2^total times the special-block coefficient [u^w]S(u).
            P coeff{};
            for(int t=-4;t<=4;++t) {
                int cost=t>=0?r*t:(k-r)*(-t);
                if(cost>4) continue;
                int degree=4-cost;
                P a{1,0,0,0,0};
                for(int idx:indices) {
                    P b{};
                    for(int v=0;v<=degree;++v)
                        for(int j=0;j+v<=degree;++j)
                            b[j+v]+=a[v]*groups[idx].factor[t+4][j];
                    a=b;
                }
                for(int j=0;j<=degree;++j) coeff[j+cost]+=K*a[j];
            }
            for(int R=0;R<=4;++R) {
                I numerator=0;
                for(int w=0;w<=4;++w) numerator+=coeff[w]*choose(R,4-w);
                int exponent=total+R;
                assert(exponent<=76);
                ++coefficients;
                // The actual target is 35/128. We certify the stronger
                // bound 21/128 on every tuple that survives the crude cap.
                if (numerator*128 > 21*pow2(exponent)) {
                    std::cerr<<"coefficient bound failed for k="<<k<<", R="<<R<<"\n";
                    std::exit(1);
                }
                I scaled=numerator*pow2(76-exponent);
                if(scaled>max_scaled) max_scaled=scaled;
            }
        };
        enumerate(0,0);
        assert(all==(k==3?1143135ULL:54870480ULL));
        assert(remaining==(k==3?9504ULL:16755ULL));
        assert(coefficients==5*remaining);
        assert(max_scaled==21*pow2(69));
        std::cout<<"k="<<k<<" r="<<r<<" multisets="<<all
                 <<" surviving="<<remaining<<" coefficients="<<coefficients
                 <<" maximum=21/128 < 35/128\n";
    }
    std::cout<<"All integer checks passed.\n";
}
