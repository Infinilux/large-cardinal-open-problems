# Finite-dimensional DSP versus UDSP: planar theorem and closed-extreme-set counterexample

Source: Peralta–Saavedra, [Double spheres, measures of eccentricity, partial isometries and tripotents](https://arxiv.org/pdf/2612.39683#page=62), Problem 10.9. The paper asks which finite-dimensional DSP spaces have the uniform version UDSP. We prove all real spaces of dimension at most two with DSP have UDSP, but a real three-dimensional space can have DSP and a closed set of extreme points without UDSP. This is a partial classification, not the complete answer to 10.9.

Write \(A(e)=\{v\in S_X:\|e-v\|=2\}\). UDSP means that for every \(\varepsilon>0\) there is a \(\delta>0\) such that whenever \(e\) is extreme, \(a\in B_X\) and \(\|e-a\|\ge\varepsilon\), then \(\operatorname{dist}(a,A(e))\le2-\delta\). We use source Proposition 2.11, identifying the double sphere of \(e\) with the intersection of maximal convex subsets of the sphere containing \(e\); equivalently the maximal proper faces there. Also \(A(e)\) is the union of negatives of all exposed faces containing \(e\), by the norming-functional criterion for distance two.

## 1. The planar case

The extreme set of a planar compact convex body is closed. Indeed a nonextreme boundary point is in the relative interior of a supporting segment; choose two points on either side in that segment and a point in the interior of the body. Their triangle contains all points of the body sufficiently close to the given point, except possibly its base line, which is itself a nonextreme segment near the point. Those off the base lie in the interior of the triangle. Thus nonextreme points cannot be limits of extreme points.

Suppose that a real two-dimensional DSP space is not UDSP. Compactness and closedness give sequences of extreme \(e_n\to e\) with \(e\) extreme, \(a_n\to a\in B_X\) with \(a\ne e\), and \(\operatorname{dist}(a_n,A(e_n))\to2\). Since \(-e_n\in A(e_n)\) we have \(\|a+e\|=2\). The two distinct points \(a,e\) belong to a common supporting segment \(F\) of the ball, enlarged to a maximal proper face. It is nondegenerate and \(e\) is one endpoint. By DSP and the maximal-face intersection formula there must be a distinct maximal proper face \(G\) containing \(e\). In a plane it cannot be a singleton, which would not be maximal. These two distinct supporting segments have different lines. Their supporting halfplanes confine the body to the angular wedge between the two inward segment rays. Pick \(p\in F\setminus\{e\}\) and \(q\in G\setminus\{e\}\). The triangle with vertices \(e,p,q\) contains all sufficiently near points of the body inside the wedge; each point except \(e\) is either interior or on one of the two nonextreme segment portions. Hence \(e\) is an isolated extreme point. Eventually \(e_n=e\), and the distance to the fixed compact antipode set is continuous, giving \(\operatorname{dist}(a,A(e))=2\), contrary to DSP. The one-dimensional case is immediate.

## 2. A three-dimensional example

Modify the curve in source Proposition 9.19. In \(\mathbb R^3\), let
\[
 f_\pm=(1,\pm1,0),\quad F=[f_-,f_+],\quad
 c_t=(1-t^4,1-t,t^2)\quad(0\le t\le1),\quad C=\{c_t:0\le t\le1\},
 \quad B=\operatorname{conv}(F\cup(-F)\cup C\cup(-C)).
\]
This is a centrally symmetric compact convex body with nonempty interior because \(f_+,f_-,c_1\) are linearly independent; its gauge is a norm. Note that \(c_0=f_+\), not the midpoint of \(F\).

Let \(0<t<1\). Any norming supporting functional \(\phi=(\alpha,\beta,\gamma)\) at \(c_t\) must satisfy \(\beta=2\gamma t-4\alpha t^3\) by stationarity along the curve. Comparing with \(f_+\) and \(f_-\), respectively, gives
\[
 \gamma\le3\alpha t^2,\qquad
 \gamma(4-t)\ge\alpha t^2(8-3t).
\]
The lower coefficient \((8-3t)/(4-t)\) is strictly less than 3 and positive; consequently \(\alpha>0\) (zero would force the entire functional zero; negative reverses the bounds incompatibly). Rescale to \(\alpha=1\), set \(L=t^2(8-3t)/(4-t)\), and obtain \(\gamma\in[L,3t^2]\).

Conversely every such functional supports there. Indeed
\[
 \phi(c_t)-\phi(c_s)=(s-t)^2(s^2+2ts+3t^2-\gamma)\ge0
\]
for \(0\le s\le1\); equality only at \(s=t\), or additionally \(s=0\) when \(\gamma=3t^2\). The comparison with \(f_-\) is equality exactly at \(\gamma=L\); with \(f_+\) exactly at the upper endpoint. The negative generators do not maximize: since \(\gamma\ge0\) and the first two coordinates of \(c_s\) lie in \([0,1]\), \(\phi(c_s)\ge\min(0,\beta)\), whereas \(\phi(c_t)\ge1+|\beta|\). Also \(\phi(-f_\pm)\le-1+|\beta|<\phi(c_t)\). Hence the exposed faces through \(c_t\) are the singleton for interior \(\gamma\) and precisely \([c_t,f_-]\), \([c_t,f_+]\) at the endpoints. The latter two faces are maximal because any larger proper face containing \(c_t\) would have to be contained in a supporting exposed face through \(c_t\), and no such exposed face properly contains either segment. They intersect only at \(c_t\). Thus \(c_t\) is exposed and has trivial double sphere.

The endpoint \(c_1=(0,0,1)\) belongs to the two triangular facets on \(z+y=1\) and \(z-y=1\). Direct substitution of the generators shows these are \(\operatorname{conv}(c_1,f_+,-f_-)\) and \(\operatorname{conv}(c_1,f_-,-f_+)\), respectively; the only intersection is \(c_1\). Thus \(c_1\) is extreme and has trivial double sphere. Each \(f_\pm\) is uniquely exposed by \(x\pm y\), respectively. It lies in a maximal proper face containing the exposed segment \(F\), and also in the maximal segment \([c_t,f_\pm]\) for any fixed \(0<t<1\). No proper face can contain both \(F\) and \(c_t\): a supporting functional must have \(\beta=0\) to contain \(F\); at \(c_t\) this would imply \(\gamma=2\alpha t^2>0\), and for sufficiently small positive \(s\), \(\phi(c_s)=\alpha(1-s^4)+\gamma s^2>\alpha=\phi(F)\). Hence the two maximal faces intersect only at \(f_\pm\). All antipodal cases follow by symmetry.

Every extreme point lies in the compact generating union by finite-dimensional Carathéodory's theorem, and the interior points of \(F,-F\) are not extreme. We have shown all other generators extreme, so the extreme set is the closed set \(\{\pm f_\pm\}\cup C\cup(-C)\), and the space has DSP.

Nevertheless fix \(a=f_-\). As \(t\downarrow0\), \(\|a-c_t\|\to\|f_--f_+\|=2\) (the second coordinate functional has dual norm 1). Every antipode \(v\in A(c_t)\) belongs to one of the two negative segments \(-[c_t,f_\pm]\), so \(v_1\le-(1-t^4)\). The first coordinate functional also has dual norm 1, giving \(\|a-v\|\ge2-t^4\). Hence UDSP fails despite the closed extreme set. Three is the smallest real dimension in which this phenomenon can occur.

The full higher-dimensional classification in Problem 10.9 remains open here. Independent mathematical checking completed; external review pending.
