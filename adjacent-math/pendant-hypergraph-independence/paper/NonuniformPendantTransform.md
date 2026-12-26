# Nonuniform pendant-edge transform for strong independence polynomials

Source: [Real-Rootedness via Pendant Extensions and Clique Graphs](https://arxiv.org/abs/2612.40931), §7 first further question, which asks for a nonuniform or multivariable pendant-edge transform. We answer that question explicitly, and give the precise universal real-rootedness behavior for any common list of pendant sizes. We do not claim a complete classification of all nonuniform real-rooted cases or unimodality of arbitrary linear hypertrees.

Let H have vertex set V. For each v∈V attach m_v pendant hyperedges at v, whose sets of auxiliary vertices are mutually disjoint and avoid V; hyperedge j at v consists of v and a_{v,j}>=1 auxiliary vertices. The resulting hypergraph is H'. Put

    A_v(x)=∏_{j=1}^{m_v}(1+a_{v,j}x),
    F_H(y)=Σ_{S strong independent in H} ∏_{v∈S} y_v.

Then the exact formula is

    I_s(H';x)=Σ_{S strong independent in H} x^{|S|}∏_{v∉S}A_v(x)
             =(∏_{v∈V} A_v(x)) F_H((x/A_v(x))_{v∈V}).

Indeed classify a strong independent set in H' by its selected old vertices S. These must be strong independent in H. At v∈S no auxiliary vertex from any attached edge may be selected. At each absent old vertex v∉S, one can independently choose no auxiliary or one of a_{v,j} auxiliaries in each j-th edge, giving factor 1+a_{v,j}x. All choices are independent across pendant hyperedges because the auxiliary sets are private. The displayed rational substitution is a polynomial by the sum expression. Empty attachment lists give factor one, so selective attachments and arbitrarily varying counts and sizes are included.

## Universal real-rootedness for a fixed common nonuniform-size list

Suppose every old vertex gets the same list of b pendant sizes a₁,...,a_b, not necessarily equal, and P(x)=∏(1+a_j x). If the old strong independence polynomial is real-rooted it can be expressed as ∏_{i=1}^α(1+c_i x) with c_i>0 (constant one, positive coefficients and only negative real roots). With n=|V| the transform gives

    I_s(H';x)=P(x)^{n−α} ∏_{i=1}^α (P(x)+c_i x).

For b=0 the transform is unchanged. For b=1 each new factor is linear with positive coefficients. For b=2, each new quadratic has discriminant
    (a₁−a₂)^2 + 2c_i(a₁+a₂)+c_i² >0,
and negative real roots by its positive coefficients. Thus b<=2 universally preserves real-rootedness for arbitrary common lists.

For b>=3 universal preservation fails even for H consisting of one hyperedge on N vertices, with I_s(H;x)=1+Nx. The new polynomial is P^{N−1}(P+Nx). Write P(x)=1+p₁x+p₂x²+p₃x³+..., where p₃>0. If P+Nx were real-rooted, its positive coefficients would be log-concave by Newton's inequalities; in particular p₂²>=(p₁+N)p₃. Choose N>p₂²/p₃−p₁. This is impossible, proving the exact universal-preservation threshold b<=2 for arbitrary common size lists, including unequal sizes. The source's stronger result for uniform equal-size lists remains valid and is not claimed as new.

## Even one pendant per vertex with varying sizes can fail

Take H to be the ordinary three-vertex path viewed as a 2-uniform hypergraph, whose independence polynomial is 1+3x+x², real-rooted. Attach one edge with two auxiliaries at its center and one edge with one auxiliary at each end. The nonuniform formula, grouping by selection of the center, gives

    I_s(H';x)=(1+2x)(1+2x)^2 + x(1+x)^2
             =1+7x+14x²+9x³.

The cubic has discriminant −31, hence it has a nonreal conjugate pair. This exhibits explicit failure of universal real-rootedness for varying pendant sizes even when the number of attached hyperedges per vertex is uniformly one. It does not contradict the equal-size result or the selective degree-two criterion. Similar polynomials may occur in older graph examples; the point here is the exact adapted transform and its application to this pendant pattern.
