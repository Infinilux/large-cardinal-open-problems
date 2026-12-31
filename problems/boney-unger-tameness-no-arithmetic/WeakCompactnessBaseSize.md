# Small-base tameness forces the missing arithmetic

**Candidate paper proof.** Follow-up to [the finite-reference-bound and amalgamating torsor proofs](https://github.com/Infinilux/xiaoti-kuangzuo/blob/11d1f742092a8383febf10c64dc5aee831b1396d/problems/boney-unger-tameness-no-arithmetic/PaperProof.md), addressing the remaining weak-compactness base-size assumption in Boney–Unger, *Large Cardinal Axioms from Tameness in AECs*, Proc. AMS 145 (2017), 4517–4532, [arXiv:1509.01191v3](https://arxiv.org/pdf/1509.01191v3#page=11), Theorem 4.9(1), Corollary 4.10(1), Theorem 4.12, and the open remark (1) following Theorem 4.13. No formalization, peer review, or priority claim is made.

We use the original levelwise definition: an AEC is (<κ,κ)-tame if distinct Galois 1-types over each model of cardinality κ already differ over a strong submodel of cardinality <κ. The set-based version replaces the submodel by an arbitrary subset of size <κ. Quasi-essentially below κ has the meaning of the source Definition 4.11.

**Theorem.** In ZFC:

1. For any infinite σ<κ≤2^σ, there is an AEC with LS number exactly σ and amalgamation that fails (<κ,κ)-tameness, witnessed even over sets. In particular universal (<κ,κ)-tameness for AECs of LS number σ forces 2^σ<κ.
2. For every uncountable **regular** κ, if every AEC with amalgamation and LS number <κ is (<κ,κ)-tame, then κ is almost weakly compact in Boney–Unger's sense, with no cardinal-arithmetic assumption. The same holds for set-tameness. Together with the usual weak-compact-filter Łoś converse for AECs of smaller LS number this gives the arithmetic-free equivalence for regular κ.
3. For **any uncountable cardinal** κ, if every quasi-essentially-below-κ AEC with amalgamation is (<κ,κ)-tame (either the model or the set variant), then κ is weakly compact. Neither regularity nor any cardinal-arithmetic hypothesis need be imposed in this forward implication.

The first result supplies a necessary arithmetic restriction even at one fixed LS number. We do **not** assert that the full equation κ^σ=κ follows at that single LS number. We also do not assert a universal converse for the entire quasi-essentially-below-κ class under unrestricted syntactic language/LS conventions; in particular the model variant can encounter classes having no small models.

## 1. The arithmetic-obstruction AEC

Fix infinite σ and a set S⊆2^σ of size κ, with σ<κ≤2^σ. Choose a fixed profile v₀∈S for possible default use; the class does not name every member of S. The vocabulary has four disjoint sorts X,C,J,B, symbols as follows:

- Boolean unary predicates indexed by ξ<σ on X and on C, giving each element x∈X or c∈C a profile t(x) or t(c) in 2^σ; require these profiles to belong to S. Repetitions of a profile by distinct elements are allowed in BOTH sorts.
- A projection r:B→J required to be onto; a Boolean unary predicate Q on B, written q(b)∈{0,1}; an incidence E⊆B×X, written e(b,x)∈{0,1}.
- Countably many binary predicates L_n on B², and total binary functions w_k:B²→C for k<ω. For a pair b,b′ with r(b)=r(b′), exactly one L_n(b,b′) holds. The profiles t(w_0(b,b′)),…,t(w_{n−1}(b,b′)) must be pairwise distinct; their set is F(b,b′)⊆S. (F is empty when n=0.) Values of the w_k with k≥n are unconstrained. For a pair of different r-values no L_n holds, and all w_k values are unconstrained.

Require the following equations for b,b′ with the same r-value, for any x∈X:

    |F(b,b′)| mod 2 = q(b) ⊕ q(b′),
    e(b,x) ⊕ e(b′,x) = 1_{t(x)∈F(b,b′)}.

Here ⊕ denotes addition modulo two. Require also, for any triple with the same r-value,

    F(b,b″) = F(b,b′) △ F(b′,b″),

including F(b,b)=∅; △ denotes symmetric difference. No equations link pairs or triples with different r-values. These are semantic conditions on finite witnesses and recorded σ-bit profiles, not a claim of an infinitary axiomatization of arbitrary S. The vocabulary has cardinality σ, regardless of |S|. All four sorts may be empty except the total model is nonempty, and if B is nonempty, totality of w_k requires C nonempty. Such empty sorts can equivalently be implemented by disjoint unary sorts and functional graphs on the typed domains in standard one-sorted AECs.

Let K_S be this class and let M≺_K N mean that M is a full typed language substructure of N and both are models in K_S.

### AEC axioms

The class is closed under isomorphism. The strong relation is a partial order, extends ordinary substructure, and is coherent: if M₀⊆M₁≺_K M₂ and M₀≺_K M₂, then M₀ is already a full substructure of M₁, and M₀,M₁ are both members of the class.

For an increasing directed union, projections, unary predicates (including all σ bits), pair labels and functions are inherited without change. Each profile is already fixed at the stage containing its element and stays in S. A j in the union has a reference in a stage containing j. A pair of references is contained in a common stage, where L_n and all its finite witness profiles are already fixed. Thus the distinctness, parity and all cocycle equations follow at stages containing the finitely many indicated references. An incidence equation at x follows in a stage containing the two references and x. These are assertions about entire immutable profiles, even though σ may be infinite: no simultaneous selection of σ stages is needed. Hence the union is a member of K_S, contains each stage as a strong submodel, and is a strong submodel of any common strong upper bound, by the ordinary substructure union argument. Directed unions of embeddings reduce to inclusions up to isomorphism.

For Löwenheim–Skolem, start with X₀⊆|N| in a member N. If empty, first retain one element. Close under r and all countably many finitary functions w_k, and for each j in the retained J-sort choose and retain one b with r(b)=j. Iterate this construction finitely/at most countably often; the resulting set has cardinality at most |X₀|+ℵ₀ (in particular ≤|X₀|+σ). Its full induced structure is a model: onto r holds by construction, all required witnesses are retained by function closure, and each remaining condition is inherited from N. Profiles preserve their original σ bits because all unary predicates are interpreted by restriction. Hence LS≤σ. The standard AEC convention LS≥|vocabulary|+ℵ₀ gives LS=σ. In particular the allowed profile set S does not enlarge the Löwenheim–Skolem number.

### Amalgamation

Let M₀≺_K M₁,M₂. By taking copies make all four sorts intersect precisely in the corresponding sorts of M₀, and form their literal unions in an amalgam N. Unary profile predicates, r, and the unary parity predicate retain their old values. For every j of the union choose an anchor b_j∈B with r(b_j)=j. If j is common to both sides choose the anchor in M₀, using onto r there; otherwise choose it in the unique side containing j. Each b with r(b)=j therefore lies in an old structure containing its anchor. Define

    D_b = F(b,b_j)

in that structure. If b is shared, the definition is independent of the side, since the anchor lies in the common structure and all recorded pair data agree. We have D_{b_j}=∅, and the old cocycle gives F(b,b′)=D_b△D_{b′} for all same-j pairs in each old side.

For every j and x in N, define e(b_j,x) by its old value if some side contains both, and otherwise 0. If both sides contain them, the old values agree. Define for every b with r(b)=j

    e(b,x)=e(b_j,x)⊕1_{t(x)∈D_b}.

This extends all old incidence values by their respective incidence equations. No unintended identification of old elements has been made, and equal profiles of distinct C- or X-elements do not identify them.

For every same-j pair define the required finite profile set to be D_b△D_{b′}. If both b,b′ belong to an old side, keep all its L_n-labels and w_k values; their finite profile set is exactly the prescribed one by the old cocycle. If both sides prescribe a value, it already agrees in M₀. For a genuinely new pair choose an enumeration without repetition of D_b△D_{b′}, record its length n, and choose for its first n entries any representatives in C from the union. Every needed profile belongs to D_b or D_{b′} and is represented in the corresponding old finite witness list. For k≥n choose any fixed C-element of the union. If B is nonempty such a default exists because each old structure containing a reference has total w_k and hence a nonempty C-sort. For new pairs with different r-values leave all L_n false and use the same default; if B is empty there are no function inputs. These choices define every relation and function on the typed domain, while preserving all old atomic predicates, their complements, and function values.

The cocycle is automatic from symmetric difference; diagonal sets are empty. The parity identity follows from the parity of D_b and D_{b′}, both relative to q(b_j). The incidence identity follows by cancelling the anchor incidence. All remaining axioms hold, including onto and the bit profile restriction. This is an amalgam by literal full-substructure embeddings. Hence K_S has amalgamation.

## 2. The two types and failure of (<κ,κ)-tameness

Make a base M whose only nonempty sort is X with one point x_s for each s∈S, of profile s. Thus |M|=κ. In particular no reference exists in M, the typed-domain witness functions have empty input, and an empty C-sort is legitimate. Make M₀′ and M₁′ by extending this base with a J-element j_ℓ and exactly one B-reference b_ℓ, with r(b_ℓ)=j_ℓ and q(b_ℓ)=ℓ, for ℓ=0,1. Include one C-element of profile v₀ as default; set F(b_ℓ,b_ℓ)=∅ by L₀, all w_k(b_ℓ,b_ℓ) equal to that default, and set e(b_ℓ,x)=0 for every x in the base. Both structures belong to K_S. Let p_ℓ be the Galois 1-type of j_ℓ over M.

**Local equality.** Let M′≺_K M have size <κ or let A⊆M be any subset of that size. Choose η∈S absent among the profiles of its points. Amalgamate the entire endpoint models over the designated small part (this also works over a set): retain two separate copies of the remaining X-elements, identify the designated shared X-elements and identify j₀,j₁, while keeping the two distinct references and the two old C-defaults distinct. Add a C-element with profile η. In their common J-fiber prescribe the two cross ordered pairs to have F={η}, with L₁ and w₀ the new representative; preserve both old diagonal labels and defaults and use a default for all unused cross values. Put the old reference's incidence on its own X-copy equal to 0, and define the other reference's incidence there to equal 1 precisely at the profile η. On shared points there is no conflict, as their profiles are not η. The new cocycle and parity axioms hold (the two cross sets are the same singleton; the diagonal sets are empty), and the incidence equations hold by construction. Both endpoints embed as full substructures of this model, identifying their J-elements over the prescribed small part. Thus p₀ and p₁ agree on every <κ submodel, and even on every <κ subset of the base.

**Global inequality.** Suppose p₀=p₁. By AP, equality of Galois types has a direct amalgam witness (transitivity of direct atomic equality follows by amalgamating two adjacent witnesses over the common intermediate domain). Identify the entire base M and the two J-elements in such a witness. Their reference images need not be identified — indeed their opposite unary parity predicates make them distinct — but they have the same r-value. Therefore F(b₀,b₁) is finite of odd cardinality. At every common x_s the two incidences are both 0 because the endpoint embeddings preserve E. The incidence equation says s∉F(b₀,b₁) for every s∈S. As F(b₀,b₁)⊆S by design, it is empty, contradiction. Hence p₀≠p₁ and the claimed tameness failure holds.

Even without AP or its use in the type definition the parity argument would obstruct a finite chain of atomic type equivalences: choose one reference from each successive distinguished J-fiber; the symmetric difference of the finite witness profile sets along the chain then has odd parity but cancels at every x_s because the endpoint incidences agree. This explains why the obstruction is robust under the usual general definition of Galois equality.

## 3. Singular-cardinal obstruction in the quasi-essential class

We use Part II, §2 of the companion manuscript, specifically the variable-basis amalgamating torsor construction. Its precise extraction principle is as follows. At an uncountable cardinal κ, take a domain D₀, a family ℱ of functions on D₀ with bounded ranges in κ that is finitely directed by refinement (f≤f′ means that f factors through f′), and a nonempty family of tests C_t⊆D₀, t∈T. Choose for each f an ordinal 0<α_f<κ containing its range. The construction gives an AP AEC quasi-essentially below κ and a base with I=ℱ×T, together with its named generator fibers of size ≤κ, and two types p,q over this base. For any family of base indices whose tests have a common witness, their submodel carries equal restrictions of the two types; for any subset of the base universe, take its I-indices and the I-projections of its C-generators. A common witness for their tests likewise suffices for equality on that subset, with no requirement that base closure preserve small cardinality. Global equality, by the uniform finite reference-word bound and the maximal-support selector argument (Part I §§3–4), produces a choice a_f∈ran(f) for every f such that

    a_f∈f[C_t] for all t∈T,
    if f≤f′, then a_f=e_{f,f′}(a_f′),

where e_{f,f′}:ran(f′)→ran(f) is the refinement map. The base consists solely of I and its C-fibers and has size κ when |I|=κ. This principle is already proved in the companion manuscript; the new point is a family of only cf(κ) partitions giving a contradiction at the exact size κ.

Let κ be singular, μ=cf(κ), and choose an increasing cofinal sequence (κ_i:i<μ) of infinite cardinals below κ. Put D₀=P_κ(κ), T=[κ]^{<ω}, and C_t={d∈D₀:t⊆d}. Define

    f_i(d)=min(κ_i\d), if κ_i⊄d,
           κ_i,         if κ_i⊆d;
    g(d)=min{i<μ:κ_i⊄d}.

The minimum defining g exists, since containing all κ_i would force d=κ, contrary to |d|<κ. Each f_i has range bounded by κ_i+1<κ, and g has range bounded by μ<κ. Close the family {f_i:i<μ}∪{g} under finite simultaneous refinement by injectively coding tuples of values into bounded ordinals below κ; the finite product of any finite collection of cardinals below the infinite limit cardinal κ still has cardinality <κ. Equivalently take one coded function for each nonempty finite subset of the generators, retaining the original singleton functions. The resulting family ℱ is finitely directed, with |ℱ|≤μ. Since it is nonempty and |T|=κ, its test base I has cardinality κ.

Every <κ-sized collection of its test indices has a common witness: the union d of the indicated finite sets t has cardinality <κ (the union of any fixed infinite number θ<κ of finite sets has size ≤θ·ω<κ; a finite collection is also finite). No regularity of κ is needed. The two types p,q in the variable-basis AP AEC therefore have equal restrictions over each small model and each small subset of the base. Here the variable generator fibers increase the total base size to at most κ·κ=κ, not beyond κ.

Suppose p=q globally, and apply the extraction principle. For every i<μ, if a_{f_i}=α<κ_i, then the fiber f_i⁻¹[{α}] is disjoint from C_{ {α} }, since by definition f_i(d)=α implies α∉d. This contradicts a_{f_i}∈f_i[C_{ {α} }]. Therefore a_{f_i}=κ_i for every i. On the other hand a_g=i for some i<μ. Let h refine both g and f_i. Coherence says the chosen h-fiber lies in g⁻¹[{i}]∩f_i⁻¹[{κ_i}], but the latter intersection is empty: g(d)=i implies κ_i⊄d, whereas f_i(d)=κ_i implies κ_i⊆d. Since a_h∈ran(h), this is impossible. Thus the two types are distinct, establishing the claimed universal quasi-essential tameness obstruction at every singular κ, including cofinality ω.

## 4. Consequences for the remaining open arithmetic assumption

For regular uncountable κ, universal (<κ,κ)-tameness for AP AECs with all LS numbers <κ implies 2^σ<κ for every infinite σ<κ, by §§1–2. Thus κ is regular strong limit. For every θ<κ each function θ→κ is bounded in κ by regularity, and for every infinite β,θ<κ we have β^θ≤2^(β·θ)<κ. Hence κ^θ≤κ·sup_{β<κ}β^θ≤κ, giving κ^{<κ}=κ (with the finite exponents interpreted directly). For any infinite σ<κ choose the fixed-LS weak-compactness implication in Part I Theorem item 4 and Part II §2: its only remaining arithmetic hypothesis is κ^σ=κ, now proved from the universal tameness assumption itself. It yields σ⁺-weak compactness. Varying σ gives the almost weak compactness conclusion of BU Corollary 4.10(1) with no arithmetic assumption. For the ordinary smaller-LS class the reverse is the filter Łoś argument cited in BU remark (2) after Theorem 4.13: choose the required completeness above LS(K), and use a weak-compactness filter measuring the κ-sized field coding the witnessing diagram. We do not need to extend that converse to larger syntactic classes.

For universal tameness of quasi-essentially-below-κ AP AECs, §3 first forces regularity. The arithmetic-obstruction AECs of §§1–2, having LS=σ<κ, belong to the quasi-essential class directly by the first disjunct of BU Definition 4.11. They force the strong-limit condition as before. Consequently κ^{<κ}=κ, and the companion manuscript's strengthened Theorem 4.12 implication (Part I item 4 and Part II §2, also valid with set-based tameness) yields κ weakly compact. This establishes item 3 with neither auxiliary arithmetic nor regularity hypotheses, in the forward direction exactly asked for by the original paper.

The original problem is [Boney–Unger, arXiv:1509.01191v3, §4, pp. 11–13](https://arxiv.org/pdf/1509.01191v3#page=11). Their fixed-LS theorem imposed σ^ω=σ and κ^σ=κ, and their all-LS / quasi-essential implications imposed κ^{<κ}=κ with the countable-power conditions. The companion manuscript eliminates the countable-power conditions, whereas the two constructions above show that the remaining full base-size arithmetic in the all-LS and quasi-essential forward statements is automatic (at regular κ in the all-LS case). The exact fixed-LS implication without κ^σ=κ when 2^σ<κ remains open here. We also do not resolve the distinct categorical presentability-size gap discussed by [Boney–Lieberman, arXiv:1902.10212, §5](https://arxiv.org/pdf/1902.10212#page=13), nor claim the unrestricted quasi-essential converse. This is a genuine additional result, rather than a second copy of the companion theorem.

**v1.3 内部暂评**：K=4.5，A=4.3，I=4.4，D=4.2，T=4.3，S=4.34。新增 AP 下的基数算术障碍和任意共尾数的 quasi-essential 小基底障碍，在剩余全体 LS 弱紧致分支闭合前提；固定 LS 与范畴论额外假设仍未全解。此为上一 4.42 成果的实质加强，不重复计算为完全独立贡献。纸稿待同行审阅。
