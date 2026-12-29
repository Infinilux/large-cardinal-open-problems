# Removing the proper-class-inaccessibles hypothesis

**Supplement to the answer to Usuba Question 3.12** ([arXiv:2209.12144v5, p. 10](https://arxiv.org/pdf/2209.12144v5#page=10)). This refinement concerns the preservation theorem in the companion proof, not an additional open-problem count.

**Theorem.** In any ZFC universe V, if κ=ω₁ is generically extendible in Usuba's sense, then every subcomplete forcing preserves its generic extendibility. No assumption about inaccessible cardinals is needed.

The following modifies the companion paper in three places: the full coded source uses regular, rather than inaccessible, cardinals; a hereditary-size model replaces the outer rank-segment universe for invoking subcompleteness; and an explicit set hierarchy of names guarantees the exact rank targets of the lifted embedding.

## 1. Full coded models with regular bounds

The companion Lemma 1 remains valid when τ and δ are regular uncountable cardinals chosen sufficiently large, without any inaccessible-cardinal hypothesis. The elementary-hull proofs of both identities
\[
 L_\tau[B]=H_\tau^{L[B]},\qquad
 L_\delta(M)=H_\delta^{L[B]}
\]
use only: B is a bounded set of ordinals below τ; τ is a regular cardinal of V (hence also of L[B]); |M|=τ and δ>τ is regular; and the hulls are chosen of size less than the corresponding regular bound. The relative hierarchy has stages of size <τ, respectively <δ, by the standard Def size estimate. Once again L(M)=L[B] because B∈M∈L[B], so M is regular inside the second displayed model. This proves fullness. For every prescribed ground set, including its transitive closure, one may arrange that it belongs to M by coding it along with a sufficient rank segment into B and then taking τ large enough. All fullness witnesses are absolute to generic extensions as in the companion proof.

## 2. Exact hierarchy of forcing names

Let P be a poset. For each ordinal ξ define sets of P-names by
\[
 T_0(P)=\varnothing,\qquad
 T_{\xi+1}(P)=\mathcal P(T_\xi(P)\times P),\qquad
 T_\lambda(P)=\bigcup_{\xi<\lambda}T_\xi(P)\quad(\lambda\text{ limit}).
\]
Here the usual names are sets of pairs (σ,p), and the displayed recursion is performed in the ground universe.

For any generic filter g⊆P and any ordinal ξ, the set of values of the names in T_ξ(P) is exactly V_ξ^{V[g]}. Proof is by induction. At successor stages one inclusion is immediate. Given x⊆V_ξ^{V[g]}, choose an ordinary P-name \dot x with value x and define the ground name
\[
 \{(\sigma,p)\in T_\xi(P)\times P:
              p\Vdash\sigma\in\dot x\}.
\]
Every member of x is the value of some σ∈T_ξ(P) by induction, and the truth lemma supplies a condition p∈g deciding this membership. Conversely every value selected by the displayed name belongs to x. Thus the displayed name has value x and lies in T_{ξ+1}(P). The limit step is immediate. This proves the identity.

Consequently, suppose M⊆V is transitive, models ZFC⁻, contains P and the entire sequence ⟨T_ξ(P):ξ≤a⟩, and g is V-generic. All the names in this sequence belong to M by transitivity. Recursive evaluation of the names and Replacement over the full sequence produce in M[g] the sequence of their valuation sets, which by the preceding identity is exactly ⟨V_ξ^{V[g]}:ξ≤a⟩. Its recursion is also the internal rank recursion in M[g]: at successor steps every ambient subset appearing in the displayed next level is present in M[g], and every internal subset is an ambient subset; limits are unions. In particular the entire sequence witnesses the existence and correctness of M[g]'s internal V_a even though M[g] is only assumed to satisfy ZFC without Power Set. No closure of a or limitation on its cofinality is needed.

## 3. Modified preservation argument

Suppose P is subcomplete, θ verifies its subcompleteness, p∈P, and a>κ is an arbitrary ordinal. We seek one V-generic filter containing p for which generic a-extendibility persists; the forcing-theorem argument of the companion paper then proves universal preservation.

Take M=L_τ[B] as in §1, containing a sufficiently large V-rank segment to include all dense sets of P and H_θ, as well as the complete sequence \vec T=(T_ξ(P):ξ≤a). Include the sequence itself in M. Choose a regular cardinal γ>τ,δ,θ large enough that the complete fullness witness, a bijection of τ with M, M itself, the hierarchy \vec T, and every other fixed set parameter all belong to H_γ^V. We may assume |P|<γ.

**Locality of the verifier.** H_γ^V satisfies that θ verifies subcompleteness of P. The argument is precisely the locality observation from the companion paper, with hereditary sizes instead of ranks. A proposed internal test is an actual test (H_θ correct, fullness witness and set satisfaction absolute). The condition supplied by genuine subcompleteness belongs to P. For the forcing conclusion use the standard identity
\[
 H_\gamma^V[g]=H_\gamma^{V[g]}
\]
for a regular γ and a forcing of size <γ. This identity follows from the fact that any set in the extension of hereditary size <γ can be given a name of hereditary size <γ: use a name of a well-founded extensional relation on some ordinal η<γ coding its transitive closure, and nice names for the relation; regularity and |P|<γ bound the names' hereditary sizes. The Mostowski collapse then belongs to the left-hand transitive model by recursion. The converse follows by evaluating a name with hereditary size <γ. For any test's countable source and target sets in H_γ, every candidate revised embedding and its subsidiary Skolem-hull requirements are about sets of hereditary size <γ, both before and after forcing. In particular the density cardinal δ(P) is computed correctly because P and every individual subset of P are in H_γ; the hulls are determined by satisfaction in the fixed set structure. Thus the required forcing assertion agrees with the one calculated inside H_γ.

Choose a domain rank ν much larger than γ+ω and the ranks of all fixed objects, so that V_ν contains H_γ and the relevant set constructions. Generic extendibility provides a set-forcing extension W=V[h] and an elementary map j:V_ν^V→V_β^W with critical point κ and j(κ)>ν. Using restriction to the definable hereditary-size substructure, the outer model for applying subcompleteness is now
\[
 Z=j(H_\gamma^V)=H_{j(\gamma)}^W,
\]
and j↾H_γ^V is elementary into Z. The equality follows because the full rank V_β^W contains all sets and witnessing enumerations needed to evaluate H_{j(γ)} correctly; j(γ)+ω<β since γ+ω∈V_ν. It also proves that j(γ) is regular in W. These hereditary-size models satisfy ZFC⁻, with Collection. By the preceding locality observation and elementarity, Z asserts that j(θ) verifies subcompleteness of j(P).

As in the companion proof let N=j(M)=L_{j(τ)}[j(B)] and σ=j↾M. Both N and σ belong to Z. To see membership of σ, note that M is countable in W: its ground cardinality was τ<ν<j(κ)=ω₁^W, the last equality because the whole target rank has the actual countable ordinals. N∈H_{j(γ)}^W by elementarity, and the transitive closure of σ is contained in the union of the transitive closures of M,N and their small product. It has size <j(γ). Every fixed fullness witness for M, its hierarchy, and its ground enumeration also belongs to Z, since its hereditary size in V is below γ<j(κ) and hence is countable in W. Fullness is absolute here as in the companion proof; countability of M is seen in Z because M is transitive. Z also correctly sees H_{j(θ)}^W⊆N and the relativized constructible form of N. The required parameters are in σ's range.

Inside Z choose an M-generic g⊆P containing p; it is genuinely V-generic since every dense set of P from V was included in M. Then in Z invoke its assertion of subcompleteness to find a condition q∈j(P) forcing a modified elementary embedding σ':M→N, fixing the prescribed images of θ,P and the tuple (κ,a), with σ'“g⊆G'. Choose G' W-generic containing q, which is also Z-generic. The canonical lift is an elementary map
\[
 \widehat \sigma:M[g]\longrightarrow N[G']
\]
in W[G']. As before, W[G'] is a set-forcing extension of V[g] by the intermediate model theorem. The critical point of the lift is κ and its image is the prescribed j(κ)>ν>a.

All the names in \vec T and their sequence are in the original M. By elementarity of the original full-rank map j, the sequence j(\vec T) is exactly the actual j(P)-name hierarchy up to j(a) computed in W. To explain the absoluteness in this assertion, each recursion step uses only the full power set of the fixed preceding set of names times j(P), all of whose subsets are in V_β^W: the ranks of the sequence, its members, and the products in the verification are strictly below β with finite margin, because their originals and these basic constructions lie in V_ν. Limits use actual unions. Transitivity gives absoluteness of the recursive definition to W. Consequently N contains the actual T_{j(a)}(j(P)), and §2 identifies the internal rank sets
\[
 (V_a)^{M[g]}=V_a^{V[g]},\qquad
 (V_{j(a)})^{N[G']}=V_{j(a)}^{W[G']}.
\]
The modified embedding and its lift send a to j(a) by the retained parameter clause, so restriction gives
\[
 V_a^{V[g]}\longrightarrow V_{j(a)}^{W[G']}
\]
elementary with critical point κ and image above a. This is exactly the embedding required by generic a-extendibility, in a set-forcing extension of V[g]. Since p and a were arbitrary, the forcing-theorem contradiction argument proves the stated preservation theorem for all subcomplete P. ∎

No new generic large-cardinal hypothesis, beyond generic extendibility of ω₁, is used. In particular this proof strengthens the preservation step of the original Q3.12 argument; it does not alter the two-virtually-extendible-cardinal consistency hypothesis of that application.

## 4. Further strengthening: subproper forcing

The same argument actually applies to every **subproper** forcing P. This class contains both proper and subcomplete forcing notions and preserves ω₁. Use Minden, *On Subcomplete Forcing*, Definition 2.1.3 (printed pp. 26–27), in place of Definition 2.2.2. The downward locality of the verifier follows by exactly the same hereditary-size argument: the new clause that the pullback of the generic filter is M-generic is quantified over the fixed dense sets in M.

For p∈P include the additional parameter p in the fixed tuple s=(κ,a,p). Inside Z use the subproperness of j(P) to get q≤σ(p) forcing a modified σ':M→N with the same images of all parameters and with
\[
 g=(\sigma')^{-1}“G'\subseteq P
\]
an M-generic filter. Here G' is taken W-generic over j(P) containing q. This g now belongs to W[G'], rather than necessarily to W. It contains p because σ'(p)=σ(p)≥q, and is V-generic because M contains every V-dense subset of P. By construction σ'“g⊆G', so the same lift, rank-name identity, and intermediate-model argument apply without further change. Since subproper forcing preserves ω₁ (Minden, Theorem 2.1.4), κ retains that identification. Thus a generically extendible ω₁ is indestructible by **every subproper forcing**, with no preparation and no proper-class-inaccessibles assumption.

Independent mathematical audit: the regular full model construction, hereditary-size forcing locality, evaluation of the complete name hierarchy, and Minden's subproper pullback clause were checked. This is a strengthening of Q3.12's preservation theorem and not a separate original-question count.
