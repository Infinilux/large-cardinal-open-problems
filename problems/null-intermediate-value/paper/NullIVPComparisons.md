# Null intermediate values: incomparability and a Sierpiński-set characterization

**Source.** SoG, [Study of the class of functions satisfying null-IVP](https://mathoverflow.net/questions/427536/study-of-the-class-of-functions-satisfying-null-ivp), MathOverflow 427536, 30 July 2022.

**Status.** Answers to source questions 2, 3 and the substantive interpretation of question 4 (comparison within Baire class 1). In ZFC the null and Cantor intermediate-value properties are incomparable, and null intermediate values do not imply the Darboux property. The reverse Darboux implication, even for continuous maps, is equivalent to the nonexistence of an uncountable Sierpiński set. Consequently the equality between the two properties within Baire class 1 is independent of ZFC, relative to the usual consistency hypotheses for CH and \(\mathrm{MA}+\neg\mathrm{CH}\). The relevant classical Baire-one/Young property is acknowledged separately. The source does not specify a definition of the point-local property in questions 1 and 5; we give one natural local interpretation in the last section.

## 1. Definitions

Write \(\mathcal N_u\) for all uncountable subsets of \(\mathbb R\) of Lebesgue outer measure zero. As in the source, a function \(f:\mathbb R\to\mathbb R\) has **NIVP** if whenever \(p<q\), \(f(p)\ne f(q)\), and \(N\in\mathcal N_u\) lies strictly between \(f(p)\) and \(f(q)\), there is \(N_1\in\mathcal N_u\) contained in \((p,q)\) such that \(f[N_1]\subseteq N\). Equality or injectivity of the image is not required.

A Darboux function has the ordinary intermediate-value property. The source also considers the **CIVP**, with the sets \(N,N_1\) required to be Cantor sets. We distinguish two possible conventions:
- the usual CIVP in the literature, with arbitrary target Cantor sets and Cantor preimage witnesses;
- the restriction to *null* Cantor sets on both sides, as one could read the final line of the source since NIVP deals with null sets.

Here a Cantor set is a subset of \(\mathbb R\) homeomorphic to \(2^\omega\), hence nonempty, compact, perfect and nowhere dense. The counterexamples in Section 2 work for **either** convention: positive CIVP witnesses are always null Cantor sets, for arbitrary target Cantor sets, and the negative examples fail even on null Cantor targets. The standard CIVP definition and its stronger version involving continuity of the restriction are discussed by Gibson and Natkaniec, [Darboux-Like Functions: Old Problems and New Results](https://projecteuclid.org/journals/real-analysis-exchange/volume-24/issue-2/Darboux-Like-Functions-Old-Problems-and-New-Results/rae/1285689130.full), *Real Analysis Exchange* 24(2), 1998/99. The positive examples for CIVP here even have constant restriction on the witness Cantor set.

## 2. ZFC comparisons by explicit construction

**Lemma 1 (rich null Cantor fibres).** For any \(Y\subseteq\mathbb R\) of cardinality \(\mathfrak c\), there exists a function \(f:\mathbb R\to Y\) such that for every \(y\in Y\) and every nonempty open interval \(I\), \(I\cap f^{-1}(\{y\})\) contains a null Cantor set.

**Proof.** Enumerate the countable basis of bounded rational-endpoint open intervals as \(I_0,I_1,\dots\). Recursively choose null Cantor sets \(K_i\subseteq I_i\), pairwise disjoint. At step \(i\), the finite union of earlier \(K_j\)'s is closed nowhere dense and hence leaves a nonempty open subinterval of \(I_i\); a scaled ternary Cantor set fits there.

Fix a homeomorphism \(h_i:2^\omega\times2^\omega\to K_i\) for every \(i\), using the standard identification of the Cantor space with its square, and fix a surjection \(g:2^\omega\to Y\). Set
\[
       f(h_i(u,v))=g(u)
       \quad(u,v\in2^\omega)
\]
and set \(f(x)=y_0\in Y\) for all points outside \(\bigcup_i K_i\). The definitions agree because the \(K_i\)'s are disjoint. For an interval \(I\) choose \(I_i\subseteq I\), and for \(y\in Y\) choose \(u\) with \(g(u)=y\). The compact Cantor set \(h_i(\{u\}\times2^\omega)\subseteq K_i\subseteq I\) is null and has constant image \(y\). \(\square\)

**Theorem 1.** NIVP does not imply the Darboux property in ZFC.

**Proof.** Use Lemma 1 with \(Y=\mathbb R\setminus\{0\}\). Every uncountable target null set \(N\) intersects \(Y\), so choose \(y\in N\cap Y\); Lemma 1 supplies even a null Cantor witness in the input interval. Thus \(f\) has NIVP. It is not Darboux, since it takes both negative and positive values but never zero. \(\square\)

**Theorem 2.** CIVP does not imply NIVP, even if CIVP is strengthened by requiring null Cantor preimage witnesses for all target Cantor sets.

**Proof.** Fix a null Cantor set \(K\subseteq\mathbb R\), and a relative Bernstein subset \(S\subseteq K\), meaning that both \(S\) and \(K\setminus S\) meet every nonempty perfect subset of \(K\). In particular, \(|S|=\mathfrak c\) and \(S\) contains no perfect subset. Such a subset is constructed in ZFC by enumerating the at most \(\mathfrak c\) nonempty perfect subsets of \(K\), choosing two previously unused points in each, and assigning one of the two choices to each side. There are \(\mathfrak c\) perfect subsets, and each has cardinality \(\mathfrak c\); the enumeration can use \(\mathfrak c\) stages so both sides have cardinality \(\mathfrak c\).

Put \(Y=\mathbb R\setminus S\) and use Lemma 1. Every nonempty Cantor set meets \(Y\): if it did not, it would be a perfect subset of \(S\). Therefore for a Cantor target \(N\) between two endpoint values, choose \(y\in N\cap Y\), and use the null Cantor fibre witness given by Lemma 1 in the interval between the endpoints. This proves CIVP in the stronger indicated sense.

On the other hand, choose \(p<q\) with \(f(p)<\min K\) and \(f(q)>\max K\), using the rich fibres in two ordered open intervals and values outside \(K\). The uncountable null set \(S\) is a target strictly between the endpoint values, but \(f^{-1}(S)=\varnothing\). This violates NIVP. \(\square\)

**Theorem 3.** NIVP does not imply CIVP in ZFC, even in the version testing only null Cantor targets.

**Proof.** Use the pairwise disjoint null Cantor sets \(K_i\) from Lemma 1. Choose a fixed null Cantor target \(C\subseteq\mathbb R\). In each \(K_i\) choose a relative Bernstein partition
\[
       K_i=T_i\sqcup W_i,
\]
in which both parts have cardinality \(\mathfrak c\) and neither contains a nonempty perfect set. Partition each \(T_i\) into \(\mathfrak c\) subsets of cardinality \(\mathfrak c\), one for each point of \(C\), and each \(W_i\) similarly with labels \(\mathbb R\setminus C\). This is possible since \(\mathfrak c\cdot\mathfrak c=\mathfrak c\). Define \(f\) to be constant with the indicated label on each part, and assign all points outside the \(K_i\)'s one fixed value outside \(C\).

For every real value \(y\) and every nonempty open interval \(I\), some \(K_i\subseteq I\) meets \(f^{-1}(\{y\})\) in a set of cardinality \(\mathfrak c\) and outer measure zero. This proves NIVP: for any allowed \(N\), choose any \(y\in N\), then use that fibre subset.

However,
\[
       f^{-1}(C)=\bigcup_{i\in\omega}T_i
\]
contains no nonempty perfect subset. Otherwise a nonempty perfect set \(P\) contained in this union would be a Baire space, covered by the relatively closed sets \(P\cap K_i\). By the Baire category theorem one \(P\cap K_i\) has nonempty relative interior in \(P\). A nonempty relatively open part of a nonempty perfect subset of the real line contains a Cantor set, for example by the standard nested disjoint-interval construction. Since the \(K_i\)'s are disjoint, \(P\cap K_i\subseteq T_i\), contradicting the Bernstein property of \(T_i\).

Choose endpoint values straddling \(C\), again using the rich fibres in two ordered intervals. There is no Cantor set anywhere in \(f^{-1}(C)\), and in particular none between those endpoints. CIVP fails. \(\square\)

Theorems 2 and 3 prove that the two indicated intermediate-value properties are genuinely incomparable, rather than one being an immediate special case of the other. The Cantor-fibre constructions concern arbitrary functions; they do not assert Borel or Baire-one regularity.

## 3. The reverse Darboux implication is equivalent to a set-theoretic principle

Call a set \(S\subseteq\mathbb R\) an **uncountable Sierpiński set** in this note if it is uncountable and every Lebesgue-null set intersects \(S\) in a countable set. We do not require \(|S|=\mathfrak c\); if a convention reserves the term for cardinality \(\mathfrak c\), read this as the corresponding weak version. Equivalently, \(S\) is an uncountable set having no uncountable null subset.

**Theorem 4.** The following statements are equivalent (over ZFC):
1. There is no uncountable Sierpiński set in the sense just defined.
2. Every Darboux function has NIVP.
3. Every continuous function has NIVP.
4. Every increasing \(1\)-Lipschitz homeomorphism \(\mathbb R\to\mathbb R\) has NIVP.

**Proof.** If (1) holds, fix a Darboux function \(f\), endpoints \(p<q\), and an uncountable null target set \(N\) lying strictly between their unequal values. For each \(y\in N\), choose \(x_y\in(p,q)\) with \(f(x_y)=y\). The \(x_y\)'s for different \(y\)'s are distinct. The uncountable set \(S=\{x_y:y\in N\}\) therefore has an uncountable null subset \(N_1\), by (1). This \(N_1\) is a valid NIVP witness. This proves (1) implies (2); the implications to (3) and (4) are immediate.

Suppose conversely there is an uncountable Sierpiński set \(S\). We construct the required increasing \(1\)-Lipschitz homeomorphism failing NIVP.

First there is a compact nowhere-dense set \(K\subseteq\mathbb R\) with \(S\cap K\) uncountable. To see this, take open dense sets \(O_n\subseteq\mathbb R\) with Lebesgue measure less than \(2^{-n}\), by taking sufficiently short intervals around every rational. Then \(G=\bigcap_n O_n\) is a dense null \(G_\delta\). The set \(S\cap G\) is countable, so the uncountable remainder of \(S\) is covered by the countably many compact nowhere-dense sets
\[
       (\mathbb R\setminus O_n)\cap[-m,m]
       \qquad(n,m\in\omega).
\]
One of these is the desired \(K\).

Define, using oriented integration for negative \(x\),
\[
       h(x)=\int_0^x \mathbf 1_{\mathbb R\setminus K}(t)\,dt.
\]
The integral gives a \(1\)-Lipschitz continuous function. Every nondegenerate interval contains a nonempty open subinterval disjoint from the nowhere-dense closed set \(K\), so \(h\) is strictly increasing. Since \(K\) is bounded, \(h\) has slope one outside a bounded interval and its range is all of \(\mathbb R\). Thus \(h\) is an increasing homeomorphism.

Moreover, \(h(K)\) is null. Choose \(a<\min K\le\max K<b\). By definition
\[
       h(b)-h(a)=\lambda([a,b]\setminus K).
\]
On every complementary interval of \(K\) inside \([a,b]\), \(h\) acts as a translation, preserving its length. These intervals are disjoint, and their images fill \([h(a),h(b)]\setminus h(K)\) (up to endpoints). The sum of their lengths is the whole length \(h(b)-h(a)\). As \(h(K)\) is compact, it has Lebesgue measure zero.

Now take the allowed target
\[
       N=h(S\cap K)\subseteq(h(a),h(b)).
\]
It is uncountable and null. Its preimage under the injective function \(h\) is exactly \(S\cap K\), which contains no uncountable null subset. Hence \(h\) has no NIVP witness for endpoints \(a,b\) and target \(N\). This disproves (4), completing the equivalence. \(\square\)

**Consistency consequences.** Under CH there is an uncountable Sierpiński set: enumerate the Borel null sets as \(\{B_\alpha:\alpha<\omega_1\}\) (including repetitions if necessary), and recursively choose distinct reals \(s_\alpha\) outside all \(B_\beta\) for \(\beta\le\alpha\). At each stage this excludes a countable union of null sets plus the countably many previous points. Then any null set is contained in a Borel null \(B_\beta\), so intersects the constructed set in at most countably many points.

Conversely, \(\operatorname{non}(\mathcal N)>\aleph_1\), meaning every set of reals of cardinality \(\aleph_1\) is null, excludes uncountable Sierpiński sets: any uncountable candidate contains an \(\aleph_1\)-sized null subset. In particular \(\mathrm{MA}+\neg\mathrm{CH}\) implies this inequality by the standard Martin's axiom result on null sets of cardinality less than the continuum; see T. Bartoszyński and H. Judah, *Set Theory: On the Structure of the Real Line*, 1995, for the relevant cardinal characteristic facts. Theorem 4 therefore identifies the exact set-theoretic obstruction to the Darboux-to-NIVP implication, and exhibits independence with the usual relative consistency provisos.

## 4. Baire class one: the forward implication

**Lemma 2.** If a Baire class one function \(f:\mathbb R\to\mathbb R\) has NIVP, it is Darboux.

**Proof.** NIVP implies the following weaker property: whenever \(p<q\) and \(f(p)\ne f(q)\), every nonempty open subinterval strictly between \(f(p)\) and \(f(q)\) contains some value of \(f\) at a point of \((p,q)\). Indeed, that subinterval contains an uncountable null Cantor set, to which NIVP applies.

Suppose that \(f\) is not Darboux. There are \(a<b\) and \(c\) strictly between \(f(a)\) and \(f(b)\) such that \(f\) never equals \(c\) on \([a,b]\). Let
\[
 A=\{x\in[a,b]:f(x)<c\},\qquad B=\{x\in[a,b]:f(x)>c\}.
\]
These partition \([a,b]\) into two nonempty sets. Taking closures relative to \([a,b]\), the set \(K=\overline A\cap\overline B\) is nonempty and compact, by the connectedness of \([a,b]\).

The restriction \(f|_K\) is itself Baire one. By the Baire category theorem for pointwise limits of continuous real functions on a nonempty compact metric space, it has a point of continuity \(x\in K\). Assume first \(f(x)>c\). Then some neighborhood \(J\) of \(x\), which we choose to be an open interval, satisfies
\[
       f(z)>c\qquad(z\in J\cap K).
\]
Because \(x\in\overline A\), there is \(y\in J\cap A\); necessarily \(y\notin K\) and \(y\ne x\). Choose the point \(z\in K\) nearest to \(y\) **on the closed segment between \(y\) and \(x\)**. Such a point exists by compactness; the open interval between \(y\) and \(z\) is disjoint from \(K\).

Both \(A\setminus K\) and \(B\setminus K\) are relatively open in \([a,b]\setminus K\): for example a point of \(A\setminus K\) belongs to \(\overline A\) but not to \(\overline B\), so has a neighborhood avoiding \(B\). These two sets partition the complement of \(K\). The connected half-open segment starting at \(y\) and ending just before \(z\) must lie entirely in \(A\setminus K\). Thus all values of \(f\) in the open interval strictly between \(y\) and \(z\) are below \(c\). But \(f(z)>c\) since \(z\in J\cap K\), and \(f(y)<c\). The entire nonempty interval \((c,f(z))\) is missing from that input interval's image, contradicting the weaker property above.

If \(f(x)<c\), the same argument interchanges \(A,B\) and uses a missing open interval just below \(c\). Both possibilities are impossible. \(\square\)

This underlying weak-intermediate-value phenomenon is classical rather than a new Baire-one theorem. The weak property used in the proof implies the bilateral approximation (Young) condition: at each \(x\), one can approach \(x\) from either side with values tending to \(f(x)\). If, for instance, the right-side approach were impossible, there would be some \(\delta,\varepsilon>0\) such that \(|f(y)-f(x)|\ge\varepsilon\) for all \(x<y<x+\delta\); applying the weak property to \(x\) and any such \(y\) contradicts this gap. The characterization of Darboux Baire-one functions by this condition is due to W. H. Young, *A theorem in the theory of functions of a real variable*, Rend. Circ. Mat. Palermo 24 (1907), 187–192. See also the historical discussion in the Darboux-like-functions literature and Farková, [On generalized Darboux and connectivity functions](https://dml.cz/handle/10338.dmlcz/136199), *Math. Slovaca* 29 (1979), 63–68, for the weaker closure-connected Darboux property in the sense of Radakovič. The direct proof above makes the application to NIVP explicit.

**Corollary.** Within Baire class one, the equality
\[
       \mathrm{NIVP}\cap B_1=\mathrm{Darboux}\cap B_1
\]
holds exactly when there is no uncountable Sierpiński set in the sense of Section 3.

The forward inclusion always holds by Lemma 2. If no such Sierpiński set exists, Theorem 4 gives the reverse inclusion. If one exists, Theorem 4 provides a continuous, hence Baire-one Darboux, counterexample. This is the meaningful comparison within Baire class one requested by source question 4. Taken literally with all Darboux functions on the right and no Baire-one restriction, equality already fails because arbitrary Darboux functions need not be Baire one.

## 5. Local interpretation and source scope

One natural neighborhood-local version is to say that \(f\) has local NIVP at \(x\) if there is an open interval \(I\ni x\) such that the restriction \(f|_I\) has NIVP for every pair of endpoints in \(I\). For this very definition the set of local points is open, because each witnessing \(I\) is a neighborhood of local points, and hence it is a \(G_\delta\). Other genuinely pointwise definitions (for instance testing only intervals having one endpoint equal to \(x\)) are different and the source has not specified one. We do not claim the corresponding \(G_\delta\) question for all other definitions.

The main additions here are the explicit ZFC nonimplications, the equivalence in Theorem 4, and its application to the within-Baire-one equality. The standard CIVP definitions, Young's theorem, familiar Bernstein and Sierpiński constructions, and Martin's axiom facts are credited rather than claimed as new.

As of 27 December 2026 the original post had no answer. Exact-ID/title searches in the repository, WRS index, public web and indexed Hexagon/Aixiv pages located no prior answer to these NIVP comparisons. The direct LeftToSolve ID returned no problem page. Related established Darboux-like-function literature is noted above. This is not an exhaustive priority claim.
