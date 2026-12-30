# True localization forcing has a Lévy-collapse cone

**Status:** Complete paper proof for the true-localization question in §6.3.3, pending independent external review.

## The question and the distinction

Jonathan Schilhan, [*Universal domination and idealized forcing*, arXiv:2608.18964v1](https://arxiv.org/html/2608.18964v1#S6.SS3.SSS3), §6.3.3, leaves open whether true localization forcing is nonproper, suggesting an analogy with true eventually different forcing. The same subsection proves properness for the **different** relation of eventually containing every old *slalom*. The result below concerns only eventual membership of old *functions* in a slalom, not that theorem or the familiar proper poset of finite slalom approximations. Nor does it settle Question 3.10 or assert that every cone of true localization forcing is improper.

Fix the ambient space of slaloms Z₀ = ([ω]^{<ω})^ω, with discrete factors. Write x ∈* S when x(m) ∈ S(m) for all sufficiently large m. For any Borel Z ⊆ Z₀, let I_Z consist of the A ⊆ Z for which some countable C ⊆ ω^ω has no common localization in A. Equivalently, A is covered by countably many sets {S ∈ Z : x ∉* S}. Thus an I_Z-positive set is one in which every countable family admits a common localization. Use inclusion on Borel positive sets for P_Z.

**Theorem.** Suppose u : ω → ω tends to infinity and Z contains every S with |S(m)| ≤ u(m) for all m. Then P_Z has a positive Gδ condition p, even in the ambient space Z₀, below which the ground-model continuum becomes countable. In fact P_Z below p is forcing equivalent to Coll(ω, (2^ℵ₀)^V).

This applies to every fixed-width space Z = ∏ₘ [ω]^{≤u(m)} with u tending to infinity, and to the source's slalom space ∑_{m≥1}|S(m)|/m² < ∞ by taking u(m) = ⌊√(m+1)⌋. The same argument works if any finite initial indices in those definitions are ignored.

## 1. A simultaneous coding along branches

We adapt the finite-antichain device in Schilhan's Theorems 7.2 and 7.4. Fix an injection k : ω^{<ω} → ω, and a sequence (A_m)_{m∈ω} of finite antichains of ω^{<ω} under extension such that every finite antichain appears infinitely often. Put a_s = {m : s ∈ A_m}. At each m at most one member of A_m is a prefix of any given y ∈ ω^ω. Define the continuous map F : ω^ω → ω^ω by F(y)(m) = k(s) if that member s exists, and F(y)(m) = 0 otherwise. Continuity holds because the test for a fixed m uses a finite family of cylinders. Along any one branch distinct nodes have disjoint a_s. For each finite antichain A, the intersection of the a_s for s ∈ A is infinite.

For a finite list x₀,…,x_{n−1}, call s bad for this list if for all but finitely many m ∈ a_s, k(s) is among x₀(m),…,x_{n−1}(m). At most n members of any antichain are bad: otherwise pick n+1 of them and a sufficiently large m common to their a_s, where n+1 distinct codes would have to belong to a set of size at most n. The downward closure T_n of the bad nodes for the list therefore also has width at most n, since incomparable nodes admit incomparable extensions. Let E_n be the antichain of minimal nodes of length at least n outside T_n, with minimality taken only among nodes of length at least n. Each branch not belonging to [T_n] goes through exactly one member of E_n. Each member of E_n has infinitely many coordinates in a_s at which its code avoids the n list values.

## 2. A positive Gδ condition

For a slalom S say a node s is excluded if k(s) ∉ S(m) for some m ∈ a_s. For n≥1 define the residual forest
\[
  U_n(S)=\{t: |t|\ge n,\ \text{no prefix }s\preceq t\text{ of length at least }n\text{ is excluded}\}.
\]
It is downward closed among nodes of length at least n. Set
\[
 p=\{S\in Z_0: (\forall m)\ |S(m)|\le u(m),\
                  (\forall n\ge1)\ U_n(S)\text{ has width at most }n\}.
\]
For a fixed n and fixed antichain of n+1 nodes of length at least n, the requirement that one of them not belong to U_n(S) is open: a specific prefix and a specific coordinate witness exclusion. Taking the intersection over countably many such antichains and n, and the closed width-cap condition on S, shows that p is Gδ in Z₀. In particular p ⊆ Z.

To prove positivity, start with any sequence (x_i) of functions to localize. For each n≥1 form T_n and E_n for the first n functions as in §1. List without repetition all pairs (n,s) with s∈E_n as (n_j,s_j) for j∈ω. These pairs form a countably infinite set: T_n has at most n infinite branches, so E_n is nonempty for every n.

Let ℓ_j be the largest ℓ≤j such that k(s_j) avoids x_i(m) for every i<ℓ on infinitely many m∈a_{s_j}. Then ℓ_j tends to infinity. In fact, for any fixed ℓ, the indices j<ℓ are only a finite exception. For n_j≥ℓ, the property of E_{n_j} gives ℓ_j≥ℓ once j≥ℓ. For each of the finitely many n_j<ℓ, the first section's antichain argument for the first ℓ functions shows that at most ℓ members of E_{n_j} fail the ℓ-avoidance requirement.

Choose strictly increasing m_j∈a_{s_j} witnessing all the required ℓ_j inequalities. At a coordinate m not of the form m_j let S(m) be the set of the first u(m) values x_i(m); at m_j use only the first min(u(m_j),ℓ_j) values. The numbers of listed functions tend to infinity: u tends to infinity and so does ℓ_j along the exceptional coordinates. Hence S localizes every x_i. Its size cap holds, and each s∈E_n is excluded at the m_j chosen for the pair (n,s). Consequently U_n(S)⊆T_n: any node of length at least n outside T_n has a prefix in E_n. Thus every residual forest has the required width and S∈p. This works for any countable family, with no model-existence assumption.

## 3. Why the generic lists all old reals

Let S be the P_Z-generic slalom below p. The usual generic-point interpretation for Borel ideal forcing gives S∈p and x∈*S for each old x∈ω^ω: each Borel failure set {S : x∉*S} is in I_Z and is avoided. Explicitly, the coordinate partitions into Borel values determine the point, and induction over Borel codes using countable joins in the quotient gives agreement of Borel membership with the generic filter.

For each old y, the old real F(y) is therefore localized by S. The finitely many failing coordinates m can each exclude at most one prefix of y, because A_m is an antichain. Choose n≥1 strictly greater than all lengths of these potentially excluded prefixes. Every prefix of y of length at least n then lies in U_n(S). In the extension, a residual forest of width at most n has at most n infinite branches: from n+1 distinct branches one could read pairwise distinct nodes on one sufficiently high common level. Thus the old ω^ω is contained in the countable union of these finite branch sets, defined in the extension from S. In particular the old continuum is countable there. This is a collapse, not merely a failure of some sufficient properness criterion.

For the optional exact forcing equivalence, let λ = (2^ℵ₀)^V and work in the separative quotient of the cone. There are at most λ conditions, cf(λ)>ω by König's theorem, and the entire cone forces λ countable. Below any condition there is an antichain of cardinality λ; otherwise countably many maximal antichains deciding a name enumerating λ would account for fewer than λ possible values in all. Construct a tree of nested maximal antichains starting with the top. Below each node, first take an antichain of size λ. Refine and extend it to a maximal antichain still of size λ at the next level, all of whose elements decide the next value of a name enumerating the ground-model quotient. In addition each next-level element is either below or incompatible with the quotient condition that it decides as the value. Such conditions are dense before taking the maximal antichain. To see that the tree is dense, take any quotient condition q and strengthen it to force that q occurs at some position of the enumeration. The maximal antichain at the corresponding level has a member compatible with this strengthening; its decided value is q, so it must be below q. Incompatible branches stay incompatible and each level below each node has λ immediate successors. The resulting dense tree is isomorphic to λ^{<ω}, the usual collapse.

The same construction also exhibits a pointwise obstruction to universality: over any countable transitive M containing the codes, externally list all M-functions and carry out §2. For any c∈ω^ω∖M, every first-exit antichain E_n contains a prefix of c. Indeed the finite-width T_n is coded in M from the finite tuple x₀,…,x_{n−1}∈M, and all its finitely many branches belong to M (apply the finitely branching tree lemma after excluding the finite list of branches computed in M). Those prefixes produce infinitely many distinct exclusion coordinates on the branch c, since their lengths are unbounded. Hence F(c)∉*S, although S localizes every old M-function. In particular \(S\) fails to localize over any extension containing c. No claim about the entire quotient beyond its exhibited cone is needed.

## 4. Finite alphabets: the sharp bounded/unbounded distinction

Suppose instead that the functions to be localized belong to ∏ₘ b(m), where each b(m) is a positive finite integer, and the slaloms satisfy S(m)⊆b(m), |S(m)|≤u(m), for some u(m)→∞. If b is unbounded, every finite antichain A can still be assigned infinitely many coordinates m at which A_m=A and all the codes k(s) for s∈A are less than b(m). In fact for any finite bound there are infinitely many eligible m, so a recursive assignment works; fill unused coordinates with the empty antichain. The same F(y) then takes values in ∏ₘ b(m), using 0 at unused coordinates. All the previous proofs go through unchanged. No limit requirement on b is used. This gives the collapse cone for every unbounded finite-alphabet profile with diverging allowed width, including bounded-alphabet presentations of localization invariants where the coordinate alphabet sizes grow.

If b is bounded, the forcing is instead atomic. Given a uniform bound B≥b(m), use the finite family x_i(m)=min(i,b(m)−1), i<B. Any positive condition contains an S localizing all these x_i, and such an S includes all of b(m) eventually. The singleton {S} is therefore positive and refines the condition. These positive singletons are atoms and dense, so the forcing adds no sets. Thus the appearance of a collapse cone in this finite-alphabet setting has the exact threshold of unboundedness of b.
