# Well-orderable bases rule out countable MAD1 and MAD2 families in ZF

**Source.** Eleftherios Tachtsis, *Almost disjoint and MAD families in vector spaces and choice principles*, Journal of Symbolic Logic 87 (3), 2022, 1093–1110, [DOI: 10.1017/jsl.2021.91](https://doi.org/10.1017/jsl.2021.91); [open-access article](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/almost-disjoint-and-mad-families-in-vector-spaces-and-choice-principles/A3A63D81C69F6FDA28E41FC12B8499F8).

**Question answered.** Section 5, question (2), p. 1109, asks the ZF status of the statement that an infinite-dimensional vector space with a well-orderable basis cannot have a MAD\(i\) family of cardinality \(\aleph_0\), for \(i=1,2\). The source's Theorem 4.2 proves this for \(i=2\) when **both** the field and the basis can be well ordered.

We prove in ZF that both instances of question (2) hold, with no well-orderability requirement on the field. The principal point is that a fixed well-ordered basis of the ambient space canonically gives a well-ordered basis of each of its subspaces, even over a field which is not well-orderable.

## 1. Canonical bases of subspaces

**Lemma 1 (ZF).** Let \(F\) be any field, and let \(V\) have a basis \(B=(e_\alpha:\alpha<\kappa)\) indexed by an ordinal. For each linear subspace \(W\leq V\), one can define a particular well-ordered basis of \(W\), uniformly from \(W\) and \(B\), without making any choices in \(F\) or \(W\).

**Proof.** Identify \(V\) with the finite-support functions \(F^{(\kappa)}\) using the given basis. For \(w\neq0\), let \(\ell(w)\) be the greatest ordinal in its finite nonempty support. Put
\[
   J(W)=\{\ell(w):w\in W\setminus\{0\}\}\subseteq\kappa
\]
and consider the linear map
\[
   P_W: W\longrightarrow F^{(J(W))},\qquad w\longmapsto w\restriction J(W).
\]

The map is injective. Indeed, if \(w\neq0\) lies in its kernel, then \(\ell(w)\in J(W)\) but \(w(\ell(w))\neq0\), contrary to \(P_W(w)=0\).

We prove by transfinite induction on \(\alpha\in J(W)\) that the coordinate unit vector at \(\alpha\) belongs to the range of \(P_W\). Fix such \(\alpha\) and assume the assertion at all smaller members of \(J(W)\). By definition, there exists \(w\in W\) with largest support index \(\alpha\). In this one existential argument, take any such \(w\), and normalize its nonzero \(\alpha\)-coefficient to \(1\) by division in \(F\). The resulting vector has, upon restriction to \(J(W)\), the form
\[
       P_W(w)=e_\alpha^J+\sum_{\beta\in D}r_\beta e_\beta^J
\]
with \(D\) a finite subset of \(J(W)\cap\alpha\). Here \(e_\gamma^J\) denotes the coordinate unit vector in \(F^{(J(W))}\).

Each of the finitely many \(e_\beta^J\) lies in the range by induction and has a unique preimage by injectivity. Subtract their indicated finite linear combination from \(w\). This proves that \(e_\alpha^J\) is in the range. This induction is an existence proof at each \(\alpha\), not a simultaneous choice of the original witnesses \(w\).

It follows that \(P_W\) is a linear isomorphism onto \(F^{(J(W))}\). For each \(\alpha\in J(W)\) let \(b_\alpha(W)\) be the unique preimage of \(e_\alpha^J\). Replacement forms the entire family of these uniquely specified vectors. They form a basis of \(W\), and the ordinal order on \(J(W)\) gives the required well-order. All operations and the definition work for every subspace \(W\) of the fixed \(V\). \(\square\)

We will use the following finite-dimensional fact. If \(U,W\leq V\), \(H\leq V\) is finite-dimensional, and \(U\cap W\) is finite-dimensional, then
\[
                  U\cap(W+H)\quad\text{is finite-dimensional}.
\tag{1}
\]
This follows from the linear map \(U\cap(W+H)\to(W+H)/W\), whose kernel is \(U\cap W\), and whose target is an image of \(H\), hence finite-dimensional. The finite-dimensional image has a finite basis, and finitely many preimages together with a finite basis of the kernel span the domain. Existence of all these finite bases and the required finitely many selections are theorems of ZF. This argument does not require that \(U\) or \(W\) already have any basis.

A finite-dimensional subspace intersects a linearly independent set in a finite set, by elementary finite-dimensional linear algebra. Thus the intersection of a finite union of finite-dimensional subspaces with any basis is finite.

## 2. Countable AD1 families

Recall from Definition 2.4 of the source: an AD1 family consists of infinite-dimensional subspaces with pairwise finite-dimensional intersections.

Let \(V\) have a fixed well-ordered basis over any field \(F\), and let
\[
            \mathcal A=(W_n:n<\omega)
\]
enumerate an AD1 family of cardinality \(\aleph_0\) without repetition. Lemma 1 provides a specified well-ordered basis of each \(W_n\), uniformly for all \(n\).

Define vectors \(v_n\in W_n\) recursively. Given \(v_0,\ldots,v_{n-1}\), let
\[
            H_n=\langle v_i:i<n\rangle
\]
and choose \(v_n\) to be the least vector of the specified basis of \(W_n\) outside
\[
            H_n\ \cup\ \bigcup_{i<n}(W_i+H_n).
\tag{2}
\]
There always is such a vector. The intersection of \(H_n\) with \(W_n\) is finite-dimensional. For each \(i<n\), the AD1 hypothesis gives finite dimension of \(W_n\cap W_i\), and (1) gives finite dimension of \(W_n\cap(W_i+H_n)\). Hence (2) excludes only finitely many vectors from the infinite basis of \(W_n\). The least allowed vector is uniquely specified, so recursion on \(\omega\) is legitimate in ZF.

Set \(Z=\langle v_n:n<\omega\rangle\). Since \(v_n\notin H_n\), the \(v_n\)'s are independent and \(Z\) is infinite-dimensional. For each fixed \(i\) we claim
\[
                  Z\cap W_i\ \subseteq\ 
                       \langle v_0,\ldots,v_i\rangle.
\tag{3}
\]
Otherwise, a vector \(z\in Z\cap W_i\) would have a finite expression in the independent \(v_n\)'s with largest nonzero coefficient at some \(m>i\). Solving that expression for \(v_m\) would give
\[
                    v_m\in W_i+\langle v_j:j<m\rangle
                          =W_i+H_m,
\]
contrary to (2) at stage \(m\).

By (3), the intersection of \(Z\) with every \(W_i\) is finite-dimensional. In particular \(Z\) is unequal to all \(W_i\), since \(Z\) itself is infinite-dimensional. Thus \(\mathcal A\cup\{Z\}\) is a strictly larger AD1 family. This proves the \(i=1\) instance of question (2).

## 3. Countable AD2 families

In the source's Definition 2.4, an AD2 family consists of infinite-dimensional subspaces such that for every finite nonempty subfamily, each member meets the sum of the other members in a finite-dimensional subspace.

Let \(\mathcal A=(W_n:n<\omega)\) now be AD2. For each \(n\), define \(v_n\) to be the least vector in the canonical basis of \(W_n\) outside \(\sum_{j<n}W_j\). Such a vector exists: the AD2 hypothesis applied to \(\{W_0,\ldots,W_n\}\) says that
\[
              W_n\cap\sum_{j<n}W_j
\]
is finite-dimensional. The empty sum is \(\{0\}\) when \(n=0\). Again the choices are by unique definitions and Replacement, not countable choice.

Since \(v_n\in W_n\setminus\sum_{j<n}W_j\), the vectors \(v_n\) are linearly independent. Put \(Z=\langle v_n:n<\omega\rangle\). For a finite nonempty \(J\subseteq\omega\), let \(m=\max J\). Then
\[
               Z\cap\sum_{j\in J}W_j\ \subseteq\
                         \langle v_0,\ldots,v_m\rangle.
\tag{4}
\]
In fact, any vector of the intersection whose expression in the independent \(v_n\)'s had a largest nonzero term at index \(k>m\) would yield \(v_k\in\sum_{j<k}W_j\), a contradiction.

It remains to check the AD2 condition not just for the new member \(Z\), but also for every old member in a finite family containing \(Z\). For \(i\in J\), let \(U_i=\sum_{j\in J\setminus\{i\}}W_j\), and write
\[
       w=u+z\in W_i\cap(U_i+Z),\qquad u\in U_i,\ z\in Z .
\]
Then \(z=w-u\in Z\cap\sum_{j\in J}W_j\). By (4), \(z\in H=\langle v_0,\ldots,v_m\rangle\). Consequently
\[
         W_i\cap(U_i+Z)\ \subseteq\
                     W_i\cap(U_i+H).
\tag{5}
\]
The AD2 condition for the original family implies that \(W_i\cap U_i\) is finite-dimensional, so the right side of (5) is finite-dimensional by (1). Equation (4) handles \(Z\)'s own required intersection. The remaining finite subfamilies lie in \(\mathcal A\) and satisfy the condition already.

Finally, \(Z\) is infinite-dimensional and unequal to all \(W_i\) by (4) applied to singleton \(J\). Hence \(\mathcal A\cup\{Z\}\) is a strictly larger AD2 family, proving the \(i=2\) instance.

## Conclusion and priority note

The proof gives a ZF answer to both instances of Section 5(2) exactly as stated: well-orderability of the ambient basis is sufficient, irrespective of the cardinal or choice properties of the scalar field. A well-ordered basis is supplied once; the bases of all its subspaces are then defined uniformly by Lemma 1. No form of choice or well-ordering of the field is hidden in the recursion.

The result does not decide Section 5(1), which asks whether the general MAD1 assertion is equivalent to countable multiple choice, or the higher-cardinal questions in the article.

The canonical leading-coordinate argument is elementary Gaussian elimination in a possibly transfinite well-ordered coordinate set; the specific application removes the well-orderable-field hypothesis from the article's Theorem 4.2 and additionally treats AD1. Targeted searches for the source DOI/title, its precise question and relevant later work, public indexed Hexagon results, the repository backlog, and the WRS answer and paper indexes found no identical answer. This is not an exhaustive priority claim. 

**Independent review (28 December 2026).** Verified §5(2), Definition 2.4 and Theorem 4.2 in the published source. Checked that pivot restriction is injective and surjective by ordinal induction and uniquely defines the basis, that the AD1 recursion forbids only finitely many basis vectors, and that the AD2 verification covers every old member in a finite family containing the new subspace. No countable choice is hidden. Direct Hexagon catalogue searches by DOI, `Tachtsis MAD vector spaces`, `well-orderable basis almost disjoint`, and `countable MAD1 MAD2` returned no matching works. Complete candidate paper proof, not Lean-checked or human peer-reviewed; no exhaustive priority claim.
