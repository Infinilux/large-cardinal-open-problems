# Supplement to Apter–Friedman–Fuchs Q2.9: every internally countable iterability level

This strengthens the separate candidate proof [`PaperProof.md`](../PaperProof.md). Use its notation and first-section results (hereditary-size agreement under powerset agreement, and weak amenability of the derived normal measure's trace). No higher powerset agreement is assumed here.

**Theorem.** Suppose \(j:V\to W\) witnesses the \((N,\mathcal P(\kappa))\)-measurability of \(\kappa\), in the sense of Apter–Friedman–Fuchs, Definition 2.5. Then for every \(\alpha<\omega_1^N\), the inner model \(N\) satisfies that \(\kappa\) is \(\alpha\)-iterable. More precisely, for every such \(\alpha>0\) and every subset \(A\subseteq\kappa\) in \(N\), there is in \(N\) a weak \(\kappa\)-model containing \(A\), with a weakly amenable normal ultrafilter whose complete iterated ultrapower diagram through stage \(\alpha\) is well-founded. The witnessing model may depend on \(\alpha\); we make no assertion of a single ultrafilter iterable for \(\omega_1^N\) stages.

The established special case \(N=L\) is due to Gitman–Welch, *Ramsey-like cardinals II*, Theorems 3.11–3.12; the extension proved here uses arbitrary inner models with the exact powerset agreement of the source. Our argument uses their partial-embedding-tree technique, but places the tree inside a suitable image of \(N\) and uses finite-support terms rather than assuming the entire ambient iteration belongs to that inner model.

## 1. Replace the original embedding by its normal ultrapower

Write \(U=\{X\subseteq\kappa:\kappa\in j(X)\}\), the ambient normal measure. Write \(V_\eta\) for the ambient iterates of \(V\) by this measure (not the rank hierarchy in this supplement), \(i_{\xi\eta}:V_\xi\to V_\eta\) for the iteration maps, \(N_\eta=i_{0\eta}(N)\), and \(\kappa_\eta=i_{0\eta}(\kappa)\). As usual all ambient iterates are well-founded because \(U\) is a genuine countably complete normal measure on the ZFC universe. The external class notation for images of \(N\) means the union of the images of its rank initial segments, precisely as in the source.

First, \(N_1\) has the same subsets of \(\kappa\) as \(N\). To see the potentially nontrivial inclusion, factor \(j=k\circ i_{01}\) using the usual factor \(k([f]_U)=j(f)(\kappa)\). The factor fixes all ordinals at most \(\kappa\); in particular it fixes subsets of \(\kappa\) in \(V_1\). For any \(X\subseteq\kappa\) in \(N_1\), represent membership in \(N_1\) by membership in an image of an initial segment of \(N\). Applying \(k\) shows that \(X=k(X)\in j(N)\), whence \(X\in N\) by the hypothesis. Conversely, if \(X\subseteq\kappa\) is in \(N\), then \(X=i_{01}(X)\cap\kappa\in N_1\).

For every \(\eta\geq 1\),

\[
\mathcal P(\kappa)^{N_\eta}=\mathcal P(\kappa)^N. \tag{1}
\]

At successors after the first, the next iteration map has critical point above \(\kappa\), hence fixes the entire powerset of \(\kappa\) computed in the source inner model, as an element of that ambient iterate below the next critical point. At a limit \(\eta\), any member \(X\subseteq\kappa\) of \(N_\eta\) belongs to some \(i_{0\eta}(a)\) with \(a\in N\). Represent \(X\) from a stage \(1\leq\xi<\eta\); by elementarity of the direct-limit map its representative belongs to \(i_{0\xi}(a)\) and is a subset of \(\kappa\). That map has critical point above \(\kappa\), so fixes this subset. Conversely every subset of \(\kappa\) at stage 1 remains fixed in the later inner models. This proves (1). Consequently the common set

\[
H=H_{(\kappa^+)^N}^{N}=H_{(\kappa^+)^{N_\eta}}^{N_\eta}
\]

is available for every \(\eta\), and includes precisely the same hereditarily \(\kappa\)-sized objects of any of these inner models.

## 2. Finite support description of iterability

We record the standard finite-support argument explicitly to specify the certificates required later. Let \(P\) be a transitive weak \(\kappa\)-model, and let \(u\) be a weakly amenable normal \(P\)-ultrafilter. For \(r\geq 1\), let \(u^r\) denote the finite Fubini product on the \(P\)-subsets of \(\kappa^r\), with last-coordinate quantification innermost. The products are well-defined because for any such \(B\), the one-step predicate

\[
\partial_u B=\{\vec x\in\kappa^{r-1}:\{y<\kappa:(\vec x,y)\in B\}\in u\}
\]

belongs to \(P\): the family of sections has an enumeration in \(P\) of size at most \(\kappa\), and weak amenability gives its decisions in \(P\). Repeat this operation to obtain the membership truth value of \(B\) in \(u^r\), treating a set of zero-tuples as true iff it contains the empty tuple. The products are ultrafilters and for increasing coordinate selections have the expected marginal products; this follows immediately by inserting a dummy quantified variable in the recursive definition. Weak amenability and normality also make the usual transported ultrafilters in iterations well-defined; see Gitman–Welch, section 2, or Gitman, *Ramsey-like cardinals*, Lemma 4.3.

For an ordinal \(\beta\), consider the finite-support term system with representatives \((f,s)\), where \(s\subseteq\beta\) is a finite set enumerated in increasing order, and \(f\in P\) is a function on \(\kappa^{|s|}\). A constant term uses the empty support. Define equality and membership of two terms by testing the corresponding pointwise equality or membership set on the increasing union of their supports using the Fubini product of that arity. The marginal-product fact ensures these tests do not depend on adding unused coordinates; the equivalence relation and membership are thus well-defined. Such measured pointwise comparisons are ordinary sets in \(P\). The measure predicate at this stage is represented by

\[
 (f,s)\text{ is in the transported measure}\quad\Longleftrightarrow\quad
 \{\vec x:f(\vec x)\in u\}\in u^{|s|}.
\]

The tested preimage set belongs to \(P\) by weak amenability (non-subsets of \(\kappa\) give false tests). This is precisely the transported measure predicate on the finite-support system.

For clarity, the standard comparison with iterated ultrapowers follows by induction. The zero-support model is \(P\). At a successor stage \(\beta+1\), a function on the current image of \(\kappa\) in the \(\beta\)-stage ultrapower is represented by a term \((f,s)\) with \(s\subseteq\beta\); the representing \(f(\vec x)\) is a function on \(\kappa\) for product-almost all \(\vec x\), by ordinary Łoś, and can be made so everywhere by replacing the irrelevant values by constant functions. The ultrapower class of this function at the new measure is represented by \((F,s\cup\{\beta\})\), where \(F(\vec x,y)=f(\vec x)(y)\). The transported measure predicate above and the definition of the Fubini product give exactly the equality, membership, and transported-measure tests in the successor term system (using the union of two supports when comparing terms). Every such new term is obtained this way by currying its function at the last coordinate. Terms omitting the new coordinate are the images of earlier terms. At limits, each finite support appears at an earlier stage, and the term structure is their direct limit. This proves the comparison as long as previous stages are well-founded; if there is a first ill-founded stage, the same argument compares that stage before its collapse. In particular, if the term system through \(\beta\) embeds membership-preservingly into a transitive set, every stage up to and including \(\beta\) is well-founded. This argument is the usual finite-product ultrapower proof (compare Gitman, Lemma 4.4) with the direct-limit finite supports made explicit.

In particular, suppose \(h:P\to K\) is elementary into a transitive set, fixes the ordinals less than \(\kappa\), and there are increasing ordinals \(b_\xi<h(\kappa)\) for \(\xi<\beta\) such that \(b_0=\kappa\), and such that for every finite nonempty support \(s=\{\xi_1<\cdots<\xi_r\}\subseteq\beta\) and every \(B\subseteq\kappa^r\) in \(P\),

\[
B\in u^r\quad\Longleftrightarrow\quad
(b_{\xi_1},\ldots,b_{\xi_r})\in h(B). \tag{2}
\]

Then evaluation \((f,s)\mapsto h(f)(b_{\xi_1},\ldots,b_{\xi_r})\), and \(h\) on constants, is a well-defined membership-preserving and -reflecting injection of the term system into \(K\), by exactly the equality/membership tests above and elementarity of \(h\). It follows that \(u\) is iterable through \(\beta\). The increasing sequence of seeds is a certificate, not a sequence which must itself belong to \(P\).

## 3. The ambient critical points satisfy the finite tests

For an ambient iterate \(i_{0\alpha}\) and any finite nonempty \(s=\{\xi_1<\cdots<\xi_r\}\subseteq\alpha\), the ordinary normal-measure iteration satisfies

\[
 B\in U^r\quad\Longleftrightarrow\quad
 (\kappa_{\xi_1},\ldots,\kappa_{\xi_r})\in i_{0\alpha}(B)\qquad(B\subseteq\kappa^r). \tag{3}
\]

Here \(U^r\) is the ambient Fubini product. This follows by induction on \(r\): if \(\eta\) is the largest support index, pull the membership test back to \(V_{\eta+1}\) because all later iteration maps fix a tuple of ordinals at most \(\kappa_\eta\). In the normal ultrapower at stage \(\eta\), the last seed \(\kappa_\eta\) is represented by the identity function on \(\kappa_\eta\), and the earlier seeds are fixed ordinals below it. Łoś identifies the test with membership of the earlier tuple in \(i_{0\eta}(\partial_U B)\), since the stage-\(\eta\) ambient measure is \(i_{0\eta}(U)\). Apply the induction hypothesis, with the empty support corresponding to ordinary membership truth. This proves (3) even for supports with large gaps or limit indices.

## 4. A tree carrying all the finite tests

Fix \(0<\alpha<\omega_1^N\) and \(A\subseteq\kappa\) in \(N\). Fix an enumeration of \(\alpha\) in \(N\) by an omega-sequence whose first value is 0 (allow repetitions for finite \(\alpha\)), and let \(D_i\subseteq\alpha\) be its first \(i+1\) values. This enumeration belongs to every common \(H\) in (1). We build the tree in \(N_\alpha\), using the fixed transitive target \(K=i_{0\alpha}(H)\in N_\alpha\).

Use the external elementary-model chain \(m_n\prec H\) and traces \(u_n=U\cap m_n\) from the main proof, for the parameter \(A\). Since those models and traces belong individually to \(N\), choose bijections \(e_n:\kappa\to m_n\) there. By (1), the bijections also belong to \(N_\alpha\). Therefore

\[
h_n=i_{0\alpha}\upharpoonright m_n=(i_{0\alpha}(e_n)\upharpoonright\kappa)\circ e_n^{-1}\in N_\alpha.
\]

Every finite tuple of ambient critical points belongs to \(N_\alpha\) because it is a finite tuple of ordinals. We do *not* assume that the full critical sequence belongs there.

A tree node of length \(\ell>0\) consists of pairs \((p_i,g_i)\) for \(i<\ell\), and increasing ordinal assignments \(b_i:D_i\to K\cap\mathrm{Ord}\). Impose the conditions on the pairs from section 3 of the main proof: \(p_i\prec H\), size \(\kappa\), contains every ordinal at most \(\kappa\); \(A\in p_0\); the maps are compatible elementary maps into \(K\), fix ordinals below \(\kappa\), and send \(\kappa\) above itself. Set

\[
v_i=\{X\in p_i:X\subseteq\kappa,\ \kappa\in g_i(X)\}.
\]

Require \(p_i,v_i\in p_{i+1}\) and \(p_i\subseteq p_{i+1}\), and require all assignments to extend earlier ones, satisfy \(b_i(0)=\kappa\), and take values below \(g_i(\kappa)\). Nodes are ordered by end-extension.

The additional finite tests are as follows. For every \(i<\ell\), every finite nonempty support \(s\subseteq D_{\ell-1}\) of size \(r\) with \(i+r-1<\ell\), and every \(B\in p_i\) with \(B\subseteq\kappa^r\), define a finite sequence by \(B^{(0)}=B\), and for \(q<r\),

\[
B^{(q+1)}=\partial_{v_{i+q}} B^{(q)}.
\]

Here the operation is performed on sets of tuples of the decreasing arities. Each intermediate set \(B^{(q+1)}\), for \(q<r-1\), belongs to \(p_{i+q+1}\): all sections of \(B^{(q)}\) belong to \(p_{i+q}\) because this model is elementary in \(H\) and contains every ordinal at most \(\kappa\), and \(B^{(q)},v_{i+q}\) are parameters in \(p_{i+q+1}\) for its definable next-coordinate test. Tuples of these ordinals belong to the model by elementarity. Thus the recursive set exists within the next model. The final zero-dimensional truth value is defined even if a next model is not yet present. Require

\[
\varnothing\in B^{(r)}\quad\Longleftrightarrow\quad b_{\ell-1}(s)\in g_i(B), \tag{4}
\]

where the empty tuple is denoted by \(\varnothing\), and \(b(s)\) on the right denotes the tuple of values listed for the increasing enumeration of \(s\), not their unordered set. All these requirements concern only finite sequences of set objects in bounded set domains, with ordinary satisfaction tests for the fixed set structures. Restricting a node to an initial segment preserves every test of that shorter segment, because both maps and seed assignments are coherent. The resulting tree is a set in \(N_\alpha\).

It has an external branch in \(V\): take \(p_i=m_i\), \(g_i=h_i\), and \(b_i(\xi)=\kappa_\xi\) for \(\xi\in D_i\). Then \(v_i=U\cap m_i\), since the first seed in the ambient iterated ultrapower is the original \(\kappa\). For every test of (4), the intermediate sets computed using the successive local traces equal those computed using the ambient \(U\), since each tested section belongs to the corresponding \(m_{i+q}\). Thus (4) is precisely (3). All finite nodes belong to \(N_\alpha\) and its tests are absolute. As in the main proof, well-foundedness absoluteness and ZFC in \(N_\alpha\) give an infinite branch through the tree *inside* \(N_\alpha\).

## 5. Return the small model and ultrafilter to the source inner model

Union the branch to obtain \(p,g,v,b\). As in the main proof, \(g:p\to K\) is elementary, \(v\) is its weakly amenable normal ultrafilter at seed \(\kappa\), and the Mostowski collapse \(P\) of \(p\) is a weak \(\kappa\)-model containing \(A\), with the same ultrafilter \(u=v\) on its subsets of \(\kappa\). The collapse fixes all subsets of \(\kappa^r\) in \(p\) for every finite \(r\), since it fixes the individual finite tuples of ordinals below \(\kappa\). Let \(h:P\to K\) be the induced elementary map.

Given an arbitrary test in (2) of support \(s\subseteq\alpha\) and \(B\in P\), choose a branch stage containing \(B\) and later extend until all of \(s\) are in the finite seed domain and at least \(r\) successive model stages are present after the starting stage (including it). Because \(u\) agrees with each local trace on that model, the iteration of the finite coordinate tests in (4) gives exactly membership in \(u^r\). The condition (4) hence implies every instance of (2) for the full assignment \(b\). Section 2 proves well-foundedness of all iterated ultrapowers of \(P\) by \(u\) through stage \(\alpha\), as they are represented by terms admitting injective membership-preserving evaluations into the transitive set \(K\).

The witnesses \(P,u\) have hereditary size at most \(\kappa\) in \(N_\alpha\), so belong to \(N\) by (1). Weak amenability and normality are properties of these shared set structures. The iteration construction of these set models up to the shared ordinal \(\alpha\) can be performed in \(N\); its ordinary ultrapowers, transported measure predicates, and direct limits agree with the external constructions, since all definitions quantify over the model sets or over the given index ordinal, and the normal collapsing functions of well-founded set relations are absolute. In particular the actual well-foundedness proved above implies the internal well-foundedness of all these iterates in \(N\). We have thus verified in \(N\) the assertion of the theorem for arbitrary \(A\) and arbitrary \(\alpha<\omega_1^N\).

## References / scope

- Apter–Friedman–Fuchs, *More on HOD-supercompactness*, [Q2.9 and Def. 2.5](https://www.math.csi.cuny.edu/~fuchs/LargeCardinalsAndHOD.pdf#page=5), DOI 10.1016/j.apal.2020.102901.
- Gitman–Welch, *Ramsey-like cardinals II*, [section 3, particularly Theorems 3.4, 3.11–3.12 and Lemma 3.8](https://victoriagitman.github.io/files/ramseylikecardinalsii.pdf#page=5). Their theorem proves the downward result for \(L\), not for arbitrary inner models with the stated powerset agreement.
- Gitman, *Ramsey-like cardinals*, [finite products and iterates, Lemmas 4.3–4.4 and section 5](https://victoriagitman.github.io/files/ramseylikecardinals.pdf#page=20). Standard weak amenability and finite-product/iteration facts are credited here.
- This is a candidate strengthening of Q2.9, not a separate original question count. It avoids the invalid inference that the externally constructed sequence of critical points or the entire external ultrafilter trace is in \(N\). For \(\alpha=\omega_1^N\) the countable tree construction does not enumerate the index set internally; no conclusion at that limit is claimed.
