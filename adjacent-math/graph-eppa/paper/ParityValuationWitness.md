# A factor-two universal improvement of graph EPPA and coherent EPPA witnesses

Source: Bradley-Williams, Cameron, Hubička and Konečný, [EPPA numbers of graphs](https://arxiv.org/pdf/2311.07995#page=10), Question 4.7 (journal publication 2025). The question explicitly asks whether one can improve either the asymptotic lower bound or the upper bound even by an arbitrary constant factor for its star-plus-isolates family. We prove the stronger uniform upper bound for **every** graph on \(n\ge2\) vertices:
\[
 \boxed{\operatorname{eppa}(G)\le n\,2^{n-2},\qquad
       \operatorname{ceppa}(G)\le n\,2^{n-2}.}
\]
This halves the valuation bound \(n2^{n-1}\) in the paper, and answers the explicitly requested upper-bound improvement. The exact star-plus-isolates EPPA number and the sharp order of the universal maximum in Question 4.6 remain open.

## 1. The parity-restricted valuation graph

Let \(G\) have vertex set \([n]\). For every \(i\) choose a function \(f_i:[n]\setminus\{i\}\to\mathbb F_2\) so that
\[
 f_i(j)+f_j(i)=\mathbf 1_{\{i,j\}\in E(G)} .
\]
This is possible by independently choosing one of the two values for each unordered pair. Put \(p_i=\sum_{j\ne i}f_i(j)\) in \(\mathbb F_2\).

Modify the usual valuation graph by retaining only the vertices \((i,f)\) with
\[
 f:[n]\setminus\{i\}\to\mathbb F_2,\qquad
 \sum_{j\ne i} f(j)=p_i .
\]
Declare \((i,f),(j,g)\) adjacent exactly when \(i\ne j\) and \(f(j)+g(i)=1\). The retained graph \(H\) has \(n2^{n-2}\) vertices since a single parity condition halves each fiber of the standard witness. The map \(i\mapsto(i,f_i)\) is an induced embedding of \(G\).

## 2. Extending a partial automorphism while preserving all parity constraints

Let \(\varphi:D\to R\) be any isomorphism between induced subgraphs of \(G\), and extend its underlying bijection to a permutation \(\pi\) of \([n]\). We seek a symmetric flip bit \(\delta_{ij}=\delta_{ji}\) for each unordered pair, and define a map of valuations by
\[
 (i,f)\longmapsto(\pi(i),f'),\qquad f'(\pi(j))=f(j)+\delta_{ij}.
 \tag{1}
\]
With symmetric bits this is an adjacency-preserving bijection of the full valuation graph. To preserve the chosen fibers it suffices that
\[
 \sum_{j\ne i}\delta_{ij}=p_i+p_{\pi(i)}\quad (i\in[n]).
 \tag{2}
\]
For each \(i\in D\), all bits incident with \(i\) are prescribed by the necessary extension condition
\[
 \delta_{ij}=f_i(j)+f_{\varphi(i)}(\pi(j)).
\]
On pairs with both endpoints in \(D\), the two prescriptions agree since \(\varphi\) preserves edges and nonedges, using the embedding equation. For \(i\in D\) their sum also already satisfies (2), since \(\pi\) is a bijection matching the domains of the two valuation functions.

Only pairs entirely in \(U=[n]\setminus D\) remain free. Write \(r_i\in\mathbb F_2\), \(i\in U\), for the residual parity required after subtracting the prescribed incident bits. The sum of the residuals is zero: the sum of the full target degrees \(p_i+p_{\pi(i)}\) is zero, each prescribed unordered pair contributes twice to the sum of degrees, and every vertex in \(D\) is already satisfied. On a complete graph with vertex set \(U\) any such even-sum prescribed parity-degree vector is attainable by edge bits. If \(|U|\ge2\), choose one center and give its edge to each other vertex the other vertex's residual, leaving all other free bits zero; the zero-sum condition ensures the center is satisfied. If \(|U|\le1\) the needed residuals are necessarily zero, so no new bits are needed.

Thus every \(\varphi\) admits bits satisfying (2). The map (1) restricts to a permutation of \(H\), as it bijects each affine parity fiber with its target fiber by translation and reindexing; it preserves adjacency and sends \((i,f_i)\) to \((\varphi(i),f_{\varphi(i)})\) for \(i\in D\). It is therefore an automorphism of \(H\) extending \(\varphi\), proving the EPPA bound.

## 3. Coherent extensions

For every fixed \(D\subseteq[n]\), choose for a full automorphism \(\varphi:D\to D\) its permutation extension \(\pi\) that is the identity outside \(D\). For a fixed vertex \(j\in U\), the already prescribed bits incident with \(D\) have sum
\[
 \sum_{i\in D}\bigl(f_i(j)+f_{\varphi(i)}(j)\bigr)=0
\]
by permutation of \(D\). Its target degree is \(p_j+p_j=0\), hence all exterior-exterior bits can be taken zero. With these choices the extension map is a group homomorphism on \(\operatorname{Aut}(G[D])\): the underlying global permutation extensions compose, the flip bits on pairs involving \(D\) telescope under composition by their defining valuation differences, and the other bits remain zero. The source Lemma 4.17 states that this is precisely the additional condition needed beyond EPPA to obtain coherent EPPA for the witness (extend the assignments for different isomorphic induced subgraphs). Thus the same \(H\) also witnesses the coherent upper bound.

For \(n=2\) the parity fibers are singletons and the argument still applies (every two-vertex graph is homogeneous). The claimed improvement for the specified family in Question 4.7 follows directly, and in fact holds uniformly for all graphs. Independent mathematical checking completed; external review pending.
