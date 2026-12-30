# A random Horn-rule model of the universal finite closure family

**Source.** Veronica Phan, [Fraïssé limit of the intersection-closed families of sets](https://mathoverflow.net/q/513538), MathOverflow 513538 (edited statement). The question asks for a concrete countable family of finite sets containing the empty set, closed under intersection, and having the universal, extension, and ultrahomogeneity properties for finite intersection-closed families of finite sets with a largest member. Its desideratum is a description resembling the random graph or the binary-expansion construction of the Rado graph.

**Priority and scope.** An earlier accepted answer, recorded on [LeftToSolve MO-513538](https://lefttosolve.com/p/mo-513538), constructs the family by deterministic enumeration of extension tasks. The existence statement is therefore not new. The following is a supplementary random construction with independent coin flips and a uniform positive probability of realizing each fixed finite extension, not a claim to be the first solution of the question. We take the finite underlying sets in the edited question literally; allowing infinite top sets in the finite patterns would of course make universality by finite sets impossible.

## Construction

Partition the natural numbers into consecutive finite nonempty blocks \(P_0,P_1,\ldots\), with every positive size occurring infinitely often (for example, let \(|P_n|=1+\nu_2(n+1)\)). Let \(b(j)\) denote the block index of \(j\), and for every finite nonempty \(U\subseteq\mathbb N\) put \(b(U)=\max_{u\in U} b(u)\).

For every such \(U\) and every \(j\notin U\) with \(b(j)\le b(U)\), independently activate the Horn rule \(U\longrightarrow j\) with probability
\[
  p(U,j)=
  \begin{cases}
     1/2 & b(j)=b(U),\\
     2^{-j-2} & b(j)<b(U).
  \end{cases}
\]
No other rules are allowed. All coins form a countable product probability space.

For \(S\subseteq\mathbb N\), let \(c(S)\) be its closure under the active rules: the smallest superset of \(S\) containing \(j\) whenever it contains an active premise \(U\). Let
\[
  \mathcal U=\{S\subseteq\mathbb N:S\text{ finite and }c(S)=S\}.
\]
Arbitrary intersections of rule-closed sets are rule-closed. Moreover \(c(\varnothing)=\varnothing\) and, for finite nonempty \(S\), all elements of \(c(S)\) lie in the finite initial segment consisting of the blocks through \(b(S)\): a rule can never introduce a later block than its premise. Thus \(\mathcal U\) is countable, closed under intersection, and directed under inclusion (use \(c(A\cup B)\)). Its union is all of \(\mathbb N\), since every singleton has finite closure.

## The extension property

Fix a finite set \(A\subseteq\mathbb N\), and condition on the coins whose premises lie in the initial segment through \(b(A)\), with the empty initial segment for \(A=\varnothing\). Suppose \(A\) is closed. This fact and the entire closure structure on subsets of \(A\) are determined by these coins, since no new rule can act on subsets of \(A\).

Fix a finite extension pattern \(\mathcal F\) with top \(X\), containing \(\varnothing\) and closed under intersection. After relabelling the finite pattern by a specified embedding on the old part, assume \(A\subseteq X\), \(A\in\mathcal F\), and the family of members of \(\mathcal F\) contained in \(A\) agrees exactly with \(\mathcal U\cap\mathcal P(A)\). Write \(c_{\mathcal F}\) for the closure of subsets of \(X\) obtained by intersection of their supersets in \(\mathcal F\). In particular, \(c_{\mathcal F}(S)=c(S)\subseteq A\) for \(S\subseteq A\), and \(c_{\mathcal F}(\varnothing)=\varnothing\).

If \(m=|X\setminus A|=0\), there is nothing to realize. Otherwise consider any future block \(B=P_n\), with \(n>b(A)\) (all blocks qualify if \(A=\varnothing\)) and \(|B|=m\). Identify \(X\setminus A\) bijectively with \(B\) in a fixed order. Specify the coins for every premise \(U\subseteq A\cup B\) with \(U\cap B\ne\varnothing\), as follows:
* for every \(j\in c_{\mathcal F}(U)\setminus U\), activate \(U\to j\);
* for every \(j\notin U\) in blocks through \(n\) but outside \(c_{\mathcal F}(U)\), deactivate \(U\to j\).

Every one of these rules is eligible and the specification is consistent. Its probability admits a strictly positive lower bound independent of \(n\). Indeed, the number of premises is at most \(N=2^{|A|+m}\). Among old-element coins requiring activation, only labels \(j\in A\) can occur; among old-element coins requiring deactivation, the product of their failure probabilities is bounded below by \(\prod_{j=0}^\infty(1-2^{-j-2})^N\). The at most \(Nm\) coins whose targets belong to \(B\) have probability \(1/2\) for either prescribed value. Since \(\sum_j2^{-j-2}=1/2\), the infinite product is positive (for instance use \(-\log(1-t)\le 2t\) for \(0\le t\le1/2\)). A uniform lower bound is therefore
\[
  \epsilon(A,m)
  =2^{-Nm}\prod_{j\in A}(2^{-j-2})^{N}
             \prod_{j=0}^\infty(1-2^{-j-2})^{N}>0.
\]
The specification uses only coins with largest premise block \(n\). Hence these events for distinct candidate blocks are independent and independent of all the conditioned old coins. There are infinitely many such blocks. Given the old coins satisfying the stated closure condition, the probability that no successful block occurs after any given index is at most the limit of \((1-\epsilon(A,m))^k\), namely zero. Taking a countable union over the starting index shows that infinitely many blocks work almost surely.

On a successful block, for any \(S\subseteq A\cup B\), closure agrees exactly with \(c_{\mathcal F}(S)\). To prove this, first \(c_{\mathcal F}(S)\) is closed under all active rules: an old premise contained in it lies in \(A\) and has its actual consequences in its pattern closure; a premise meeting \(B\) has only prescribed pattern consequences. By monotonicity and idempotence of the pattern closure, both types of consequences stay in \(c_{\mathcal F}(S)\). Thus \(c(S)\subseteq c_{\mathcal F}(S)\). For containment in the other direction, if \(S\subseteq A\), closure is already correct by hypothesis. If \(S\) meets \(B\), the rules from the premise \(S\) to each member of \(c_{\mathcal F}(S)\setminus S\) were activated. This gives the reverse inclusion in one step.

In particular \(A\cup B\) is itself closed, and the family on it is exactly \(\mathcal F\) under the relabelling, extending the specified identification of the old part.

There are countably many finite old sets, finite extension patterns with named old points, and specified embeddings of their old parts. For each such fixed choice, the implication from the stated old closure condition to existence (indeed infinitely many realizations) of the new finite pattern holds with probability one. The countable intersection of these probability-one events still has probability one. This proves the desired extension property for the entire realized family, not merely for a predetermined old set.

## Universality, homogeneity, and uniqueness

Universality follows by applying extension with the empty old set.

For ultrahomogeneity, start with a point bijection between two finite closed sets inducing an isomorphism of their restricted families. Enumerate \(\mathbb N\) on both the domain and the range. At a forth step, add the first as-yet-uncovered domain point and take the finite closure of the resulting set. Its restricted closure family is a finite extension pattern; use the extension property on the range to extend the point bijection to a family isomorphism of the two larger closed sets. Do the corresponding back step with inverse maps to cover the next range point. Their increasing union is a bijection of \(\mathbb N\), preserving the family in both directions: every finite set is eventually covered by the domain of one of the partial maps, and similarly on the range. It extends the original map. The same argument compares any two directed countable families of finite sets with these properties and countable union, yielding a family isomorphism.

Consequently almost every outcome of the independent Horn-rule model gives exactly the same countable universal ultrahomogeneous closure family (up to point-induced isomorphism), in the same sense that almost every outcome of independent fair graph edges gives the Rado graph. The blocks ensure local finiteness; the summably small probabilities of rules to old points ensure a uniform chance of isolating a specified finite extension from all irrelevant old points.


Independent audit: the actual edited problem asks for a construction comparable to the random graph. The LTS proof by @ddanila (December 6, PR187235, Lean accepted while statement review pending) already constructs the family via deterministic extension enumeration; this manuscript is not counted again. Checked the new independent Horn construction: earlier closed sets depend only on earlier premise coins, disjoint future block events are independent; the finite success pattern probability is bounded below uniformly by the summable old-target failure product and finitely many positive activation probabilities. The old/new closure argument realizes the exact restricted finite pattern, not merely some extension. Countably many tasks and back-and-forth give almost-sure uniqueness within directed covering families. Direct Hexagon searches `513538`, `intersection closed Fraisse`, and `Veronica Phan` gave no relevant matches. No human peer review or Lean verification of this supplement.
