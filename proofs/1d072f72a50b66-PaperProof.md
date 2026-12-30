# Two colours suffice uniformly at all finite class arities

**Independently reviewed candidate complete answer to Enayat, Question 7.2. Importance: 4.3/5.** Ali Enayat, *Set theory with a proper class of indiscernibles*, Fundamenta Mathematicae **259** (2022), 33–76, [DOI 10.4064/fm999-2-2022](https://doi.org/10.4064/fm999-2-2022). The author's latest accessible full text [arXiv:2008.07706v4, §7, Question 7.2 (p. 33)](https://arxiv.org/pdf/2008.07706v4#page=33), asks whether Theorem 4.9 remains true if the sentence

$$\theta:=\forall m,n\in\omega\ (\mathrm{Ord}\longrightarrow(\mathrm{Ord})^n_m)$$

is replaced by the weaker-looking sentence

$$\theta^-:=\forall n\in\omega\ (\mathrm{Ord}\longrightarrow(\mathrm{Ord})^n_2).$$

Earlier versions number this Question 8.2. The journal page confirms the original unprovability theorem (Theorem C of the abstract); its final typeset full text was not publicly accessible through that page. The question numbering here is explicitly that of the author's final arXiv v4. We answer affirmatively by showing that the two sentences are actually equivalent over GBC. The essential comparison-of-successive-blocks idea is elementary and is related to the author's own use of separated tuples in the diagonal-indiscernibility argument (Theorem 3.2); the point here is its *uniform internal* application to class partition principles.

## Uniform colour reduction

**Lemma (GBC).** Suppose $0<n\in\omega$ and $A$ is any set. Then

$$\mathrm{Ord}\to(\mathrm{Ord})^{2n}_2\quad\Longrightarrow\quad \text{every class function } f:[\mathrm{Ord}]^n\to A\text{ has an unbounded homogeneous class}.$$

All symbols in the lemma are formalized internally in GBC, including the variable $n$. In particular $n$ need not be standard if one evaluates the statement in an arbitrary first-order model of class theory. The domain consists of internally $n$-element subsets of the ordinals, equivalently increasing sequences of length $n$. An unbounded class of ordinals is the same as a proper class in GBC by Separation.

**Proof.** Fix the class function $f$. For every $u\in[\mathrm{Ord}]^{2n}$ let $u_L$ and $u_R$ be its first $n$ and last $n$ members, respectively, in increasing order. Set

$$g(u)=\begin{cases}0,& f(u_L)=f(u_R),\\1,& f(u_L)\ne f(u_R).\end{cases}$$

The splitting of the internally finite wellordered set is a uniformly definable set operation. Elementary class comprehension with the class parameter $f$ supplies the class function $g$; no class sequence of intermediate colourings is involved.

Apply the assumed $2n$-ary two-colour partition principle once to $g$, and obtain an unbounded class $H\subseteq\mathrm{Ord}$ on which $g$ is constant. For two nonempty finite blocks $s,t$, write $s\prec t$ when every member of $s$ is below every member of $t$.

If $g\equiv1$ on $[H]^{2n}$, then $f(s)\ne f(t)$ for all $s,t\in[H]^n$ with $s\prec t$, because $s\cup t$ belongs to $[H]^{2n}$ with precisely these halves. Let $\lambda$ be the Hartogs ordinal of the set $A$ (no injection of $\lambda$ into $A$). By ordinary **set-length** recursion with the class parameter $H$, choose $\langle s_\xi:\xi<\lambda\rangle$ of successive disjoint $n$-element blocks in $H$. At each stage, the union of the preceding set-many blocks has a supremum by the GBC class replacement axiom, and we take the first $n$ points of $H$ above this bound. The usual set recursion theorem with class parameters is available in GBC: the construction uses only quantification over sets in the recursive rule, with fixed $H$, and set replacement. It does not use elementary transfinite recursion of proper-class length. For internal finite $A=m$, one may simply take $m+1$ blocks using a single set-finite recursion. For any $\xi<\zeta<\lambda$, constancy at colour 1 gives $f(s_\xi)\ne f(s_\zeta)$. Applying class replacement to the set of blocks and $f$ produces an injection $\xi\mapsto f(s_\xi)$ of $\lambda$ into $A$, impossible by the definition of Hartogs.

Consequently $g\equiv0$ on $[H]^{2n}$. For arbitrary $s,t\in[H]^n$, choose one more $n$-element block $v\in[H]^n$ lying entirely above $s\cup t$ (unboundedness of $H$ suffices, as $s\cup t$ is internally finite). Then $s\prec v$ and $t\prec v$; the first and last halves of $s\cup v$ are $s,v$, and those of $t\cup v$ are $t,v$. Therefore

$$f(s)=f(v)=f(t).$$

Thus the **same** class $H$ is homogeneous for $f$. This proves the lemma. $\square$

## Application to the question

In a model of $\mathrm{GBC}+\theta^-$ take any internal positive natural numbers $n,m$. The number $2n$ is an internal positive natural number, so $\theta^-$ gives the antecedent of the lemma. Put $A=m$ to obtain the requested $n$-ary $m$-colour principle. If arity zero is included in the notation, its case is trivial because the empty subset is the only zero-element subset; if zero colours are included, there is no corresponding colouring of this nonempty domain, so the universal statement is vacuously true. Thus the lemma proves the single implication $\theta^-\Rightarrow\theta$ in GBC. Its converse is immediate by specializing $m=2$. In fact, the same argument gives the stronger single statement with all set-sized colour sets.

Let $T=\mathrm{GBC}+\text{``Ord is weakly compact''}$. Enayat's Theorem 4.9 (Theorem C of the abstract) proves that, if $T$ is consistent, then $T\nvdash\theta$. If $T\vdash\theta^-$, the uniform implication above would give $T\vdash\theta$, a contradiction. Hence

$$\operatorname{Con}(T)\quad\Longrightarrow\quad T\nvdash\theta^-.$$

This is exactly the affirmative answer to Question 7.2. The proof does not infer a single universal statement by combining an externally indexed scheme of fixed-standard-$n$ cases. In particular it does not need to iterate a class selection over a possibly nonstandard number of colours, which would not be justified by ordinary first-order class comprehension. One $2n$-ary homogeneous class handles all the colours of the given $f$ at once. The only recursions used choose points of a single fixed class over a set ordinal. This is distinct from merely proving the familiar fixed-standard-arity finite-colour partition equivalences, and uses the original Theorem 4.9 as a cited premise rather than re-proving it.

**Scope:** One answer to the author's exact proof-theoretic question, not separate counts for the lemma or arbitrary-set-colour extension. No external priority claim; candidate independently mathematically reviewed on 29 December 2026.

### Source and novelty audit

The current author version is arXiv:2008.07706v4; the older v1 labels the same question 8.2. The official journal abstract confirms Theorem C, and the author’s full final version states Theorem 4.9 and Question 7.2 explicitly. The journal full PDF was not accessible. Exact question, title, author and uniform internal class Ramsey searches located the source and related results but no matching later solution. Four direct Hexagon queries (Enayat set theory proper class indiscernibles question 7.2; weakly compact Ord two color partition; uniform class Ramsey all arities; ordinal class partition Enayat theta) returned zero matching works. Fresh repository search at 547fa76 found no corresponding source/problem proof. This is a bounded novelty check. The elementary separated-block comparison is credited as a related familiar idea; the specific proof-theoretic gap is the uniform statement with internal nonstandard finite arities. Independent mathematical review passed, including that set recursion with a fixed class parameter is authorized by GBC and does not require ETR. Not Lean-checked or externally peer-reviewed.
