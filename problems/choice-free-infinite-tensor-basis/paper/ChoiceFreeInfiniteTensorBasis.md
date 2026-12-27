# A choice-free basis of the countable tensor power of the three-element field

**Source.** Henrik Rüping, [MathOverflow question 519805, *Does this vector space have a basis without the axiom of choice?*](https://mathoverflow.net/questions/519805/does-this-vector-space-have-a-basis-without-the-axiom-of-choice), posted 17 December 2026. The question takes the algebraic infinite tensor product of countably many copies of the one-dimensional vector space over the three-element field and asks whether it has a basis in ZF. The post specifically explains the decomposition into one-dimensional spaces indexed by eventual equality of nonzero sequences, but leaves the existence of a basis unresolved. The comments discuss the obstruction to choosing simple tensors and explicitly leave open the case of arbitrary, non-simple basis vectors.

**Result.** The answer to the original question is **yes, provably in ZF**. The construction below does not choose a generator from each of the one-dimensional spaces. Rather, it pairs every potentially unoriented line with a distinct canonically oriented companion line, and takes an unordered two-element basis of their direct sum. It also explains why the existence of such a basis is compatible with the Baire-category obstruction to a basis consisting wholly of simple tensors.

**Prior-answer check.** The live Stack Exchange API returned zero answers to the question; the full comment thread includes the partial simple-tensor obstruction, not a construction of an arbitrary basis. The corresponding Left to Solve problem URL returned "Page not found". Exact-title, question-ID, eventual-equality/tensor-basis and duplication-keyword searches (including indexed Hexagon and Aixiv), WRS paper and answer catalogues, and repository search did not locate a prior affirmative proof. This limited search does not guarantee historical priority. The direct-sum observation is from the original post, and the simple-tensor obstruction is already discussed in its comments; our affirmative basis construction is the contribution here.

## 1. The exact tensor product and its lines

All of the following is in ZF. Let $F=\mathbb F_3=\{0,1,-1\}$. Consider the free F-vector space with generators indexed by sequences $v\in F^\omega$, quotient by the linear subspace of coordinatewise multilinearity relations: holding every coordinate except i fixed, the generator is additive and F-linear in its i-th coordinate. Denote the class of a generator by $t_v$.

This is the algebraic infinite tensor product in the question. In particular coordinatewise relations imply only finite applications of scalar extraction, not arbitrary infinite products of scalars. A sequence with a zero coordinate has class zero, by scalar homogeneity with scalar zero in that coordinate. Thus the vector space V is spanned by the classes indexed by
\[
X=(F^\times)^\omega=\{1,-1\}^\omega.
\]
Equivalently one may generate directly on X, reading any zero-coordinate generator appearing in a relation as zero; eliminating the already-zero generators yields the same quotient.

Put $x\mathrel{E_0}y$ if $\{i:x_i\ne y_i\}$ is finite. Write Q for the quotient set $X/E_0$. If $x\mathrel{E_0}y$, finitely many scalar-extraction steps give
\[
t_y=\left(\prod_{i:x_i\ne y_i}y_i/x_i\right)t_x
=(-1)^{|\{i:x_i\ne y_i\}|}t_x.
\tag{1}
\]
For every class $q\in Q$ define the set
\[
L_q=\{0\}\cup\{t_x:x\in q\}.
\]
We verify without any choice that this is a one-dimensional, nonzero subspace and that the sum of the lines is direct.

Fix temporarily a single $x\in X$. On all sequence generators $v\in F^\omega$ define
\[
f_x(v)=
\begin{cases}
\displaystyle\prod_{i:v_i\ne x_i}(v_i/x_i),&
v\in X\text{ and }v\mathrel{E_0}x,\\
0,&\text{otherwise}.
\end{cases}
\]
The product in the first branch is finite. To check multilinearity in one coordinate i, hold all other coordinates fixed. If another coordinate is zero, or if infinitely many other coordinates differ from the corresponding coordinates of x, every value is zero. Otherwise the function of the i-th input $a\in F$ is a fixed scalar times $a/x_i$, including a=0, the fixed scalar being the finite product of the other ratios. Thus the function is coordinatewise F-linear. It factors through a linear functional $\varphi_x:V\to F$, with $\varphi_x(t_x)=1$ and $\varphi_x(t_y)=0$ for $y\in X\setminus[x]_{E_0}$.

In particular $t_x\ne0$. For any particular class q, choose a representative only within this one proof instance. Formula (1), and flipping any one coordinate of that representative, show that $L_q=\{0,t_x,-t_x\}$ is the desired line. If a finite sum of vectors from distinct lines is zero, apply $\varphi_x$ for a representative of any one of those lines. The other summands vanish and the functional is nonzero on that line, so its summand was zero. This proves directness. Together with the spanning property, it proves the decomposition of the original question:
\[
V=\bigoplus_{q\in Q}L_q.
\tag{2}
\]
No simultaneous choice of the representatives of all classes was used in this argument.

## 2. Canonically orientable companion lines

For $x\in X$ define its duplicated sequence
\[
\delta(x)_{2i}=\delta(x)_{2i+1}=x_i\qquad(i\in\omega).
\]
Then
\[
\delta(x)\mathrel{E_0}\delta(y)\quad\Longleftrightarrow\quad x\mathrel{E_0}y,
\]
since each original difference is duplicated in exactly two positions. Consequently
\[
d:Q\longrightarrow Q,\qquad d([x]_{E_0})=[\delta(x)]_{E_0}
\]
is a well-defined injection, defined without selecting representatives.

Let $D=d[Q]\subseteq Q$. The important property is that every class in D has a canonically specified nonzero tensor. Indeed if $x\mathrel{E_0}y$ then their duplicated sequences differ at an even number of positions, so (1) gives
\[
t_{\delta(x)}=t_{\delta(y)}.
\tag{3}
\]
Thus for every $q\in Q$ the tensor
\[
e_{d(q)}:=t_{\delta(x)}\quad(x\in q)
\tag{4}
\]
is a function of q alone, independent of the arbitrary representative x used to verify its definition. Its value is the unique member of the singleton set $\{t_{\delta(x)}:x\in q\}$. Injectivity of d ensures that (4) also defines a function $e:D\to V$. Each value $e_r$ is nonzero and lies in $L_r$.

This resolves the choice problem for all lines indexed by D, not for every line indexed by Q. The next step uses these canonical tensors as companions, rather than trying to orient the remaining lines separately.

## 3. The basis

Let $A=Q\setminus D$ and $R=D\setminus d[A]$. Because d is injective with image contained in D, the pairs of indices
\[
\{q,d(q)\},\qquad q\in A,
\]
are mutually disjoint. Together with the singletons indexed by R they partition Q.

For every $q\in A$ take the following unordered two-element set of vectors in $L_q\oplus L_{d(q)}$:
\[
B_q=\{e_{d(q)}+u:u\in L_q\setminus\{0\}\}.
\tag{5}
\]
This set is well-defined without choosing either of the two nonzero u's: it contains both possibilities. To verify that it is a basis of the two-dimensional summand, for this one q write $u\ne0$ for either nonzero vector of $L_q$. Then
\[
B_q=\{e_{d(q)}+u,\ e_{d(q)}-u\}.
\]
If a linear combination of these two vectors has coefficients $a,b\in F$, it equals
\[
(a+b)e_{d(q)}+(a-b)u.
\]
Since the two summands belong to distinct lines in the direct sum (2), the combination is zero only when $a+b=a-b=0$, which implies a=b=0 because 2 is invertible in F. They also span both e and u, by taking their sum and difference and dividing by 2. Therefore B_q is a basis of this entire two-dimensional block.

For each remaining $r\in R$ use the already defined singleton basis $\{e_r\}$. Finally define
\[
\boxed{
\mathcal B=
\bigcup_{q\in Q\setminus D}\{e_{d(q)}+u:u\in L_q\setminus\{0\}\}
\;\cup\;
\{e_r:r\in D\setminus d[Q\setminus D]\}.
}
\tag{6}
\]
Every set and map in (6) is obtained by separation, replacement, and union from the original data; in particular neither the paired nor the singleton spaces require a choice function. This is a set of vectors in V.

The partition of Q into disjoint pairs and singletons refines (2) into a direct sum of the two-dimensional and one-dimensional blocks just considered. Each block has the specified basis. Every vector in V is a finite sum of vectors in finitely many of these blocks, hence lies in the span of (6). A finite linear relation among (6) splits into finite relations within disjoint blocks by the direct-sum property; independence within every block makes every coefficient zero. Thus (6) is a Hamel basis of V.

This proves the affirmative answer in ZF. $\square$

## 4. Why a basis of simple tensors is a different demand

The following observation makes the distinction in the question's comments precise. It is not an additional hypothesis for the basis construction.

Suppose a Hamel basis consisted entirely of simple tensors $t_x$. By the direct decomposition (2), there would be exactly one such basis vector on each line $L_q$: at most one by linear independence and at least one by spanning. Let
\[
P=\{x\in X:t_x\text{ belongs to this simple-tensor basis}\}.
\]
By (1), flipping any finite even number of signs of x preserves membership in P, whereas flipping any finite odd number interchanges P and its complement.

Such a set P **cannot have the Baire property** in Cantor space X. If P has the Baire property and is nonmeager, it is comeager in some nonempty basic cylinder [s]. Every other cylinder [t] of the same length is the image of [s] by an even finite flip: flip the coordinates where the two given prefixes differ, and if necessary one additional coordinate outside the prefix. Invariance gives that P is comeager in all those finitely many cylinders, hence comeager in X. Thus an invariant Baire-property P is either meager or comeager. However an odd one-coordinate flip is a homeomorphism carrying P to its complement, impossible in either case in the nonempty Baire space X. This use of the Baire theorem for Cantor space requires no choice beyond ZF: given a countable sequence of nowhere dense sets, recursively choose finite extensions avoiding their closures using the explicit enumeration of finite binary strings, and take their union. Finite unions of meager sets are meager in ZF.

Consequently in any model of ZF in which all subsets of Cantor space have the Baire property there is no simple-tensor basis, whereas (6) still supplies an arbitrary basis. A simple-tensor basis amounts to choosing one of the two finite-change parity classes inside each $E_0$ class, rather than necessarily choosing a sequence representative of every $E_0$ class. The category argument above addresses this precise, weaker choice requirement directly.

It is precisely the allowance of non-simple tensors in an ordinary Hamel basis that enables the construction (6).

## Independent AI audit (2026-12-28)

Candidate paper proof, not Lean-verified or peer-reviewed. Verified the original question's algebraic infinite tensor product, specifically finite coordinatewise linearity and arbitrary Hamel bases. The isolating functionals are genuinely coordinatewise linear including zero-coordinate inputs. The repetition map descends to an injection of eventual-equality classes and makes the companion tensor independent of the representative; the pair partition and unordered two-element bases require no Choice. The category obstruction is conditional on the Baire property and concerns only bases of simple tensors. A separate [finite-field extension](FiniteFieldTensorBasisAppendix.md) accompanies this solution (not another independent open question). Direct Hexagon searches for `519805`, `choice free basis`, `Hamel basis`, and `Rüping` found no works, and `infinite tensor product` returned an unrelated operator algebra paper. No prior solution to the stated question was located; priority is not guaranteed.
