# A rank-substitution type-omission characterization of strongness

## 1. The question and the theorem

Will Boney, *Model theoretic characterizations of large cardinals*, Israel J. Math. **236** (2020), 133–181, DOI [10.1007/s11856-020-1971-6](https://doi.org/10.1007/s11856-020-1971-6), [arXiv:1708.07561v3, Question 5.5, p. 30](https://arxiv.org/pdf/1708.07561v3#page=30), asks for a **syntactic** property of $L_{\kappa,\omega}(Q^{\mathrm{WF}})$ (or another sublogic of $L_{\kappa,\kappa}$) equivalent to $\kappa$ being $\lambda$-strong, when $\kappa\leq\lambda$. His §5 considers type omission for extenders; Proposition 5.4 establishes an omission criterion for types over certain sets of parameters but explicitly leaves the syntactic characterization open. Theorem 4.7 uses second-order logic instead.

Here is such a property, stated entirely in terms of a substitution operation on sets of sentences and types in a fixed logic. Its auxiliary indices have their prescribed membership and ordinal labels; they are **not** codes for elementary embeddings, extenders, or models of set theory. The property is an omission-transfer principle, not the ordinary assertion that every small subtheory is satisfiable.

**Theorem.** In ZFC, for all uncountable cardinals $\kappa$ and ordinals $\lambda\geq\kappa$, the following are equivalent:

1. $\kappa$ is $\lambda$-strong, in the usual sense: there is an elementary embedding $j:V\to M$ with $M$ transitive, $\operatorname{crit}(j)=\kappa$, $j(\kappa)>\lambda$, and $V_\lambda\subseteq M$.
2. Finitary logic $\mathbb L(Q^{\mathrm{WF}})$ satisfies rank-substitution type-omission transfer at $(\kappa,\lambda)$, as defined below.

Thus even the finitary well-foundedness logic suffices for Question 5.5. In ZFC this is a sublogic of $L_{\kappa,\kappa}$ in expressivity: for an uncountable $\kappa$, its quantifier asserting the well-foundedness of a definable binary relation can be translated by negating existence of an $\omega$-long descending sequence, using countably many variables and a countable conjunction. The same theorem holds if one uses $L_{\kappa,\omega}(Q^{\mathrm{WF}})$ and retains **finite support in the varying rank-labelled constants** in the substitution test. In particular one does not require an arbitrary infinite family of rank constants to be simultaneously substituted by a function belonging to a strongness target. The finitary version already answers the stated disjunctive question.

No regularity or limit requirement on $\lambda$ occurs; $\lambda=\kappa$ is included. This is one explicit syntactic characterization, not a claim that the property is equivalent to an existing standard form of ordinary compactness or uniquely the characterization intended by the question.

## 2. The syntax-only substitution and omission test

This construction can be expressed for two labelled transitive sets $A\subseteq B$ with their inherited membership relation and an ordinalhood predicate, independently of the application to large cardinals. We use
\[
A=V_\kappa,\qquad B=V_\lambda\cup\{\lambda\}.
\]
Both are transitive, and every $z\in y\in B$ belongs to $B$. The extra ordinal label $\lambda$ makes the moved critical point strictly greater than the prescribed strength parameter, including at the endpoint $\lambda=\kappa$. The two indexing structures have only the ordinary binary membership relation, the unary predicate for ordinals, and the labels for elements of $A$ that are to remain unchanged.

Use a purely notational **admissible finite substitution** for a finite set $a\subseteq B$: this is an injective map $s:a\to A$ preserving and reflecting membership and ordinalhood, and fixing $a\cap A$ pointwise. Equivalently its finite labelled atomic diagram agrees with the atomic diagram on $a$: for $y,z\in a$,
\[
 y=z\ \Longleftrightarrow\ s(y)=s(z),\qquad
 y\in z\ \Longleftrightarrow\ s(y)\in s(z),\qquad
 y\in\mathrm{Ord}\ \Longleftrightarrow\ s(y)\in\mathrm{Ord},
\]
and $s(y)=y$ for $y\in a\cap A$. This test makes **no** elementary-satisfaction requirement, even on finite sets, and makes no reference to any set-theoretic embedding or measure. Ordinalhood is a unary label on the index diagrams, not an extra symbol that must be present in the theory under test.

Let $\tau$ be any set-sized finitary core vocabulary. Use fresh constant symbols $d_y$ for $y\in B$ (global language), and separate fresh constant symbols $e_u$ for $u\in A$ (local language). Take any set $T$ of sentences in the global language, each with a finite set $a_\theta$ of varying constants $d_y$ occurring in it. In the finitary logic this restriction is automatic. Take also any set $\Phi$ of formulas $\varphi(x,z)$ in the core language alone, with free variables among the displayed individual variables. Define the local set of sentences
\[
 T^{\rm loc}=\{\theta[d_y\mapsto e_{s(y)}:y\in a_\theta]:\theta\in T,\ s:a_\theta\to A\text{ admissible}\}.
\tag{2.1}
\]
This operation is simply simultaneous substitution of constant symbols in formulas; it does not act on the core vocabulary. For a sentence mentioning no rank constants the empty substitution is included. The test requires **all** admissible substitutions, not a selected tuple satisfying some hidden largeness condition.

For every $\varphi\in\Phi$ and $u\in A$, form the following local one-variable syntactic type over the empty set in the local vocabulary:
\[
 p^{\rm loc}_{\varphi,u}(x)=\{\varphi(x,e_u)\}\cup\{x\ne e_v:v\in u\}.
\tag{2.2}
\]
For every $\varphi\in\Phi$ and $y\in B$, form the global type
\[
 p_{\varphi,y}(x)=\{\varphi(x,d_y)\}\cup\{x\ne d_z:z\in y\}.
\tag{2.3}
\]
These are ordinary sets of formulas. In particular the empty-index case $u=\varnothing$ or $y=\varnothing$ is unambiguous: the type consists of its one positive formula. Omitting it means no element satisfies that formula. All the symbols $e_v$ and $d_z$ used in the types are available by transitivity of the indexing sets. No hypotheses about distinct interpretations of names, underlying domains of structures, or well-foundedness of the structures are part of the substitution principle.

**Rank-substitution type-omission transfer** at $(\kappa,\lambda)$ is the following property of a logic: for every $\tau,T,\Phi$ as above, if $T^{\rm loc}$ has a model simultaneously omitting all the types (2.2), then $T$ has a model simultaneously omitting all the types (2.3).

This is a logical test on arbitrary theories and arbitrary core formulas, built from the finite atomic substitution operation (2.1) and ordinary syntactic omission of types over the empty set with named constants. The same definition makes sense for arbitrary labelled transitive indexing pairs; we specialize it to the two prescribed rank bounds. Local witnesses are not required to be set-theoretic rank structures or embeddings. The membership diagram is used only in a particular instance of the implication in the converse proof.

## 3. From strength to the syntactic property

Assume the elementary $j:V\to M$ in (1), taking a parameter-definable strongness witness, as is usual in the ZFC formulation via set extenders. To be explicit about the set/class issue, one can derive from an amenable strongness witness its set-sized family of finite-seed ultrafilters on $I_a={}^a V_\kappa$ for finite $a\subseteq B$, using the seeds described in (3.1). This is the usual derived set-extender construction (cf. Boney, §5, including Proposition 5.2). Its coherent ultrapower is well-founded by direct evaluation into the original target. The finite-seed predecessor calculation in §5.3 (with the original full embedding in place of the set embedding there) gives the same strength bounds $V_\lambda\subseteq M_E$ and $j_E(\kappa)>\lambda$. The elementary ultrapower map is definable from the set of derived measures, with the usual set-like transitive collapse. Thus one can choose such a definable witness and use Replacement for the renamed language and rank-constant interpretations. This is not an appeal to Replacement for an arbitrary nonamenable class. Let $\tau,T,\Phi$ and a local model $\mathcal A\models T^{\rm loc}$ omitting all its local types be given. Let $g:A\to|\mathcal A|$ send each $u$ to the interpretation of $e_u$ in $\mathcal A$. Encode the constant symbols distinctly as a tagged index family, so that this labelling map and the substitution operation are ordinary sets and set-theoretically definable from the syntactic data. Elementarity transfers the local hypotheses, including the universal quantification over all admissible substitutions, to $M$ for $j(\mathcal A)$, $j(A)=V_{j(\kappa)}^M$, $j(B)$, and the corresponding $j(T^{\rm loc})$ and $j(\Phi)$. Here satisfaction for these logics, and the assertion that a given collection of formulas is omitted, are given by their usual first-order set-theoretic definitions on coded sets.

For every actual $y\in B$, we have $y\in V_{j(\kappa)}^M$. For $y\in V_\lambda$, this follows from $V_\lambda\subseteq M$, transitivity and rank correctness of the inner ZFC model $M$; for the additional label $y=\lambda$, it follows because $\lambda$ is an ordinal of $M$ less than $j(\kappa)$. Thus $j(g)(y)$ exists in $M$.

Define a global model $\mathcal B$ with underlying set $|j(\mathcal A)|$. Interpret each original core symbol $r\in\tau$ by the corresponding $j(r)$ interpretation in $j(\mathcal A)$, discarding other symbols not needed in the global language. Interpret each $d_y$ by $j(g)(y)$. These interpretations form a set in $V$; no assertion is made that the entire set of renamed core symbols or the entire collection of new interpretations belongs to $M$.

For a fixed sentence $\theta\in T$ with finite varying support $a=a_\theta$, the set $j(a)=j``a$ is finite. In $M$ form the finite function
\[
 t_a:j(a)\to V_{j(\kappa)}^M,\qquad t_a(j(y))=y\quad(y\in a).
\tag{3.1}
\]
This belongs to $M$ because all its finitely many entries belong to $M$. It passes the $j$-image of the atomic admissibility tests. Injectivity and the membership test follow from elementarity of $j$ and the transitivity of $M$. Ordinalhood is absolute to $M$ and preserved by $j$. If $j(y)\in j(a)\cap j(A)$, elementarity gives $y\in A=V_\kappa$, and $j(y)=y$, so the fixed-label test holds as well. Its codomain property was checked above. Therefore $M$ regards the sentence obtained by substituting $e_{t_a(j(y))}$ for the varying constants of $j(\theta)$ as an instance of the local theory $j(T^{\rm loc})$. It is satisfied, according to $M$, by $j(\mathcal A)$.

For clarity, the truth of a given $\mathbb L(Q^{\rm WF})$ formula in a structure in the transitive model $M$ is absolute to $V$. This follows by the usual induction on formulas: at a well-foundedness-quantifier occurrence, the relation defined on the structure's actual carrier is the same in both universes by the induction hypothesis. If $M$ regards that set relation as well-founded, it has a rank into the ordinals in $M$, witnessing actual well-foundedness. If $M$ regards it as not well-founded, there is a nonempty subset without a minimal point in $M$, witnessing actual failure. The other quantifiers and Boolean operations are absolute. This also applies to infinitary formulas of a given syntax tree in $M$ by structural recursion, since the sets of immediate subformulas at Boolean nodes are the same. When using $L_{\kappa,\omega}(Q^{\rm WF})$, every Boolean arity of an original formula is $<\kappa$ and is fixed in the following sense: for a set $X$ of fewer than $\kappa$ immediate subformulas, $j(X)=j``X$ by a small enumeration, so induction identifies $j(\theta)$ as exactly the renamed original formula, not one with extra Boolean conjuncts. In finitary logic this is immediate. Substitution (3.1) changes each varying constant to the interpretation $j(g)(y)$ used in $\mathcal B$, while the core vocabulary is just renamed. Thus external truth implies $\mathcal B\models\theta$.

Next fix $\varphi\in\Phi$, $y\in B$, and any $b\in|\mathcal B|$. If $\mathcal B\models\varphi(b,d_y)$, then, by the same formula-renaming and truth-absoluteness argument, $M$ sees that $j(\mathcal A)\models j(\varphi)(b,j(g)(y))$. In $M$ the local type (2.2) with index $y\in j(A)$ and core formula $j(\varphi)\in j(\Phi)$ is omitted. Therefore there is $v\in y$ with $b=j(g)(v)$. Since $B$ is transitive, $v$ is an actual element of $B$, and so $b$ is the interpretation of $d_v$ in $\mathcal B$. It cannot realize (2.3). In particular we do not need the set $j``B$ to belong to $M$, nor do we demand that a single substitution function on all of $B$ belong to $M$. The finite substitutions used for truth and the actual transitivity used for omission are separate. This proves the desired syntactic transfer.

## 4. From the syntactic property to a set-sized strength embedding

Assume the transfer principle for the finitary well-foundedness logic. Choose a limit ordinal $\Theta$ sufficiently larger than $\lambda$ and $\kappa^+$, for example $\Theta>\max(\lambda,\kappa^+)+\omega$, so that $V_\Theta$ contains all finite-index constructions of functions and subsets on $V_\kappa$ indexed by elements of $B$, their sequences of length $<\kappa$, and ordinal-valued functions with range below $\kappa^+$. These rank bounds follow directly from the finite graph coding of functions, and we may freely increase $\Theta$ if needed. In particular $\kappa$, $V_\kappa$, and every member of $B$ are elements of $V_\Theta$.

Take the core vocabulary consisting of a binary relation $E$ and a constant $c_z$ for every $z\in V_\Theta$. Set $\Phi=\{E(x,z)\}$. Add the fresh global rank constants $d_y$ for all $y\in B$. Let $T$ be the following set of sentences:

* the full ordinary first-order elementary diagram of $(V_\Theta,\in,(c_z)_{z\in V_\Theta})$, and the sentence $Q^{\rm WF}xy\,E(x,y)$ (that $E$ is well-founded);
* the complete atomic equality and membership diagram of the constants $d_y$: distinctness for different labels, $E(d_y,d_z)$ when $y\in z$, and its negation otherwise;
* $d_y=c_y$ for $y\in A$;
* $E(d_y,c_{V_\kappa})$ for every $y\in B$;
* $E(d_\lambda,c_\kappa)$.

Every varying support is finite. The local theory $T^{\rm loc}$ has the model $(V_\Theta,\in,(c_z=z)_{z\in V_\Theta},(e_u=u)_{u\in A})$. For the elementary diagram and well-foundedness there is no rank substitution; for the complete atomic diagram any admissible substitution preserves its truth; for $d_y=c_y$ the fixed-label condition applies; for $E(d_y,c_{V_\kappa})$ every substitution value belongs to $V_\kappa$; and for $E(d_\lambda,c_\kappa)$ the ordinalhood test guarantees that $s(\lambda)$ is an ordinal below $\kappa$. Every local type (2.2) is omitted in this actual structure, because every member of $u\in V_\kappa$ is named by an $e_v$ with $v\in u$.

Transfer gives a model of $T$ omitting all corresponding global types. Its $E$ relation is genuinely well-founded and extensional (extensionality belongs to the elementary diagram). Take the Mostowski collapse, with transitive set of values $N$, and henceforth identify the names with their values in this collapse. Its core constants give an elementary embedding
\[
 k:V_\Theta\to N,\qquad k(z)=c_z^N.
\]
The complete equality and membership diagram of the rank constants, together with omission of (2.3), gives by induction on the true rank of $y\in B$ that
\[
 d_y^N=y.\tag{4.1}
\]
Indeed all $d_z^N$ for $z\in y$ are members of $d_y^N$; if there is another member, it would realize the type $\{E(x,d_y)\}\cup\{x\ne d_z:z\in y\}$ which must be omitted. Transitivity of $N$ ensures this argument speaks about every actual member. This applies also to the empty set and the extra ordinal $\lambda$. Consequently $V_\lambda\subseteq N$, $\lambda\in N$, and every $y\in B$ belongs to $k(V_\kappa)$ by the fourth group of axioms. For $y\in V_\kappa$ the third group gives $k(y)=y$. The last group and (4.1) give $\lambda\in k(\kappa)$, so $k(\kappa)>\lambda\geq\kappa$. The latter is an ordinal by elementary transfer from the rank domain (ordinalhood is absolute in transitive sets containing all members of the set in question). Thus the critical point is exactly $\kappa$.

The map $k$ is only defined on the set $V_\Theta$; the next step verifies that it supplies a genuine universe strength embedding, rather than assuming such an extension.

## 5. The finite-seed system, well-foundedness, and preservation of rank

First obtain from $k$ the measure
\[
 U=\{X\subseteq\kappa:\kappa\in k(X)\}.
\]
This is a nonprincipal $\kappa$-complete ultrafilter in $V$: all subsets of $\kappa$ and their sequences of length less than $\kappa$ belong to $V_\Theta$, and $k$ fixes the corresponding indices and all ordinals below $\kappa$. This verifies the usual measure calculations directly by elementarity; $\kappa\in k(\kappa)$ and $k(\alpha)=\alpha$ for $\alpha<\kappa$ give nonprincipality. In particular $\kappa$ is measurable and hence strongly inaccessible, so $|V_\kappa|=\kappa$. We do not assume that $N$ satisfies all of ZFC, has a closure property, or has the correct higher power sets.

### 5.1 The ultrafilters and their maps

For every finite $a\subseteq B$, write $I_a={}^a V_\kappa$ for the set of all functions from $a$ to $V_\kappa$. Put $t_a(k(y))=y$ for $y\in a$, so $t_a$ is a finite function on $k(a)=k``a$ in $N$. The latter is available by transitivity together with the finite-set constructions preserved from the limit rank $V_\Theta$. All $y\in a$ belong to $k(V_\kappa)$ by (4.1) and the membership axioms. Thus $t_a\in k(I_a)$: by elementarity $k(I_a)$ is $N$'s set of functions on $k(a)$ into $k(V_\kappa)$, and functionhood with this finite domain and specified codomain is absolute for $t_a$. Define
\[
 E_a=\{X\subseteq I_a:t_a\in k(X)\}.
\tag{5.1}
\]
These are actual ultrafilters in $V$, with $\kappa$-completeness obtained from small intersection computations in $V_\Theta$ and the fixed indices, just as for $U$. For $a\subseteq b$, projection of a function in $I_b$ to $a$ is a set map in $V_\Theta$ and its image under $k$ takes $t_b$ to $t_a$. Consequently
\[
 X\in E_a\quad\Longleftrightarrow\quad \{s\in I_b:s\upharpoonright a\in X\}\in E_b.
\]
All witnesses used here are sets of rank below $\Theta$: finite domains $a$ have elements of rank at most $\lambda$, ranges lie in $V_\kappa$, and function graphs, power sets for the ultrafilter tests, and $<\kappa$-sequences add only finite coding rank or the given fixed ordinal-index bounds. The choice of $\Theta$ leaves the required margin.

Use this coherent family in the standard finite-support ultrapower. A representative is $[a,f]$ for finite $a\subseteq B$ and $f:I_a\to V$; compare two representatives on $I_{a\cup b}$ by their pullbacks along restriction. Equality means equality on an $E_{a\cup b}$-large set, and membership is tested the same way. Coherence makes this well-defined and gives a directed system of ultrapowers. Łoś's theorem for first-order formulas holds: use the union of the finitely many supports of the parameters, and for an existential witness choose coordinate witnesses on the large set, using set-sized Collection and Choice in $V$. The converse follows by including the support of a proposed witness. This is the usual coherent finite-support system from Boney §5, here with the direct well-foundedness verification below rather than the assumption that (5.1) is already a well-founded extender. The diagonal class map is elementary. Its target relation is extensional. It is set-like: for a predecessor of $[a,f]$, pass to an enlarged finite support containing $a$ and the predecessor's support, and replace its representing function away from the membership-large set by a fixed value. The altered function has range contained in the fixed set $\bigcup\operatorname{ran}(f)\cup\{\varnothing\}$. There are only set many finite supports and set many such functions. Thus the predecessors of each equivalence class have a set of representative witnesses.

### 5.2 Well-foundedness, including singular $\lambda$

A potential difficulty at a singular strength parameter is that the transitive target $N$ might not contain every sequence of rank seeds. We use only finite seed evaluations and do not require such closure.

Suppose there were an infinite descending membership sequence of classes $[a_n,f_n]$ in the coherent ultrapower, indexed by $n<\omega$. By applying the ordinary rank function to the representing values, obtain ordinal-valued functions $g_n(s)=\operatorname{rank}(f_n(s))$ on $I_{a_n}$ with
\[
 \{s\in I_{a_n\cup a_{n+1}}:g_{n+1}(s\upharpoonright a_{n+1})<g_n(s\upharpoonright a_n)\}\in E_{a_n\cup a_{n+1}}.
\tag{5.2}
\]
Each $I_{a_n}$ has size at most $\kappa$ since $a_n$ is finite and $|V_\kappa|=\kappa$. Hence $R=\bigcup_{n<\omega}\operatorname{ran}(g_n)$ is a set of ordinals of cardinality at most $\kappa$. Replace each $g_n$ by its image $g'_n$ under the increasing enumeration collapse of $R$ to its order type $\eta<\kappa^+$. This preserves all inequalities in (5.2). Each resulting $g'_n$ is now a set in $V_\Theta$ (finite support and values below $\kappa^+$), even if the original $f_n$ and $g_n$ had arbitrarily high rank. The comparison sets and restrictions in (5.2) for the new functions are likewise in $V_\Theta$.

Evaluate the two new functions in (5.2) under $k$ at the finite seed $t_{a_n\cup a_{n+1}}$. By (5.1) and the restriction coherence, the actual ordinals
\[
 \beta_n=k(g'_n)(t_{a_n})\in N\cap\mathrm{Ord}
\]
satisfy $\beta_{n+1}<\beta_n$ for every $n$. Here we use transitivity of $N$ and elementarity of $k$ for the relevant ordinal and function-evaluation formulas. This is impossible in $V$. Notice that the sequence of $\beta_n$ need not itself belong to $N$: the external contradiction uses the existence of the individual ordinals, not any closure of $N$ under countable sequences.

Therefore the coherent ultrapower has no external infinite descending membership sequence. Since it is set-like and extensional, in ZFC it has a well-founded transitive class collapse: one may take the predecessor closure of each element by iterating the set predecessor operation, apply set Mostowski collapse there, and the resulting local collapses agree by the uniqueness theorem. Denote the collapsed model by $M_E$ and the elementary class embedding by $j_E:V\to M_E$.

### 5.3 Identifying the named rank and critical point

For $y\in B$, define a canonical representative
\[
 q_y=[\{y\},s\mapsto s(y)].
\]
Every representing function for a $q_y$ belongs to $V_\Theta$ and its $k$-evaluation at $t_{\{y\}}$ is exactly $y$. In particular the $q_y$ are pairwise distinct. Whenever $z\in y\in B$, the comparison test (5.1) shows $q_z\in q_y$ before collapse.

Conversely let $[a,f]\in q_y$. Put $b=a\cup\{y\}$. On an $E_b$-large set of indices we have $f(s\upharpoonright a)\in s(y)$. Replace this pullback by a function $f':I_b\to V_\kappa$ agreeing on that large set and with default value $\varnothing$ elsewhere. Such an $f'$ represents the same class because the altered indices are negligible; it is now an actual function in $V_\Theta$. The true membership-large set for $f'$ and the projection $s\mapsto s(y)$ is in $V_\Theta$ as well. By (5.1), $k(f')(t_b)=z$ is an actual member of $y$. Transitivity of the indexing set gives $z\in B$. On the enlarged support $b\cup\{z\}$, after applying $k$ both the pullback of $f'$ and the projection serving $q_z$ have the same value $z$ at the finite seed. The equality set thus belongs to the corresponding ultrafilter by (5.1), so $[a,f]=q_z$.

We have proved the exact predecessor equality
\[
 \{r:r\in q_y\}=\{q_z:z\in y\}\qquad(y\in B).
\]
Consequently well-founded induction on $y$ identifies the transitive collapse of $q_y$ with $y$ itself. It follows that $B\subseteq M_E$, in particular $V_\lambda\subseteq M_E$.

The diagonal embedding $j_E$ fixes ordinals below $\kappa$: for any $\alpha<\kappa$, a representative lying below the diagonal class of $\alpha$ can be made a function into $\alpha$ on the appropriate finite support, and by $\kappa$-completeness that function is constant modulo its ultrafilter. Induction gives $j_E(\alpha)=\alpha$. Finally $k$-evaluation of the projection for $q_\lambda$ gives $\lambda\in k(\kappa)$, by §4. The same comparison using the diagonal constant function of value $\kappa$ (represented on the empty support, or any enlarged support) in (5.1) says $q_\lambda\in j_E(\kappa)$ before collapse. After collapse it says $\lambda\in j_E(\kappa)$, so $j_E(\kappa)>\lambda\geq\kappa$. Thus $\operatorname{crit}(j_E)=\kappa$ and $j_E$ witnesses the precise strength in (1). In particular, the proof gives strict inequality even when $\lambda=\kappa$ or $\lambda$ is a successor ordinal; no iteration at the endpoint or assumption that $V_\lambda$ itself is a member of the original transitive set target has been used.

## 6. Predicate preservation and a Woodin-cardinal application

The substitution property is a construction on finite *relational* diagrams. Adding one more unary label therefore gives a useful extension of the same argument, rather than changing the logic or assuming a stronger kind of input model.

Fix $R\subseteq B=V_\lambda\cup\{\lambda\}$. In (2.1) add just one atomic admissibility test:
\[
 y\in R\quad\Longleftrightarrow\quad s(y)\in R\cap A\qquad(y\in a),
 \tag{6.1}
\]
leaving the syntax of the types, the arbitrary core vocabularies and formulas, and the rest of the scheme unchanged. Call the resulting property the $R$-labelled rank-substitution type-omission transfer. It is equivalent to the existence of a witness $j:V\to M$ to $\lambda$-strength of $\kappa$ with the additional equality
\[
 j(R)\cap B=R.
 \tag{6.2}
\]

For the forward implication, the finite function (3.1) passes the added test in $M$: the $j$-image of the label $y\in R$ is $j(y)\in j(R)$, which is equivalent by elementarity, and the substituted value $y$ belongs to $j(R)\cap j(A)$ iff $y\in R$ by (6.2) and the verified codomain condition. The syntactic transfer proof is otherwise identical. If replacing the witnessing embedding by the derived set-extender embedding as in §3, equality (6.2) is preserved by its canonical rank-name evaluations into the original target, exactly as in the calculation below. So the definable-witness choice causes no loss of the label agreement.

For the reverse implication choose $\Theta$ as in §4, with $R\in V_\Theta$ (indeed $R$ is a subset of $B$). To the same testing theory add the literal
\[
 E(d_y,c_R)\text{ if }y\in R,\qquad \neg E(d_y,c_R)\text{ if }y\notin R,
 \tag{6.3}
\]
for every $y\in B$. Every local substituted instance of (6.3) is true in the same local rank model, precisely because of (6.1). The resulting set embedding $k$ and its finite-seed ultrapower therefore have all the properties proved in §§4–5, and $k(R)\cap B=R$ by (4.1) and (6.3). For every $y\in B$, the comparison between the canonical representative $q_y$ and the diagonal representative of $R$ is evaluated on the finite support $\{y\}$ using (5.1). It gives, in the transitive collapse,
\[
 y\in j_E(R)\quad\Longleftrightarrow\quad k(s\mapsto s(y))(t_{\{y\}})\in k(R)
 \quad\Longleftrightarrow\quad y\in k(R)
 \quad\Longleftrightarrow\quad y\in R.
\]
Both the projection function and the constant function of value $R$ are in $V_\Theta$, so this comparison is legitimate. This proves (6.2) for the obtained genuine universe embedding.

For a concrete application, take the standard characterization of a Woodin cardinal $\delta$ by predicate-strength: for every $S\subseteq V_\delta$ there is a cardinal $\kappa<\delta$ which is $\alpha$-strong for $S$ for every $\kappa<\alpha<\delta$; the latter means $\operatorname{crit}(j)=\kappa$, $j(\kappa)>\alpha$, $V_\alpha\subseteq M$, and $j(S)\cap V_\alpha=S\cap V_\alpha$. This is precisely Boney–Dimopoulos–Gitman–Magidor, *Model theoretic characterizations of large cardinals revisited*, Trans. AMS 377 (2024), 6827–6861, [DOI 10.1090/tran/9067](https://doi.org/10.1090/tran/9067), Definition 2.3(1),(3) ([authors' PDF, pp. 4–5](https://victoriagitman.github.io/files/LargeCardinalLogics.pdf#page=4); [arXiv:2202.00549](https://arxiv.org/abs/2202.00549)).

**Corollary.** An uncountable cardinal $\delta$ is Woodin if and only if for every $S\subseteq V_\delta$ there is an uncountable cardinal $\kappa<\delta$ such that, for every ordinal $\lambda$ with $\kappa\leq\lambda<\delta$, the finitary well-foundedness logic has the $R$-labelled rank-substitution type-omission transfer at $(\kappa,\lambda)$ for
\[
 B_\lambda=V_\lambda\cup\{\lambda\},\qquad R=S\cap B_\lambda.
\]

For the forward implication, $\delta$ is a limit ordinal (indeed Woodin cardinals are inaccessible), so $\lambda+1<\delta$ even when $\lambda$ is a successor ordinal. Use the predicate-strength witness at $\lambda+1$, which exists since $\kappa<\lambda+1<\delta$. It satisfies the ordinary strength requirements at $\lambda$ and $j(S)\cap B_\lambda=S\cap B_\lambda$ because $B_\lambda\subseteq V_{\lambda+1}$. Also $B_\lambda\subseteq j(B_\lambda)$: the target's rank $V_{j(\lambda)}^M$ contains $B_\lambda$, since $j(\lambda)\geq j(\kappa)>\lambda+1$ and all members of $B_\lambda$ are present in $M$. By elementarity $j(R)=j(S)\cap j(B_\lambda)$, whence $j(R)\cap B_\lambda=R$. Thus the labelled principle holds.

Conversely, for every $S$ choose the given $\kappa$. For each $\kappa<\lambda<\delta$ use the embedding $j_E$ obtained from the labelled principle. Since $j_E(\kappa)>\lambda$, we again have $B_\lambda\subseteq j_E(B_\lambda)$: all members of $V_\lambda$ belong to $M_E$, are of true rank below $\lambda\leq j_E(\lambda)$, and the ordinal $\lambda$ itself has rank $\lambda<j_E(\lambda)$. The embedding is defined on the universe, so even if the original set $S$ was not in the preparatory rank $V_\Theta$, the equality $R=S\cap B_\lambda$ transfers to $j_E(R)=j_E(S)\cap j_E(B_\lambda)$. The labelled theorem gives $j_E(R)\cap B_\lambda=R$, hence
\[
 j_E(S)\cap B_\lambda=j_E(S)\cap j_E(B_\lambda)\cap B_\lambda=R=S\cap B_\lambda.
\]
Restrict this equality to $V_\lambda$. Together with ordinary $\lambda$-strength, this is exactly the standard predicate-strength witness at $\lambda$. This holds for every $\kappa<\lambda<\delta$, with the same $\kappa$, so the cited Woodin characterization applies.

This is a direct application of the **same** finite substitution syntax to one additional unary label. It is not the first logical characterization of Woodin cardinals: the cited BDGM paper, Theorem 3.7, establishes a characterization by transitive Henkin structures, full and correct up to the requested rank, for arbitrary abstract logics. The present version uses ordinary models of finitary $\mathbb L(Q^{\rm WF})$ and the prescribed indexed type-omission implication; it differs in the form of the logical test. We make no claim that those schemes are equivalent as properties of arbitrary logics, or that this corollary answers a second open question from that paper.

## 7. Relation to previous characterizations and scope

This construction is motivated by Boney's original §5: his Proposition 5.2 analyzes rank-layered extenders, and his discussion after Proposition 5.3 explicitly uses a second family of rank names and types to force an actual rank segment into a target. Those are credited ingredients. Rather than use an extender-dependent hypothesis about types over parameter sets (Proposition 5.4), the property here is a single syntactically specified operation (2.1) on an arbitrary theory and simultaneous syntactic omission of the rank-labelled types (2.2). No elementary embedding, measure, ultraproduct, or class of set models appears in its definition. The distinction between the arbitrary core vocabulary and the finitely substituted rank names lets a given strongness embedding provide every required finite substitution individually, while transitivity handles type omission. That avoids falsely requiring a strongness embedding to carry the entire long sequence of rank labels as an element of its target. The extra ordinal label handles strict strength at every height. The converse gives an explicit well-foundedness proof of the derived finite-seed system rather than assuming countable closure or full ZFC in a set-sized target.

The main conclusion claimed is this characterization of the usual $\lambda$-strong property by a rank-indexed syntactic transfer principle, with the labelled predicate-strength and Woodin applications in §6. It is not a new ordinary $\kappa$-compactness characterization by arbitrary small subtheories, nor a characterization of all extenders or $C^{(n)}$-strength, and the Woodin application does not replace earlier Henkin results. Because Question 5.5 requests a syntactic property and does not prescribe the ordinary Benda-style scheme, the stated rank-substitution scheme falls in its requested scope; it is offered as one precise answer, not as evidence that every broader meaning of syntactic compactness is equivalent.

Prior checks: the question is present in both the current arXiv v3 and the author's [PDF, p. 30](https://people.math.harvard.edu/~wboney/papers/BoneyMTLC.pdf#page=30). Boney–Dimopoulos–Gitman–Magidor, *Model-theoretic characterizations of large cardinals revisited* (Trans. AMS, 2024) concerns Woodin, virtual large cardinals and related notions. Boney–Osinski, [*Model-theoretic characterizations of large cardinals (Re)$^2$visited*, arXiv:2505.15574](https://arxiv.org/abs/2505.15574), §3 uses Henkin-model compactness for stronger sort logic and $\Pi_n$-strongness, and §4 derives a huge-cardinal type-omission characterization for the well-foundedness logic. Neither discussed result is the specific ordinary $\lambda$-strong characterization proved here. Gitman–Osinski's *Upward Löwenheim–Skolem–Tarski numbers for abstract logics*, APAL 176 (2025), 103583, [DOI 10.1016/j.apal.2025.103583](https://doi.org/10.1016/j.apal.2025.103583), Theorem 5.4, credits Magidor and proves ordinary strong compactness of $\mathbb L(Q^{\rm WF})$ corresponds to $\omega_1$-strong compactness; it does not concern the rank-substitution type-omission transfer. Targeted searches for the original numbered question, `syntactic strength type omission extender`, and `rank substitution type omission strong cardinals` yielded no matching published solution. Direct Hexagon Mathematics searches using `Boney question 5.5 strong cardinals`, `Model theoretic characterizations of large cardinals 1708.07561`, `rank substitution type omission strength`, and `syntactic characterization lambda strong cardinals` each returned zero matching works. The repository tree at main commit `a368c2b779e48e7086391a0a332be7d06105cadf` (4561 entries, not truncated) and its question index were checked. This is a bounded search, not a guarantee of novelty. The current repository already contains work on rank-indexed sort logic (different DKO questions and $C^{(n)}$-extendibility) and huge type omission, not this particular syntactic property.

Candidate paper proof; independent internal mathematical and prior-art review completed. No Lean verification, external peer review, or global priority claim is made.
