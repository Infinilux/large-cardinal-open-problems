# A proof system in the original syntax of the complement-based relational syllogistics

**Status:** complete paper proof, pending independent review.

This note addresses the separate proof-system question in Kruckman–Moss, [*Exploring the Landscape of Relational Syllogistic Logics*, §4.3](https://arxiv.org/html/1809.00656v2#S4.SS3), [Review of Symbolic Logic 14 (2021), DOI](https://doi.org/10.1017/S1755020320000386). The system has a fixed finite list of rule schemas, including a fresh-definition discharge rule, and works with the original sentences throughout. It does **not** assert a finite bounded syllogistic rule system in the paper's technical sense. The accompanying complexity note is independent of this calculus.

Write $a\le b$ for the original sentence ALL a b, and $a\mathbin{\#}b$ for the original sentence SOME a b. These are abbreviations only. Write $\bar a$ for the complement of a term. For the complement $R$ of a verb relation $r$, write $[R]a$ for the original term $r\,\mathrm{all}\,\bar a$ and $\langle R\rangle a$ for $\overline{[R]\bar a}$. Also write $E(a)$ for the sentence $a\le\bar a$, and $U(a)$ for $\bar a\le a$. Thus $E(a)$ says that $a$ is empty and $U(a)$ says that it is full. These expressions are not extensions of the syntax.

## 1. A conservative temporary definition

For terms $a,b$, the expression $\mathsf M(c;a,b)$ refers to the following six **separate original sentences**, where $c,t,y$ are nouns and $S$ is the complement of a verb relation:
$$
 c\le a,\quad c\le b,\quad U(t),\quad
 a\le[S]y,\quad b\le[S]\bar y,\quad
 \bar c\le\langle S\rangle t.
$$
In every model of this block, $c=a\cap b$. Indeed, the first two inclusions give one direction. A world in both $a$ and $b$ has no $S$-successor, and therefore cannot be in $\bar c$ by the last inclusion.

Conversely, if the four symbols $c,t,y,S$ are fresh, any old nonempty model can be expanded **after duplicating its domain** to the two copies $W\times\{0,1\}$, pulling back the old terms pointwise (pull back every old relation in both coordinates). This pullback preserves the truth of every old term at each copy and hence of every old sentence, existential as well as universal. Set $c=a\cap b$, $t=W\times\{0,1\}$, and $y=W\times\{1\}$. Give each world outside $c$ one $S$-successor of the polarity of $y$ required by whichever of $a,b$ is true there; there is at most one requirement, and either polarity is allowed if neither is true. Give no $S$-successors to worlds in $c$. The empty model, if permitted, itself expands to the empty interpretation, in which all six universals hold. This is the same global clause gadget used in the complexity proof, built from the authors' §4.1 three-literal construction.

Consequently the following is a sound proof rule: from a derivation of an old sentence $\phi$ under additional temporary assumptions $\mathsf M(c;a,b)$, discharge those six assumptions. The four displayed symbols must be fresh for $a,b$, the remaining undischarged assumptions, and $\phi$. In addition one can discharge a temporary $U(t)$ for a fresh noun $t$, since setting $t$ to the whole domain is always possible. Any finite sequence of such definitions can be opened in order, then discharged in reverse. The proof lines for assumptions and conclusions are always individual original sentences; no assertion containing a list of arbitrary length is a sentence of the proof system.

## 2. The rules

The universal part uses assumption, reflexivity and transitivity of $\le$, and replacement of double complementation by identity (in either direction inside any term). It also uses the following schematic rules under the current assumptions; every displayed $\mathsf M$ is shorthand for its six separate premises.

1. From $x\le a$ and $x\le\bar a$, infer $E(x)$. From $E(x)$ infer $x\le a$. From $U(a)$ infer $x\le a$.
2. From $\mathsf M(c;a,b),\,x\le a,\,x\le b$ infer $x\le c$. The two projections $c\le a,b$ are already premises in $\mathsf M$.
3. From $\mathsf M(c;x,a),\,\mathsf M(d;x,\bar a),\,c\le y,\,d\le y$ infer $x\le y$.
4. From $\mathsf M(c;x,\bar y),\,E(c)$ infer $x\le y$.
5. From $a\le b$ infer $[R]a\le[R]b$. From $U(a)$ infer $U([R]a)$.
6. From $\mathsf M(c;a,b),\,x\le[R]a,\,x\le[R]b$ infer $x\le[R]c$.

These rules are pointwise Boolean or ordinary Kripke inclusions using the meaning of $\mathsf M$. For example the last uses the closure of an ordinary box under binary intersections. Together with the two discharge rules of section 1 this is a calculus over the original $\mathcal L_4$ sentences.

For $\mathcal L_{4.5}$ add ex falso from $a\mathbin{\#}b$ and $a\le\bar b$, and the following reductio rule: a subproof from an additional assumption $x\le\bar y$ that derives a pair $a\mathbin{\#}b$, $a\le\bar b$ may discharge that assumption and infer $x\mathbin{\#}y$. These rules are sound because the two kinds of opposed sentences are literal semantic contradictories. The calculus permits ordinary proof weakening and reuse of derivations. The modal monotonicity rule works under assumptions because the assumptions, and hence its premise inclusion, hold globally.

## 3. Completeness by syntactic type elimination

Fix finite premises $\Gamma$ and a query. Read terms in the box notation and use double complement conversion. Of the finitely many subterms take one unsigned representative (noun or box term) for each pair of outer signs; subterms include each operand of a box occurring in this list. Let $D_0$ contain all complete sign assignments on these representatives satisfying each universal premise pointwise. For a type $s$, use temporary binary meet definitions to name its complete conjunction $C_s$. The empty conjunction, if needed, is a fresh full noun. The explicit projections and rule 2 yield the inclusions from $C_s$ to all of its signed terms, and conversely from any $x$ contained in each signed term to $C_s$. A type omitted initially violates some $a\le b$ in $\Gamma$; $C_s\le a$ and $C_s\le\bar b$, transitivity, and rule 1 prove $E(C_s)$.

We use a finite deduction fact. Let $d$ be any term or a temporary name for a finite conjunction of signed terms in this list. If, for every type $s$, either $E(C_s)$ has been derived or $s$ disagrees with a defining sign of $d$, then $E(d)$ is derivable. To see this, split $d$ successively on every unsigned representative via rule 3, always aiming to derive inclusion in $\bar d$. Introduce meet names for the two successors at each split. At each full branch, its named intersection $e$ is contained in $d$ and in every assigned sign by projection and transitivity. If $s$ disagrees with a sign of $d$, $e$ lies in a term and its complement, so $E(e)$. Otherwise rule 2, repeated up the conjunction naming $C_s$, gives $e\le C_s$; previously derived $E(C_s)$ then gives $E(e)$ by transitivity and rule 1. Either way obtain $e\le\bar d$. Apply rule 3 upwards in the finite split tree to obtain $d\le\bar d$. Temporary names may remain open until the end of the whole proof.

Perform the usual decreasing type elimination: at each stage delete a type $s$ if some negative box $\overline{[R]a}$ in $s$ has no target type in the current set whose signs include $\bar a$ and the operands $b_1,\ldots,b_k$ of all positive $R$-boxes in $s$. Assume $E(C_u)$ is already derived for every earlier omitted type $u$. Let $b$ name the meet of $b_1,\ldots,b_k$, and $d$ the binary meet of $b$ and $\bar a$. For $k=0$ use a fresh full noun for $b$. A type agreeing with all defining signs of $d$ is absent by the witness failure, so the finite deduction fact gives $E(d)$. Rule 4 gives $b\le a$. We have $C_s\le[R]b$ by rule 6 iterated through the binary meet definitions, starting from the projections to the positive boxes, or by $U(b)$ and rules 5 and 1 if $k=0$. Rule 5 now yields $C_s\le[R]a$. Since $C_s\le\overline{[R]a}$ is also a projection, derive $E(C_s)$. This gives induction through every round.

For the semantic completeness check, put one world for every surviving type. An $R$-edge goes from $s$ to $u$ exactly when $u$ contains every operand of a positive $R$-box in $s$. Assign noun values according to the types. The fixed-point witness condition yields truth of every negative box, and the edges yield truth of positive boxes, by term induction. Every universal premise holds; each existential premise holds if some survivor contains both signs it demands. This also treats the empty model as in the source when there are no surviving types and no existential requirements.

If this model lacks a required existential premise $a\mathbin{\#}b$, every type agreeing with both signs was eliminated; name $d=a\cap b$, use the finite deduction fact to prove $E(d)$, then obtain $a\le\bar b$ by rule 4 with double complement conversion. Hence contradiction is derivable. Otherwise, if the query is a semantically entailed universal $a\le b$, no survivor contains $a,\bar b$. The same deduction yields $E(a\cap\bar b)$ (with the temporary meet name), and then $a\le b$. This latter case alone covers finite-premise $\mathcal L_4$, since there are no existential premises. Finally, for an entailed existential $x\mathbin{\#}y$, add the hypothetical universal $x\le\bar y$ and rerun the construction. If all existential premises have type witnesses, the resulting model violates the supposed entailment. So a contradiction is derived as above, then the added premise is discharged by reductio. In all cases discharge the temporary definitions in reverse order, leaving only the given premises and original query. The same completeness statement for arbitrary premise sets follows by first-order compactness, using the standard relational translation and allowing the empty model, which can be handled by relativizing to a domain predicate if needed.

The rules are finite **schemas with temporary premises**. This does not show that the finitely many native rules can be chosen boundedly complete, purely syllogistic, or without new symbols in subproofs. Unlike the authors’ enlarged-sentence solution of §4.2, every assumption and every conclusion, including all auxiliary assertions in a subproof, is literally one of the original two sentence forms.

