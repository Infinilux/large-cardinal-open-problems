# A forked-game construction for the second LD inequality

**Status:** new paper-proof candidate, not yet independently checked or fully formalized. Unlike the preceding fixed-point enumeration reduction, this constructs a pair under the original partially non-proper-stage assumptions. The assertion is existential; it does not assert separation for every pair furnished by Theorem 3.6. Full Question 4.2 (freeness) remains open.

## Statement

At the partially non-proper ordinal alpha constructed in Dimonte, *A partially non-proper ordinal beyond L(V_(lambda+1))* (APAL 163 (2012), pp. 1309–1321, [DOI](https://doi.org/10.1016/j.apal.2012.02.003)), there are weakly proper elementary self-embeddings j,k of M=L(E^0_alpha) such that

* j is proper, k is not proper;
* j and k agree on V_lambda;
* some beta<Theta^M satisfies j(beta)=k(beta), and the ordinary k-iteration of beta is cofinal in Theta^M.

It follows that j·j ≠ k·j. Combined with the first inequality argument, the **same constructed pair** has j·k ≠ k·k as well. Neither separation alone establishes freeness.

The new point is to let the opponent choose which type of game to play **after** a common finite prefix is committed. This does not assume an arbitrary non-proper winning position has a proper continuation.

## 1. Source facts and notation

Write E_xi=E^0_xi(V_(lambda+1)), M=L(E_alpha), N=L((E_alpha)^#). Use the stage of Definition 3.4 and Lemma 3.7 of the 2012 article, the same partially non-proper construction invoked in [2019 Theorem 3.6](https://arxiv.org/pdf/1701.01343#page=9). We use these published facts, not freeness or either desired inequality:

1. alpha=Theta^M=Theta^N is regular in N; E_alpha is the union of E_xi for xi<alpha (2012 Lemma 3.7 and Corollary 3.9).
2. Externally cf(alpha)=omega (Lemma 3.12).
3. For every pair xi,eta<alpha, the nonempty set of sharp-friendly elementary maps E_xi→E_eta is a surjective image of V_(lambda+1) in N (Lemma 3.10). Empty fibers can be ignored.
4. The template self-embedding J of N used in Theorem 3.11 comes from an embedding of L(E_(alpha+2)); it fixes lambda, alpha and the designated sharp, has critical sequence kappa_n<lambda, and its bounded stage restrictions are legal sharp-friendly moves in N, preserving the sharp fragments, as in the proof of Theorem 3.11. The hierarchy is read in the same sense as that proof.
5. Coherent chains of these maps through cofinal stages glue and extend to self-embeddings of M by the sharp-friendly extension theorem (Theorem 2.21 and the gluing arguments of Theorems 3.13 and 4.11). For stage ordinal actions use the induced ordinal action, just as in the rules of the original games.
6. At this stage properness is equivalent (for weakly proper representatives) to cofinality of the fixed ordinals below alpha (Lemma 4.12). The weakly proper factorization in [2019 Theorem 2.4](https://arxiv.org/pdf/1701.01343#page=4) preserves the action on E_alpha, hence also below alpha: each such ordinal is the order type of a prewellordering of V_(lambda+1) coded in E_alpha.

The construction is in the original source stage; no extra existence axiom about proper and non-proper embeddings having the same high action is introduced.

## 2. The forked closed game

Define the following single game in N. All ordinal coordinates are below alpha. All maps are from the same family of sharp-friendly maps preserving the sharp fragments used in Definition 3.6 and Theorem 4.11 of the 2012 article. Require stage coordinates strictly increasing where applicable. We may require them to be limit ordinals; the closure club below can be intersected with the club of limits.

**Common prefix.** I first chooses ordinals beta_0<beta_1<beta_2 and two partial maps

    p_1 : E_(beta_0) -> E_(beta_1),
    p_2 : E_(beta_1) -> E_(beta_2),

with p_1 contained in p_2, and p_2(beta_0)=beta_1 in the induced ordinal action. These are precisely the first two extending maps and first orbit link of the original non-proper game. No mode is chosen by I. The low restriction is not prescribed, so both eventual branches will share it.

**Fork.** Only after seeing the entire prefix, II chooses a mode N (non-proper) or P (proper), and an ordinal challenge eta. For the remaining moves II plays ordinal challenges. I loses if at some finite turn no legal response is made. An infinite legal play wins for I, irrespective of whether the stages are cofinal inside N.

* In mode N, continue the original non-proper game with p_i:E_(beta_(i-1))→E_(beta_i), beta_(i+1)>eta, extending maps and p_(i+2)(beta_i)=beta_(i+1). The first orbit link was already fixed in the prefix.
* In mode P, discard the requirement of continuing that orbit. After the prefix, choose self-maps q_n:E_(gamma_n)→E_(gamma_n), with gamma_0>beta_2 and every gamma_n above the immediately preceding challenge; the gamma_n increase, q_0 extends p_2, q_(n+1) extends q_n, and q_(n+1)(gamma_n)=gamma_n. Preserve the same sharp fragments. This is the fixed-marker part of the published proper game, with self-map moves only; the extra moved-ordinal pairs used for obtaining many distinct embeddings are not needed here.

Both branches share the genuine prefix, but there is only one continuation in an individual play. It is important **not** to play the two continuations simultaneously: their stage bounds could interfere.

## 3. II cannot have a winning strategy in N

Assume otherwise. Because II's objective is open and II's moves (a mode bit and an ordinal, or just an ordinal) are well-orderable, use the canonical well-founded attractor on the set of finite positions to choose a definable winning strategy tau in N. More explicitly, begin with I positions at which I cannot move; iterate adding II positions with a successor already in the attractor and I positions all of whose legal successors are already in it. The recursion stabilizes on the set of positions. At an attracted II position choose the least well-ordered move of strictly smaller entry rank. This gives a definable strategy from the game parameters alone. If the initial position is not attracted, its complement is an I non-losing quasistrategy: at I turns it has at least one successor and at II turns all legal successors remain outside the attractor.

We explain why tau has a definable closed unbounded set C of closure ordinals in N, as required by the template argument. For any delta<alpha, consider the finite legal histories all of whose stage and challenge ordinals are <delta. For a fixed tuple of their finitely many ordinal coordinates and mode bits, Lemma 3.10 and finite tuple coding in V_(lambda+1) bound the set of possible map histories by a surjective image of V_(lambda+1). The tau-response ordinals for that fiber are bounded in alpha: otherwise regularity of alpha would make their image have order type alpha, giving a surjection from V_(lambda+1) onto alpha, contrary to Theta^N=alpha. Take the supremum of the fiber bounds over the well-orderable set of finite coordinate tuples from delta and finite mode bits. There are fewer than alpha such tuples, so regularity in N again bounds the supremum. This does not require choosing a simultaneous family of surjections in N. The bound for each fiber is defined directly as the supremum of its response ordinals.

Iterating this bounding operation above any starting ordinal omega many times gives a closure point below alpha, by regularity in N. The closure condition is closed under increasing suprema below alpha, and therefore these closure points form an unbounded closed set C. Intersect with the limit ordinals if necessary. The entire construction is definable from the fixed game parameters, exactly as in the source proof of Theorem 3.11. Thus J(C)=C. Write c:alpha→C for its increasing enumeration. Then

    J(c(i))=c(J(i))  (i<alpha).

This step treats the initial prefix as a finite tuple of maps, so the cardinality bound applies just as for later histories. The extra mode bit adds no cardinality issue.

Now defeat tau with a single template J, as follows. I begins with

    beta_i=c(kappa_i), i=0,1,2,
    p_1=J|E_(beta_0), p_2=J|E_(beta_1).

These satisfy the initial prefix since J(beta_i)=beta_(i+1). All maps are legal by the same sharp-friendliness and bounded-fragment claim as in the source Theorem 3.11.

If II chooses mode N, use the template orbit

    beta_i=c(kappa_i), p_i=J|E_(beta_(i-1))

for every later i. The next beta is a closure point of tau lying strictly above the entire previous tuple of stage ordinals. Earlier II challenges were below the chosen following stages, so all coordinates of the history are strictly below that next beta. Consequently the challenge is smaller than that beta. The rules concerning maps and orbit links follow from J.

If II chooses mode P, instead use

    gamma_n=c(lambda·(n+1)), q_n=J|E_(gamma_n)  (n<omega).

Because each kappa_i<lambda, gamma_0>beta_2. Because J fixes lambda and finite ordinals, it fixes each gamma_n. These ordinals are below alpha since alpha is a regular cardinal greater than lambda in N. The q_n are legal self-maps, extend the common prefix, and certify the previous fixed marker. Again gamma_n exceeds the previous entire tuple, is a tau-closure point, and hence exceeds the challenge.

Thus regardless of the fork chosen by tau, a legal infinite play exists against it. Even if one regards the template play as external to N, a strategy selected from the open-game attractor has decreasing ordinal entry ranks along every complete round. These are true ordinals because N is transitive; an external infinite descending sequence of them is impossible. Thus no internal assumption about the entire template play being a set of N is needed. This is the contradiction. Crucially, the N-mode template's orbit may be bounded in N; cofinality is not part of the internal winning condition. This is exactly the role played by the internal/external distinction in Dimonte's Theorem 3.11.

## 4. Split the one non-losing prefix externally

By §3 the canonical attractor leaves the initial position outside II's winning region. Its complement gives a non-losing quasistrategy for I in N. Choose a single legal common prefix in it. Since II can choose either mode after that prefix, both mode transitions are outside the attractor.

Work now in V, where cf(alpha)=omega. In mode N let II play an external cofinal sequence of ordinal challenges and use the non-losing quasistrategy to choose the responses; finite histories all stay in N, while their external union need not belong to N. In mode P repeat with the same chosen prefix and an external cofinal sequence. Use dependent choice in the ambient ZFC universe, not a cofinal sequence in N. This separately produces two legal cofinal plays extending that identical prefix.

Here is why the self-map-only proper continuation has the same gluing property as the published games. Every element of E_alpha belongs to some stage, and the domains and images of the maps are nested and cofinal; their graph union is defined on all E_alpha. Given any assertion in the sharp language with its finitely many constants from E_alpha and indiscernibles, select a stage containing the constants and then a later map for which the associated fragment is preserved. Equality of the mapped sharp fragments transports the truth of the coded assertion and its negation, with constants mapped by the union. This uses Definition 2.19 (the fragments are restrictions of the actual sharp theory) and the same preservation rule as Definition 3.6, not the assumption that the successive E_stages are elementary submodels of one another. In particular truth with quantifiers relativized to the distinguished constant E_alpha is preserved, so the union is elementary on E_alpha, as well as sharp-friendly. Theorem 2.21 applies to it. The same argument works for each continuation.

By gluing and sharp-friendly extension, the N-branch yields an elementary self-embedding k of M with

    k^n(beta_0)=beta_n  (n<omega),   sup_n beta_n=alpha.

There is no k-fixed ordinal at or above beta_0: for any beta_0≤xi<alpha, some beta_n≤xi<beta_(n+1), and k(xi)≥k(beta_n)=beta_(n+1)>xi. The P-branch yields an elementary self-embedding j of M fixing every gamma_n from its cofinal marker sequence. These fixed markers are certified in the next map, so its fixed points are cofinal below alpha.

Replace the embeddings by their weakly proper representatives, if necessary, via the 2019 factorization; this preserves all their actions on E_alpha and on ordinals below alpha. Lemma 4.12 now gives proper j and non-proper k. The common prefix makes j|V_lambda=k|V_lambda and, exactly as required,

    j(beta_0)=k(beta_0)=beta_1.

This is an existence construction at the given source stage, not the claim that an arbitrary initial fragment has two kinds of continuations.

## 5. Separation of the applications

Suppose j·j=k·j=l. For each xi<alpha the bounded ordinal application identity (see [FirstInequality.md](FirstInequality.md)) gives

    l(j(xi))=j(j(xi)),
    l(k(xi))=k(j(xi)).

If j(xi)=k(xi), these imply j(j(xi))=k(j(xi)): their common agreement set is closed under j.

Start at beta_0, where j and k agree by the common prefix. Induction now gives j^n(beta_0)=k^n(beta_0) for every ordinary finite iterate. Indeed the agreement set is closed under j, and equality at each iterate makes the next j-iterate and k-iterate agree.

The k-orbit is cofinal in alpha by §4. But properness of j supplies a fixed ordinal c with beta_0<c<alpha. Strict monotonicity makes j^n(beta_0)<c for all n. Contradiction. Therefore j·j≠k·j.

For this particular pair there is also a direct proof of j·k≠k·k without any cutoff transport. Supposing the applications agree, write their common value t. The transport equations t(j(xi))=j(k(xi)) and t(k(xi))=k(k(xi)) show that agreement at xi implies agreement at k(xi). Starting at the same beta_0, induction along the cofinal k-orbit again gives identical ordinary j- and k-iterates, contradicting the fixed-point bound for j. Thus both simple inequalities hold for the same pair using only the common-prefix construction and the usual application transport identity.

## 6. Audit boundary

This is a new combined-game paper argument, not an independently peer-reviewed result. The delicate things to verify are the parameter-definability of the mixed game and its strategy, the smallness of bounded histories, that the source gluing extends the proper self-map-only continuation, and that weakly proper factorization preserves the certified ordinal actions. The steps above isolate each issue using the original source facts. The bounded ordinal application identification is inherited from the first inequality proof. The abstract common-orbit contradiction and the logical fork have now been compiled with Lean 4.36.0, warnings as errors, no axioms: [CommonOrbit.lean](../lean/CommonOrbit.lean). This checks the final contradiction and a small logical core, not the mixed game's set-theoretic construction. No freeness claim is made.

中文总结：先让选手 I 固定两种策略公用的头两步，然后才让 II 选择“正规分支”或“非正规分支”。用原文同一嵌入模板和闭无界集，证明 II 无法获胜；外部再从同一个获胜前缀分出两个共尾分支，得到 j 与 k，它们在一个高序数 beta_0 的首次作用相同，但 k 的迭代共尾而 j 的迭代有界。若两种左应用相等，普通迭代被迫完全相同，矛盾。此稿需要独立核查；只是两条简单不等式，不是完整自由性定理。
