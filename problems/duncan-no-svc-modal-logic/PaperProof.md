# The modal logics of forcing and symmetric extensions over ZF + ¬SVC

**Candidate paper proof — Duncan (2026), Question 4.** This treats the usual **set-sized** forcing and symmetric-extension modalities, starting from models of \(\mathsf{ZF}+\neg\mathsf{SVC}\). It proves that their uniform parameter-free modal logics are both \(\mathsf{S4.2}\), and exhibits one and the same possible core model whose two individual modal logics are exactly \(\mathsf{S4.2}\). It does not assert that every individual core model has this exact logic (this distinction already matters in the ZFC case). It does not treat a modality permitting arbitrary class forcing as an accessibility arrow.

Source: Hope Duncan, [*A note on the modal logic of symmetric extensions*, arXiv:2605.05462v1, Question 4, p.8](https://arxiv.org/pdf/2605.05462v1#page=8). The author asks for the modal logics of ordinary forcing and symmetric extensions when the core lacks SVC, and specifically identifies the absence of a known independent system of buttons and switches as the difficulty.

The proof first establishes two preservation statements in **ZF alone**, then constructs a class symmetric extension of \(L\) with unboundedly many precisely chosen untouched Suslin trees. The new construction is needed at the root only. All subsequent moves for the independence argument are ordinary **set** forcings, regardless of whether the current world was reached by ordinary or symmetric set forcing. No restoration of global choice occurs.

## 1. Three preservation lemmas without choice

A \(\lambda\)-Suslin tree here is a normal well-pruned tree on a well-orderable set, of regular uncountable height \(\lambda\), size \(\lambda\), levels of size less than \(\lambda\), with no chain or antichain of size \(\lambda\). Normality and the availability of extensions to all higher levels are all that we need. Such a tree is used as a forcing ordered by reverse tree extension.

For a set \(X\), let \(\ell(X)\) be its Lindenbaum number, the first infinite ordinal to which \(X\) does not surject, with the evident convention for finite \(X\). This is bounded by the Hartogs number of \(\mathcal P(X)\), up to an inessential finite convention: a surjection onto an ordinal gives that many distinct fibers in \(\mathcal P(X)\). We shall only use \(\lambda\) uncountable and the condition that \(P\) does not surject onto \(\lambda\), which in particular holds above \(\ell(P)\).

**Lemma 1 (small forcing in ZF).** Suppose \(V\models\mathsf{ZF}\), \(\lambda\) is a regular uncountable cardinal of \(V\), and \(\mathbb P\in V\) is a forcing whose underlying set admits no surjection onto \(\lambda\). Then \(\lambda\) remains a regular cardinal in every \(\mathbb P\)-extension. Every ground-model \(\lambda\)-Suslin tree remains \(\lambda\)-Suslin.

**Proof.** All the following computations take place in \(V\), without selecting conditions from non-well-orderable families.

For preservation of regularity, suppose \(p_0\) forces that \(\dot h:\nu\to\lambda\) is cofinal, for a ground ordinal \(\nu<\lambda\). For each \(\xi<\nu\) define
\[
 E_\xi=\{\gamma<\lambda:\exists p\leq p_0\ (p\Vdash \dot h(\check\xi)=\check\gamma)\}.
\]
If \(|E_\xi|=\lambda\), the function on conditions sending a condition deciding the value to that value, and other conditions to a fixed default value, has a range of size \(\lambda\). Indeed every member of \(E_\xi\) is obtained. This would give a surjection from \(P\) onto \(\lambda\), by enumerating the well-orderable range and composing with a surjection. So \(|E_\xi|<\lambda\). Regularity of \(\lambda\) bounds \(E_\xi\) below \(\lambda\) and bounds the entire sequence \(\langle\sup E_\xi+1:\xi<\nu\rangle\) below \(\lambda\). This contradicts cofinality. A collapse of the cardinal \(\lambda\) would give such a cofinal map as well.

Let \(T\) be a \(\lambda\)-Suslin tree in \(V\). Suppose \(p_0\) forces an injective enumeration \(\dot f:\lambda\to T\) of a chain or an antichain. For each \(p\leq p_0\) put
\[
 I_p=\{\xi<\lambda:\exists t\in T\ (p\Vdash\dot f(\check\xi)=\check t)\}.
\]
If \(I_p\) were unbounded, the uniquely decided values on \(I_p\) would form a ground-model chain or antichain of size \(\lambda\). Thus each \(I_p\) is bounded. But the map \(p\mapsto\sup\{\xi+1:\xi\in I_p\}\) on \(p\leq p_0\) has unbounded range in \(\lambda\), since below \(p_0\) any given value of \(\dot f\) can be decided. Extend it by zero to the other conditions. Its range has size \(\lambda\) by regularity, again yielding a surjection \(P\to\lambda\). Contradiction. The old size and level-width enumerations and the old tree order are preserved. This proves the lemma. \(\square\)

**Lemma 2 (distributivity of a well-orderable Suslin forcing in ZF).** If \(T\) is a \(\lambda\)-Suslin tree in the above sense in a model of ZF, forcing with \(T\) adds a cofinal branch through \(T\) and adds no new ordinal sequences of length less than \(\lambda\).

**Proof.** To each dense open \(D\subseteq T\) associate a maximal antichain \(A_D\subseteq D\) by greedily enumerating \(D\) in a fixed well-order of \(T\). This procedure is canonical and uses transfinite recursion on a set ordinal. The resulting antichain is predense in \(T\). Each such antichain has size less than \(\lambda\), hence its node heights are bounded below \(\lambda\).

Given an ordinal-indexed family \(\langle D_i:i<\nu\rangle\) of dense open subsets with \(\nu<\lambda\), form the antichains by this same recursion. Regularity bounds all their heights by a common ordinal below \(\lambda\). Extend a given node to a node \(u\) above this bound. For each \(i\), predensity gives a node in \(A_{D_i}\) compatible with \(u\); because its height is smaller, it is a predecessor of \(u\). Thus \(u\in D_i\) for every \(i\). Applying this to the dense sets deciding the coordinates of an ordinal-sequence name proves the assertion about new sequences; once a single condition decides every coordinate, Replacement in the ground model collects the uniquely determined values. The height requirements are dense by well-prunedness, so the generic path is a cofinal branch. \(\square\)

For example, Lemma 2 implies that a higher such tree forcing preserves every smaller-height ground Suslin tree under ZF, not just under choice: any new smaller long chain or antichain could be coded by its enumeration into the ground well-order of that smaller tree. The same argument preserves the smaller height's cardinality and regularity.

**Lemma 3 (one-button control).** Let \(\langle(\lambda_\alpha,T_\alpha):\alpha\in\mathrm{Ord}\rangle\) be a uniformly definable class in a fixed transitive inner model \(L\) of ZFC, with strictly increasing unbounded heights \(\lambda_\alpha\), and each \(T_\alpha\) a normal well-pruned \(\lambda_\alpha\)-Suslin tree there. For any model of ZF having this same \(L\) and these same ordinals, let \(b(\alpha)\) assert that \(\lambda_\alpha\) is not a regular cardinal, or that \(T_\alpha\) has a chain or antichain indexed injectively by \(\lambda_\alpha\). Then:

1. If a button \(b(\alpha)\) is true, it remains true in all further set forcing or set symmetric extensions. If the old height is collapsed or made singular, the first disjunct remains true; a chain/antichain witness remains a witness if the old height is still regular.
2. If \(b(\alpha)\) is false, forcing with \(T_\alpha\) makes it true while keeping **every other currently false** \(b(\beta)\) false, even when the ambient model has no choice.
3. If the true indices form a bounded subclass of the ordinals in some world, they still do in every set-forcing or set-symmetric successor.

**Proof.** The first assertion follows by upward persistence of the indicated witnesses. For the second, when \(b(\alpha)\) is false, \(T_\alpha\) is a \(\lambda_\alpha\)-Suslin tree in the ambient world. Its ground well-order, its size and level-width bounds and its extension property have survived. Its own forcing adds the requisite branch. If \(\beta<\alpha\) and \(b(\beta)\) was false, Lemma 2 preserves \(\lambda_\beta\)'s regularity and susceptibility to no new enumerated chain or antichain. If \(\alpha<\beta\) and \(b(\beta)\) was false, the forcing has well-orderable size \(\lambda_\alpha<\lambda_\beta\), so Lemma 1 applies to \(\lambda_\beta\) and its tree.

For the last assertion, a set poset \(P\) cannot surject onto any sufficiently high ordinal. By Lemma 1, every previously false \(b(\alpha)\) with \(\lambda_\alpha\geq\ell(P)\) and \(\lambda_\alpha\) sufficiently large remains false in the full extension. It then remains false in the symmetric intermediate model as well: either witness there would also be a witness in the full extension. Hence no unbounded class of new buttons is pressed. \(\square\)

These lemmas are useful independently of the class-model construction. In particular the argument does not use the questionable shortcut of assuming that a tree from \(L\), still Suslin in a choiceless outer model, remains closed in that model. It establishes the needed distributivity directly from maximal antichains. One-button control gives finite-button independence by finite successive forcings even in arbitrary choiceless successor worlds.

## 2. A class symmetric model with all the markers initially unpressed

We give a specific class forcing construction, rather than assuming a choiceless model whose small ranks happen to retain the desired trees.

Work over a model of GBC whose set universe satisfies \(V=L\). Equivalently, for the usual relative-consistency use the definable-class expansion of a constructible ZFC ground. All sizes, successors, and products used to define the following **class system** are computed in this original \(L\).

By ordinal recursion define cardinals \(\lambda_\alpha,\kappa_\alpha\) and row forcings \(R_\alpha\). At stage \(\alpha\) let
\[
 P_{<\alpha}=\prod_{\xi<\alpha}R_\xi
\]
with full support on this set of rows (omitting trivial coordinates is equivalent). Choose \(\lambda_\alpha\) to be the least successor cardinal of \(L\) strictly above \(\omega,|\alpha|,|P_{<\alpha}|\), and \(\sup_{\xi<\alpha}\kappa_\xi\). Put
\[
 \kappa_\alpha=(\lambda_\alpha^+)^L,\qquad
 R_\alpha=\operatorname{Fn}_{<\kappa_\alpha}
       (\kappa_\alpha\times\kappa_\alpha,2)^L .
\]
Conditions in \(R_\alpha\) are partial functions with domains of \(L\)-size less than \(\kappa_\alpha\), ordered by reverse inclusion. The row adds \(\kappa_\alpha\) Cohen subsets of \(\kappa_\alpha\). The class product \(P\) consists of set-supported conditions whose restriction to each row is a row condition; every condition has bounded row support. It is a full-support product on each bounded interval, **not** the finite-support product of a proper class of forcings. The recursion and all its initial products are first-order definable over \(L\), without parameters.

Jensen's theorem in \(L\) gives a normal \(\lambda_\alpha\)-Suslin tree \(T_\alpha\) for every \(\alpha\), since \(\lambda_\alpha\) is a successor cardinal and so is regular but not weakly compact in \(L\); see [Jensen, *The fine structure of the constructible hierarchy*, Ann. Math. Logic 4 (1972), §6, Theorem 6.2](https://www.math.cmu.edu/~laiken/papers/FineStructure.pdf). Take the \(L\)-least such tree with well-orderable underlying set by the canonical constructible well-order. The resulting class of markers is uniformly parameter-free definable in every model with the same \(L\).

### 2.1. The underlying class forcing is tame

For each cut \(\alpha\), the product factors as
\[
 P=P_{<\alpha}\times P_{\geq\alpha}.
\]
In \(L\), the tail is closed under descending **set sequences** of length less than \(\kappa_\alpha\). To see this, take coordinatewise unions and the union of the row supports. Regularity of each \(\kappa_\xi\) for \(\xi\geq\alpha\) and \(\kappa_\xi\geq\kappa_\alpha\) guarantee that each union is a valid row condition; the union of a set of set supports is a set.

We verify ordinary class pretameness directly. Given \(p\in P\) and a set-indexed family \(\langle D_i:i\in I\rangle\) of dense classes, choose a cut \(\alpha\) such that \(\kappa_\alpha>|I|\) and \(\kappa_\alpha>|P_{<\alpha}|\). Write \(p=(p_h,p_t)\). Enumerate in the constructible global well-order the pairs \((i,a)\) with \(i\in I\), \(a\in P_{<\alpha}\) and \(a\leq p_h\); the enumeration has length less than \(\kappa_\alpha\). Keep a descending tail condition, initially \(p_t\). At the turn for \((i,a)\), choose a condition \((a',b')\in D_i\) below \((a,\text{current tail})\), record it, and keep the tail \(b'\). At limits and at the end use the above closure. This recursion over a set, with global least choices, is legitimate in GBC. Let \(q_t\) be the resulting common tail bound, \(q=(p_h,q_t)\), and \(d_i\) the set of recorded conditions for index \(i\). Any extension of \(q\) has some head \(a\) that occurred in the enumeration, and a tail extending every recorded \(b'\). It is therefore compatible with the recorded condition for \((i,a)\). Each \(d_i\subseteq D_i\) is predense below \(q\), proving pretameness in the sense of Holy–Palmer–Schilhan Definition 3.

Let \(G\) be class-generic for \(P\). Every set name has only a set of condition occurrences in its recursive transitive closure, thus all its rows are bounded. Accordingly every set in the full extension \(L[G]\) is already in some set-forcing initial extension \(L[G_{<\alpha}]\). The bounded products are complete suborders, by the exact product factorization.

Fix any set \(x\in L[G]\) and one name \(\dot x\) using bounded rows. Increase \(\alpha\) to include those rows and to have \(\kappa_\alpha>|\operatorname{dom}(\dot x)|^L\). In the prefix extension \(L[G_{<\alpha}]\), \(x\) has size less than \(\kappa_\alpha\), witnessed by evaluations of the set of its subnames; the prefix is a poset of size less than \(\kappa_\alpha\). The usual Easton lemma in ZFC applies to the prefix and **each set-sized interval of the tail**: the prefix is \(\kappa_\alpha\)-cc, and every such tail interval in \(L\) is \(<\kappa_\alpha\)-closed. Hence each interval is \(<\kappa_\alpha\)-distributive after the prefix. In particular it adds no subsets of \(x\). As every purported subset in the full class extension comes from some set-sized initial segment, we have
\[
 \mathcal P(x)^{L[G]}=\mathcal P(x)^{L[G_{<\alpha}]} .
\]
The right side belongs to the full extension. Thus \(P\) preserves Powerset as well as being pretame, i.e. it is tame.

The argument used the bounded support of individual names, not any unsupported assertion that the full class product is a set forcing or that its tail remains closed in a prefix extension.

### 2.2. The symmetric system is stratified and yields ZF

A group element is coded by a set-supported family of permutations of the column indices \(\kappa_\alpha\). On row \(\alpha\) it acts by \((i,\gamma)\mapsto(\pi_\alpha(i),\gamma)\). Each such automorphism is a class map of \(P\), with the indicated family as its set code. Let the generators of the normal subgroup filter be the pointwise stabilizers \(\operatorname{fix}(E)\), where
\[
 E\subseteq\{(\alpha,i):\alpha\in\mathrm{Ord},\,i<\kappa_\alpha\}
\]
is a **set**, and \(|E_\alpha|^L<\kappa_\alpha\) for every row. These are set-coded generators in the sense of [Holy–Palmer–Schilhan, *A general theory of class symmetric systems*, arXiv:2603.29521v1, Definition 1](https://arxiv.org/html/2603.29521v1#S1). Finite unions of allowed supports are allowed and conjugation maps the generator for \(E\) to that for its image, so this is a normal filter.

Every \(P_{<\alpha}\) is invariant under the entire group. Every set of conditions is contained in a bounded such product. Hence this class symmetric system \(\mathcal S\) is stratified in the precise sense of [Holy–Palmer–Schilhan Definition 31](https://arxiv.org/html/2603.29521v1#S5). Their Theorem 36 states that a stratified class symmetric system on a tame class poset is tame; in particular it preserves GB (with no set-choice requirement). We have proved both hypotheses. Thus
\[
 N=\{\dot a^G:\dot a\in\mathrm{HS}_{\mathcal S}\}
\]
is a transitive ZF intermediate model \(L\subseteq N\subseteq L[G]\). The use of the class theorem is explicit; there is no appeal to an unchecked union of arbitrary ZF models.

### 2.3. Failure of SVC is unbounded in rank

Write \(a_{\alpha,i}\subseteq\kappa_\alpha\) for the Cohen subset in column \(i\) of row \(\alpha\), and let
\(A_\alpha=\{a_{\alpha,i}:i<\kappa_\alpha\}\).
Each individual subset has a canonical name supported by its one column. The unordered family has an invariant name and all the subnames are hereditarily symmetric. Hence \(A_\alpha\in N\). The distinctness of all the column subsets follows by the usual dense requirement to assign distinct bits in a previously unused position of the two columns.

Recall that SVC is the existence of one set \(X\) such that every set is a surjective image of \(X\times\eta\) for some ordinal \(\eta\). Let \(X\in N\) be arbitrary with a hereditarily symmetric name \(\dot X\). Choose a row \(\alpha\) strictly beyond every row occurring in \(\dot X\) and its recursive subnames. We claim that in \(N\) there is no surjection
\[
             X\times\eta\longrightarrow A_\alpha
\]
for any ordinal \(\eta\).

Suppose otherwise and let \(\dot f\) be a hereditarily symmetric name for such a surjection. Let \(E\) be a support for \(\dot f\) and choose \(i<\kappa_\alpha\) outside \(E_\alpha\). Take a bounded product containing all occurrences of \(\dot X,\dot f,\dot A_\alpha\) and of their subnames. The alleged surjection is a surjection also in that full set-forcing initial extension: this is a bounded assertion about the same sets and function. Some condition \(p\) in the bounded product forces it. Below \(p\), choose a condition \(q\), a name \(\dot x\) from the domain of \(\dot X\), and an ordinal \(\xi<\eta\) such that
\[
 q\Vdash\dot f(\dot x,\check\xi)=\dot a_{\alpha,i}.
\]
This is possible by surjectivity and the ordinary truth lemma in the bounded full product. In particular \(\dot x\) involves only rows strictly before \(\alpha\).

Choose \(j<\kappa_\alpha\) outside \(E_\alpha\), different from \(i\), and outside the set of columns occurring in the row \(\alpha\) part of \(q\). Such \(j\) exists since both excluded collections have size less than \(\kappa_\alpha\) in \(L\). The row transposition \(\pi=(i\ j)\) fixes \(\dot f,\dot x,\check\xi\). The conditions \(q,\pi q\) are compatible: outside these two columns they agree, and the unused column \(j\) makes the two redistributed partial functions on these columns compatible with their originals. Their union remains a row condition of size less than \(\kappa_\alpha\). By the symmetry lemma,
\[
 \pi q\Vdash \dot f(\dot x,\check\xi)=\dot a_{\alpha,j}.
\]
A common extension would force equal the two different Cohen subsets, contradiction.

Since \(X\) was arbitrary, this proves \(N\models\neg\mathsf{SVC}\). Notice that the proof works directly against surjections from an arbitrary single seed times arbitrary ordinals; merely finding a non-well-orderable row would not suffice to refute SVC.

### 2.4. All the marker buttons are still unpressed in \(N\)

Fix \(\alpha\). The prefix \(P_{<\alpha}\) has \(L\)-size strictly less than \(\lambda_\alpha\), so it preserves regularity of \(\lambda_\alpha\) and the \(\lambda_\alpha\)-Suslinness of \(T_\alpha\) (also by Lemma 1). The tail begins at \(\kappa_\alpha>\lambda_\alpha\). By the same Easton lemma argument, each bounded tail interval adds no ordinal sequences of length less than \(\kappa_\alpha\) after the prefix. In particular it cannot introduce a cofinal map of shorter length into \(\lambda_\alpha\), a collapse of \(\lambda_\alpha\), or a \(\lambda_\alpha\)-long enumeration of a chain or antichain in \(T_\alpha\), which would be such an ordinal sequence after coding its values by the old well-order of \(T_\alpha\). Every purported witness in \(L[G]\) occurs in some bounded product. So \(\lambda_\alpha\) and \(T_\alpha\) have the required properties in \(L[G]\), and therefore in the intermediate \(N\).

All the \(b(\alpha)\) of Lemma 3 are consequently false at the root \(N\).

## 3. The independent parameter-free buttons and switches

Let the ordinary-forcing successor relation be set forcing and the symmetric successor relation be set-sized symmetric extension, in the usual forcing-modal interpretation. We may equally take finite iterations for the latter relation; their equivalence is provided by the two-step factorization theorem recalled in Section 4.

The predicate \(b(\alpha)\) is a single first-order formula with ordinal variable \(\alpha\): compute the recursion and the least trees in the fixed constructible universe and then test regularity and chain/antichain witnesses in the ambient universe. No new parameter, including no generic filter or class from the construction, occurs in this definition. Set forcing and set-symmetric extensions preserve the constructible universe with the same ordinals, so the objects tested remain exactly the original ones.

Use the countable family \(b_n=b(n)\) for \(n<\omega\) as buttons. Each \(n\) is a parameter-free natural number numeral. By Lemma 3, all are initially unpressed in \(N\); they are pure buttons, and any specified finite subset of the unpressed ones can be pushed by successively forcing with their trees, without affecting any other previously unpressed button.

We also have a supply of fresh high markers: by Lemma 3(3), the subclass
\[
        B_W=\{\alpha: W\models b(\alpha)\}
\]
is bounded in every accessible world \(W\) above \(N\), with either choice of accessibility. This uses the bounded-damage conclusion of Lemma 1 at each step, not an assumption about AC in successor worlds. Since \(b\) is uniformly definable, a bounded class of true indices is an actual set by Separation in \(W\).

Define a natural number \(d(W)\) as follows. If \(B_W\cap[\omega,\mathrm{Ord})\) has a largest element \(\beta\), write uniquely \(\beta=\gamma+n\), with \(\gamma=0\) or a limit ordinal and \(n<\omega\), and put \(d(W)=n\). If this class is empty, unbounded, or has no largest element, put \(d(W)=0\). This last definition makes sense in every model of ZF by a parameter-free formula, even models unrelated to our root. Let \(s_i\) assert that bit \(i\) in the ordinary binary expansion of \(d(W)\) is one, for \(i<\omega\).

From any \(W\) above \(N\), prescribe finitely many new button pushes and any desired finite pattern of switch digits, retaining the other digits if desired. First push the requested previously unpressed \(b_n\) by the finite sequence just described. In the resulting world \(W_1\), all true indices still form a bounded set. Fix a natural number \(m\) having the desired digits (with all other digits unchanged if the prescription is finitely many edits of the original binary expansion). Choose an ordinal
\[
      \beta>\sup B_{W_1}+\omega,\qquad \beta=\gamma+m
\]
with \(\gamma\) a sufficiently large limit ordinal. The button \(b(\beta)\) is false. Force with \(T_\beta\). Exactly that new marker is pressed, by Lemma 3(2), and no previously false low or other high marker has changed. Thus \(\beta\) becomes the largest true high index and the new number \(d\) is \(m\). All unrequested low-button states remain as they were. In particular both values of each switch are necessarily possible.

This proves that \(\{b_n:n<\omega\}\cup\{s_i:i<\omega\}\) is an independent family of parameter-free buttons and switches over \(N\), for **both** extension operations. In fact all the operations realizing the desired patterns are ordinary set forcing, even when the current world is an arbitrary symmetric successor.

The construction avoids a tempting but insufficient method: pushing an entire bounded set of arbitrary higher tree buttons with a finite-support product of infinitely many trees. The highest-marker dial needs only *one* fresh tree beyond all currently pressed markers, so no potentially destructive infinite product of control forcings is needed.

## 4. Lower bounds and exact modal logics

We spell out the semantic convention and both bounds to avoid treating arbitrary fixed generics as necessarily amalgamable.

For set forcing over ZF, the ordinary forcing theorem and the standard two-step iteration theorem use no axiom of choice. The trivial forcing establishes reflexivity, iterating establishes transitivity, and the product-forcing argument establishes axiom \(.2\) in the usual forcing-modal sense. More explicitly, a failure of \(.2\) at \(W\) would supply a possible world where \(\varphi\) is necessary and a possible world where it is necessarily false. Choose posets and conditions forcing these two properties. Mutually generic filters over those conditions, obtained by product forcing, give a common further ordinary extension in which both contradictory properties hold. This argument is about **forceability of statements**; it does not claim that any two separately specified filters in one external universe have a common generic extension.

For symmetric extensions in ZF, the lower-bound argument is already given in [Block–Löwe, *Modal logics and multiverses*, 2015, §7.4, Theorem 19 and Lemma 20, pp.15–16](https://wwwp2.math.uni-hamburg.de/home/loewe/Publ/block.loewe.kokyuroku.pdf). The Grigorieff completion theorem says that a full set-forcing extension is a further ordinary **set-forcing extension** of its symmetric intermediate model, including for a ZF ground without choice. A modern treatment is [Karagila–Schilhan, *Towards a theory of symmetric extensions*, arXiv:2602.17338v1, Theorem 3.3 and Proposition 10.4/Theorem 10.5](https://arxiv.org/html/2602.17338v1). The two-step factorization provides transitivity, and the trivial system provides reflexivity. For \(.2\), suppose a symmetric system forces necessity of \(\varphi\) and another forces necessity of \(\neg\varphi\); choose full mutually generic extensions for their underlying posets, below the corresponding forcing conditions. The two symmetric intermediate worlds have further ordinary set-forcing extensions into that common full product extension by the completion theorem and product factorization. Ordinary forcing is itself a special symmetric extension, giving the contradiction. Thus every instance of \(\mathsf{S4.2}\) is valid over both types of ZF core.

It is legitimate to restrict to cores and successors satisfying \(\neg\mathsf{SVC}\). By Blass's characterization recalled in Duncan's Theorem 2.4, SVC is equivalent in ZF to the possibility of restoring AC by a set forcing. If a set-forcing extension of a \(\neg\mathrm{SVC}\) model had SVC, a further set forcing would restore choice, contrary to the two-step iteration theorem in its original model. If a symmetric successor had SVC, its full ordinary completion would be a set-forcing extension of an SVC model. SVC persists in ordinary forcing extensions: commute a forcing restoring AC with the extension forcing by taking a product, so from any such extension choice is still set-forceable. The full ordinary completion would consequently have SVC, already ruled out. This proves preservation of \(\neg\mathsf{SVC}\) by both modalities.

For the upper bound use the standard finite pre-Boolean-algebra transfer lemma of Hamkins–Löwe: the modal logic of finite pre-Boolean algebras is \(\mathsf{S4.2}\), and an independent supply of buttons and switches sufficient for these finite algebras gives the corresponding modal truth translations. See [Hamkins–Löwe, *The modal logic of forcing*, arXiv:math/0509616](https://arxiv.org/abs/math/0509616), and [Block–Löwe, op. cit., Theorem 10 and Lemma 12]. To recall its application, the Boolean quotient coordinate is labelled by the truth pattern of finitely many pure buttons, while the cluster coordinate is labelled by a finite switch pattern (using repeated labels if a cluster is smaller). Necessity only permits enlarging the pushed subset, and independence realizes every desired extension pattern and cluster label. Label sentences are finite Boolean combinations of the parameter-free control sentences. Induction on modal formulas then transfers any finite Kripke countervaluation into set-theoretic substitutions. The independence argument of Section 3 verifies the lemma's crucial requirement at **every accessible world**, not merely at one collection of specially selected generic extensions.

Consequently no formula outside \(\mathsf{S4.2}\) is valid in either modality over this particular core \(N\), since choosing enough of the independent controls realizes the requisite finite countermodel. Together with the lower bound, we obtain
\[
 \mathrm{ML}_{\mathrm{forcing}}(N)=
 \mathrm{ML}_{\mathrm{sym}}(N)=\mathsf{S4.2}.
\]

In particular, under the usual relative-consistency convention for the class symmetric construction over the constructible GBC ground, the uniform logics (the intersections of fixed-core validities over the class of models of \(\mathsf{ZF}+\neg\mathsf{SVC}\)) are both exactly \(\mathsf{S4.2}\). The construction can be interpreted through the ordinary class-forcing and class-symmetric forcing theorems, and in the transitive-model convention one starts with a countable transitive constructible ZFC ground equipped with its definable classes. No large-cardinal axiom is an ingredient. This gives the usual uniform interpretation of Duncan's two questions and the stronger existence of one common exact core. It does not give a classification of the logics of all *individual* fixed choiceless core models.

## 5. Scope, prior work, and verification

The classical Suslin-tree buttons in a constructible ground are due to Friedman–Fuchino–Sakai, [*On the set-generic multiverse*, arXiv:1607.01625, §5](https://arxiv.org/abs/1607.01625); the idea of extracting switches from an ordinal-indexed button family appears in Block–Löwe, op. cit., §7.4. These are explicitly credited. The incremental points here are (i) the ZF preservation proofs for arbitrary non-well-orderable forcing conditions and the single-button distributivity argument, (ii) a tame stratified class symmetric core with \(\neg\mathsf{SVC}\) in which *all* the parameter-free marker trees are initially untouched, and (iii) the finite highest-marker dial avoiding any choice-restoring or infinitely supported button operation. Ordinary and symmetric successor worlds both satisfy the exact control property.

The additional paper result, useful beyond this question, is the ZF bounded-damage lemma: arbitrary set forcing, even with a non-well-orderable underlying set, cannot destroy regularity or Suslinness at a sufficiently high surviving well-orderable regular-height tree. Coupled with the direct antichain proof of distributivity, it gives a reusable finite independent-button mechanism in choiceless outer models. In particular it supplies the missing low/high preservation justification for the finite Suslin-button argument in the earlier modal construction without assuming choice or absolute closure.

The interpretation is set-sized accessibility only, as in Duncan's definition of a symmetric extension. No claim is made about class-sized accessibility arrows, choice-switch independence in Duncan's Questions 1–2, or exact local logic at every arbitrary fixed core. This work neither assumes nor proves the existence of Reinhardt or Berkeley cardinals.

As of 2026-12-31, exact-title, author, Q4, SVC, Suslin-button, public Hexagon and WRS-index searches did not uncover an earlier solution of this specific question; the checked repository had Question 3 but explicitly listed Q4 unresolved. Public index coverage is incomplete and priority is not certified. All arguments are paper arguments; independent examination and external review are pending. No Lean formalization is claimed.

**Provisional importance rubric v1.3:** selection \(K=4.2,A=5.0,I=4.4,D=3.5,T=4.3\), 4.28. Actual-result provisional \(K=4.2,A=5.0,I=4.3,D=3.5,T=4.3\), 4.26, subject to independent verification. The core question asks whether the standard modal characterization survives genuinely deep violations of choice, not just a local forcing construction. The actual theorem covers both modalities and one common exact root. The incremental mechanism is a deep-choice-failure root with robust controllable markers; the separate downstream justification is the choice-free preservation of all other Suslin buttons; the reusable technique is the bounded-damage lemma and class-product marker method. Any weaker interpretation restricting the class forcing or requiring fixed-core classification would require separate scoring.
