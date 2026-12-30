# The maximal nonempty Medvedev degree has a Sigma^0_3-complete index set

Source: Pallen, [On the complexity of Medvedev reducibility](https://arxiv.org/html/2610.32522v1#S4), Open Question 3. We give an affirmative answer by a finite-injury reduction from COF. Candidate complete paper proof; not peer-reviewed or Lean-verified.

Let PA=DNR_2, the effective closed class of binary functions x with x(n)≠phi_n(n) whenever phi_n(n) is defined and belongs to {0,1}, for an acceptable enumeration of partial computable unary functions. This is the representative of the greatest nonempty Medvedev degree 1_s used by the source (up to equivalence). For every c.e. W we uniformly produce a nonempty effective closed X_W containing PA, with
  W cofinite iff PA <=_s X_W.
The reverse X_W <=_s PA always holds by inclusion. Source Proposition 2.11 supplies the Sigma^0_3 upper bound and COF is Sigma^0_3-complete.

## 1. Requirements and initialization

Enumerate all oracle functionals Phi_e. In the coinfinite case we meet each requirement R_e: Phi_e is not a total reduction from X_W into PA. Let m_e(s) be the e-th (starting at zero) least natural number outside the finite stage W_s. On change of m_e reset R_e and all lower priority requirements. A reset ends the current incarnation and discards its protections. At stage s only finitely many e<=s are initialized; introduce new ones with their current marker.

Each incarnation r of R_e has a fresh designated program index k_{e,r}, uniformly in the index of W. By the parameterized Kleene recursion theorem with padding, arrange distinct indices whose programs, on their own input, simulate the construction until that specific incarnation records an action with bit b; then output b, and otherwise diverge. Here is a precise use of self-reference: take a padded uniform computable index allocator for programs that, given an index for the allocator, simulate the entire finite-stage construction using it, waiting for the designated (e,r) action record. The parameterized recursion theorem supplies the allocator's own code, and injective padding yields distinct reserved indices. All stage simulations of phi_n(n) are bounded universal computations, including when n happens to be such a reserved index; this is a finite simulation, not an unbounded recursive call. The construction is uniformly computable.

The only restrictions ever imposed on X_W are genuine observed diagonal restrictions x(n)≠phi_n(n) when the latter is a bit. Imposed restrictions are permanent. Some coordinates may be protected temporarily from having an as-yet-unimposed restriction imposed. Each protected coordinate has one exclusive owner (an incarnation). Releasing a protection immediately permits imposing any already-observed diagonal restriction, *before* any new protection is assigned. At any finite stage there are only finitely many protections and observed computations.

## 2. Stage action

At stage s, dovetail bounded simulations of W and of phi_n(n), recording all newly observed bit-valued diagonal outputs for n<=s. Check initialized markers; if one changes, reset the least such e and all lower requirements, releasing their protections. Every incarnation uses a new index. Impose all observed true restrictions on currently unprotected coordinates.

An incarnation that has not acted is eligible if a finite binary string sigma and bit b have been found such that Phi_e^sigma(k_{e,r}) converges to b (oracle computation uses only the finite string), and sigma is compatible with all currently observed bit-valued diagonal restrictions, even those not yet imposed. Search all strings and bounded computations up to the stage bound, with bounds tending to infinity. Pick the least eligible e, if any.

To act, reset all lower priority requirements, releasing their protections; again impose pending observed restrictions on every unprotected coordinate. The chosen sigma remains compatible because it respected all observed outputs. For every coordinate of sigma not already restricted, protect it by this incarnation unless it already has a higher-priority owner. Any lower owner has just been released. Record action b for this incarnation and mark it acted. By the recursion theorem the program at k_{e,r} will eventually have phi_{k_{e,r}}(k_{e,r})=b. Each incarnation acts at most once.

At each stage enforce the observed restrictions on every unprotected coordinate; in particular perform this enforcement after cancellations and before giving new ownership, including possible reacquisition by the same requirement under a fresh incarnation. The construction enumerates forbidden cylinders for each imposed coordinate, uniformly in W. Thus X_W is a Pi^0_1 class containing PA, since all such restrictions are true DNR restrictions.

## 3. Cofinite case

Assume the complement of W has exactly q elements. For e<q its marker eventually stabilizes, and an induction on e shows that these finitely many requirements eventually have final incarnations: after the last higher reset and action and its last marker change, an incarnation is never reset and acts at most once. For e>=q the marker tends to infinity, hence changes infinitely often and no incarnation of e permanently owns any coordinate.

Suppose phi_n(n) is a bit but the corresponding restriction is never imposed. From the stage it is observed onward, the coordinate must remain protected continuously by one and the same incarnation. Otherwise on release the pending restriction is imposed before any new protection can be made; a coordinate unprotected at observation is imposed immediately. Thus such an owner is permanent, and belongs to one of the finitely many e<q; each final incarnation protects only finitely many coordinates. Consequently only finitely many true diagonal restrictions are omitted in X_W. Nonuniformly in W, hard-code their finitely many correct bits and leave all other coordinates unchanged to obtain a computable functional mapping X_W into PA. Medvedev reducibility only requires existence of such a functional for this fixed class; it need not find the finite patch uniformly from W. Thus PA<=_s X_W.

## 4. Coinfinite case

Every m_e eventually stabilizes. Finite-injury induction on e ensures that after all higher-priority requirements have stabilized (and completed any last action), there is a final incarnation of R_e, never again reset. Each final higher incarnation acts at most once, so eventually no higher action interferes.

If the final R_e acts with sigma and b, all imposed restrictions at the time of action are respected by sigma. All of its coordinates without imposed restrictions are protected forever by itself or a higher-priority incarnation that has already acted and will not be reset. Hence no later conflicting restriction is imposed. The class X_W is specified just by independent true coordinate restrictions, so sigma extends to some x∈X_W. This x has Phi_e^x(k_{e,r})=b=phi_{k_{e,r}}(k_{e,r}), making Phi_e^x either nontotal or not a member of PA. Thus R_e is met.

If the final R_e never acts but Phi_e were a reduction X_W→PA, use any x∈PA⊂X_W. Its computation at the reserved k_{e,r} converges to a bit b with finite oracle prefix sigma. This sigma respects all true diagonal requirements, so its bounded computation becomes permanently eligible once stage bounds are large enough, and once all higher-priority actions stop the least eligible selection must eventually act for e. Contradiction. Thus R_e is met in either case. No functional reduces X_W to PA in the required direction, i.e. PA not<=_s X_W.

## 5. Conclusion and scope

Uniformly from an index of W we have a c.e. enumeration of forbidden basic cylinders, hence an index of the effective closed class in the source coding (standard effective conversion if using computable trees). Sections 3–4 prove a many-one reduction of COF to the index set of degree 1_s. Combined with the upper bound, the latter is Sigma^0_3-complete. In the paper's terminology the maximal nonempty degree therefore has a drop operator, using its own equivalence following Open Question 3; the corresponding open question about all degrees is not claimed solved.

The construction uses standard DNR_2, Kleene recursion and finite-injury methods; no claim of priority for those tools. Current source v1 23 Oct 2026 explicitly leaves this completeness open. WRS actual papers/answers, the TR public question index and exact-term bibliographic search were checked, with no direct matching prior answer. This is bounded priority checking only.
