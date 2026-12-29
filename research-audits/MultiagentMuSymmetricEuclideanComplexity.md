# A tight bound for multi-agent modal μ-calculus over symmetric and Euclidean frames

**Status:** Complete paper proof, independently checked within this project; pending external peer review.

## Statement and provenance

Let a modal signature have at least two agents. Independently for each
agent, require any subset of seriality (D), reflexivity (T), symmetry
(B), transitivity (4), and right Euclideanness (5). Satisfiability of
closed formulas of the full modal μ-calculus on these frames is
**EXPTIME-complete**. The upper bound is uniform for a finite signature
and its list of requirements as part of the input.

This supplies the tight bound left open in the “Conjectures and Future
Work” paragraph of §7 of Aceto, Achilleos, Anastasiadi, Francalanza and
Ingólfsdóttir, [*Complexity results for modal logic with recursion via
translations and tableaux*](https://lmcs.episciences.org/14031),
LMCS 20(3), 2024, DOI 10.46298/lmcs-20(3:14)2024. Their Table 5 gives a
2EXP upper bound for the multi-agent cases involving B or 5, and
Proposition 2.11 gives the EXP lower bound. The argument below also
gives a direct lower-bound reduction. The assertion concerns
satisfiability on arbitrary frames, not finite-frame satisfiability.

## 1. Realize the frame conditions with regular programs

Start with an arbitrary structure on the same set of worlds, with a
*raw* relation a for each agent. Use a⁻ for its converse, “;” for
composition, “∪” for union, star/plus for reflexive transitive/nonempty
transitive closure, and ?P for the identity test on a propositional
condition P. For each agent define a regular program rₐ as follows.

* If 5 is not required, put A=a∪a⁻ when B is required, and A=a otherwise.
  Without 4 take A and, if T is required, add identity by union.
  With 4 take A⁺, or A* if T is required. These choices always give the
  required conditions and leave every already compliant relation fixed.
* If 5 and T are required, take (a∪a⁻)*. On a reflexive Euclidean
  relation, for xRy, applying 5 to xRy and xRx gives yRx; after symmetry,
  xRy and yRz imply xRz by 5 at y. Hence the original relation was
  already an equivalence relation.
* If 5 and B, but not T, are required, take (a∪a⁻)⁺. A symmetric
  Euclidean relation is transitive by the same latter argument.
  Conversely a symmetric transitive relation is Euclidean. Nonempty
  symmetric path closure therefore has exactly the needed properties
  even at isolated worlds.
* Suppose 5 is required and neither T nor B is required. Introduce a
  fresh independent label R specific to this agent, and put N=¬R.
  Here R labels the potential roots for this agent, not the root of
  the entire pointed model. Write
  ```text
  E = (?N ; a ; ?N) ∪ (?N ; a⁻ ; ?N) ∪ (?N ; a⁻ ; ?R ; a ; ?N).
  rₐ = (?N ; E* ; ?N) ∪ (?R ; a ; ?N).
  ```

  The relation ?N ; E* ; ?N is an equivalence relation on the N-worlds.
  Use this choice of rₐ
  if 4 is not required; when 4 is required, replace the second
  summand by ?R;a;?N;E*;?N. All successors of a given R-world through
  ?R;a;?N belong to one N-class if there are any, since the third
  summand of E connects every two of them. Thus a world in N sees
  precisely its own equivalence class; a world in R sees a subset of
  one class, or sees the whole class in the 4 case, or has no
  successor. No interpreted edge targets R. Right Euclideanness
  follows in both versions, and transitivity follows in the 4
  version.

  Conversely, let a be any actual Euclidean relation and label
  N=ran(a). Each y in N has an incoming edge xay, so yay. An edge
  yaz between points of N then gives zay by applying 5 at y to yaz
  and yay. This establishes symmetry on N, hence also transitivity
  on N. Every pair of successors of a root was already linked
  inside N by 5. Consequently E* restricted to N is exactly the
  original equivalence relation on N, not a larger relation.
  The direct edges from R are unchanged; in the 4 case extending
  them along the N-equivalence relation creates no new edge because
  the original was transitive. So the original relation is recovered
  literally, including the case ran(a)=∅.

These cases cover every combination other than seriality. For each
agent requiring D, use the state condition ⟨rₐ⟩⊤. At the initial
world conjoin the condition

```text
[U*] (∧_{a requiring D} ⟨rₐ⟩⊤),  where U = ∪ₐ(a ∪ a⁻).
```

In any raw model the component reached by U* from the given world is
closed under every raw signed step. All rₐ computations beginning in
this component stay there. Thus we can restrict to that component,
where the displayed condition enforces seriality at *all* its worlds.
An original compliant model satisfies the condition without any
restriction.

Translate each original modal occurrence over a by the rₐ modality,
leaving all atoms, Booleans, variable references and fixed-point
binders unchanged. The fresh root propositions are used only in tests.
For every assignment to the fixed-point variables, induction on the
formula equates the denotation of the translation in the raw model
with that of the original formula over the interpreted relations.
In particular each binder sees pointwise the same monotone operator
on the powerset of the same carrier. Syntactic positivity is unchanged.
By the literal recovery above, this is a satisfiability equivalence,
not just a one-way completion construction.

## 2. The regular-program test has a polynomial-size two-way control graph

We give the automata argument rather than distributing union or
expanding stars into formula text, which could duplicate nested
operands. A formula is stored as its parse graph, with a variable
occurrence pointing back to its binder and with an attached small
program control graph at each modal occurrence.

Use the standard evaluation game for closed modal μ-calculus in
negation normal form. The Verifier chooses at disjunctions and
diamonds, the Falsifier at conjunctions and boxes; variables and
binders have the usual unfold moves. Use maximum-parity convention.
Choose the old variable priorities at least 2 with the standard
ordering and parity. All ordinary syntax nodes other than those
marked by recursion have priority 0.

For a diamond with a regular program p and operand ψ, attach an
ε-NFA for p whose edge labels are positive/negative raw actions,
Boolean propositional tests, or ε. Enter at the start state. The
Verifier chooses NFA moves and, for a raw action, chooses a world
accessible by that signed action. Tests must pass at the current
world and ε moves do not move. At an accepting NFA state the
Verifier may exit to the single original pointer for ψ. A failed
test or a missing chosen edge loses for the Verifier. Set the
priority of every internal modal-gadget state to 1. Thus a run that
stays there forever loses for the Verifier. A box uses the dual
gadget: the Falsifier chooses, an invalid move loses for the
Falsifier, and every internal state has priority 0.

These rules yield the right game even over infinite structures.
A legal finite gadget traversal is exactly a program execution.
Existentially choosing one or universally checking all such finite
traversals gives the intended modality. More formally, a winning
strategy in the original evaluation game lifts by choosing a finite
witnessing traversal for each diamond edge and projecting the
Falsifier's box traversals; an invalid or infinite box attempt is
already won. Conversely, against a winning gadget-game strategy
the Verifier's diamond traversal has to terminate successfully,
and each original box choice can be simulated by a fixed valid
finite traversal. For infinite plays passing through infinitely
many original control occurrences, some original recursion
variable occurs infinitely often: outside their back-edges, each
original syntax move either descends the finite syntax tree or
exits a gadget to its strict operand. Thus priorities 0 and 1 do
not change the winner of any such play. Infinite plays eventually
trapped in one gadget are won exactly as specified. These arguments
also cover ε cycles. Coincident tests or operands need not be
expanded or given additional binders.

Every program rₐ has constant expression size (agent names are
indices); the seriality wrapper has polynomial expression size.
Thompson NFAs for union, concatenation and star have size linear in
the program text, treating tests as atomic tests. Separate intermediate
control states, where necessary, make each movement choice a signed
modal request with a fixed control continuation. The resulting
control graph uses polynomially many states and priorities.

## 3. Bounded branching and the actual time bound

For completeness of the tree search, fix any raw structure where
the start of this control game is winning. Use positional
determinacy of parity games with finitely many priorities, also
on infinite arenas, to take one positional Verifier strategy on
the winning region. Build a rooted raw tree by copying the start
world and then processing each newly created node. At each copy
of a world w, and for each winning existential raw-movement
control state, create at most one child, copying the strategy's
chosen successor at that position. Orient the child edge so that
it realizes the chosen raw action or converse. This construction
can make a new child even when the original move was a self-loop
or happened to return to the world's parent. The projection of
each edge to the original raw model is nevertheless correct in
both directions. All old propositional labels are copied.

The Verifier's positional choices at a copy are implemented by
the chosen child for each movement request and the original
local choices for the other states. The Falsifier's available
raw moves may have been restricted, but all of them project to
genuine original moves, including movement to a parent.
Consequently every compatible play projects to an original
winning play with the same priorities, or the Falsifier runs out
of moves. This shows that a satisfying raw tree of branching at
most the number of control states exists. It need not be finite.
Conversely any such accepting tree gives a raw model directly.

Pad to a full B-ary tree for polynomial B. A label carries the
proposition bits, a presence bit, incoming signed-agent bits,
and for each child slot the same presence and signed-agent bits
as advertised for that child. The root is present and has no
incoming edge. A local well-formedness automaton checks that
absent nodes have no present children and that the advertisements
match the children's bits. It can check each individual bit in
a separate conjunctive branch, with polynomially many checking
states. Each present node interprets raw moves to eligible
children according to the advertisements and to its parent
according to its own incoming flags. A missing child/subedge
is no move, so it contributes false to the existential
disjunction and true to the universal conjunction.

The control graph thus gives a two-way alternating parity
tree automaton with polynomially many states and priorities.
Transitions are positive Boolean formulas over moves to the
parent, current node, and child slots. Each transition at a
fixed input letter has polynomial length. The alphabet is at
most singly exponential: each letter has a polynomial number
of bits. This is the same signed-edge tree presentation as in
the automata construction of Vardi, [*Reasoning about the Past
with Two-Way Automata*](https://doi.org/10.1007/BFb0055090),
ICALP 1998, Theorems 3 and 7–8.

For explicit size accounting, the exponential two-way-to-one-way
step is in the *control* parameters, not exponential in the
already enumerated alphabet. In the strategy/annotation
construction, a local strategy uses polynomially many bits for
the allowed control-state/slot edges. In path annotations one can
record just the extremal priority on a finite segment: concatenate
segments by taking the extremum, and test the same eventual parity.
The finite lists of annotations therefore use polynomially many
bits (one Boolean bit per pair of control states and priority);
their possibilities are at most singly exponential.
The projection word automaton has polynomially many states,
determinization is singly exponential in the control parameters
and keeps a polynomial-size parity index, and the alphabet is
merely enumerated in forming transitions. Explicitly enumerating
the child tuples contributes at most a singly-exponential factor
since B is polynomial. The resulting nondeterministic parity
tree automaton consequently has a singly-exponential transition
table and polynomially many priorities. Its emptiness is a parity
game on that explicit table, solvable in an exponent polynomial
in the number of priorities (in particular in time
N^{O(d)} for N explicit size, d priorities). All these factors
remain 2^{poly(input length)}. This proves EXPTIME membership
without a finite-model assumption and without charging an
exponential cost to an already exponentially expanded formula.

## 4. A direct lower bound for every multi-agent profile

Reduce from unrestricted one-agent modal μ-calculus satisfiability,
which is EXPTIME-hard. Choose two agents a,b in the target.
Use fresh, mutually exclusive tests S,O,I for states, outgoing
edge ports and incoming edge ports. For instance require three
different exclusive codes on two fresh proposition letters.
Use the following program

```text
p = ?S ; a ; ?O ; b ; ?I ; a ; ?S
```

as the source modality. Replace a source diamond by ⟨p⟩ (the
literal nested formula has one copy of its operand); use the
dual for boxes, and conjoin S at the initial world. On any
target model interpret precisely this path relation between
S-worlds. By structural induction including equality of the
fixed-point operators on the S-carrier, a point satisfying the
translation yields a source model at the same point.

To encode any source model, make one S-world for each state.
For every directed source edge e=(u,v) make distinct fresh
ports oₑ,iₑ, marked O and I. Let the a-equivalence class of
the state u contain u, all outgoing ports with source u and
all incoming ports with target u. Let the b-equivalence
classes consist of the two-port pairs {oₑ,iₑ} and each
S-world as a singleton. All unused agents may have identity
relations. Starting at an S-world, the three guarded steps
choose an outgoing port of that world, its unique oppositely
marked partner in its b-class, then the state of the a-class
of that incoming port. Thus the induced relation on states
is exactly the original directed relation, even for loops.
All target relations are equivalences, so the construction
satisfies every allowed subset of the five frame conditions.
The reduction has linear formula size up to names/guard syntax.
This proves the lower bound in every profile and completes the
answer to §7.

As a separate corollary, with one agent requiring B but neither
4 nor 5, use the same guarded three steps with one relation:
make a separate undirected path u--oₑ--iₑ--v for each directed
edge and add self-loops if required by D or T. Loops cannot
cross the mutually exclusive guard types. The lower bound
therefore also applies to the single-agent B/DB/TB/DTB cases;
the upper proof above works for any number of agents. This
corollary is not needed for the published multi-agent question,
and is not claimed here as a new lower bound.
