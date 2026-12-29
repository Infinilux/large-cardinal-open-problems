import PFADerivedModelCore
import PFAWadgeGame

/-!
# Θ-bound without the non-LSA hypothesis: proof over explicit interfaces

The paper statement is: if κ is a limit of Woodin cardinals and the ground
satisfies CP(κ⁺, cf κ), then the new derived model has Θ < (κ⁺)ᴠ. In particular,
this applies under PFA when cf κ = ω. The Lean theorem below formalizes the
argument *relative to the listed forcing, determinacy, Solovay, and covering
interfaces*. It does not construct the new derived model in Lean or prove
the classical set-theoretic inputs. In particular, the bounded-name and
internal-table inputs in `OrbitInput` are not machine-verified here.
-/

namespace PFADerivedModel.Theta

abbrev Real := Wadge.Real
abbrev RealSet := Real → Prop

universe u v w a b

variable {I : Type u} {Val : I → Type v}
variable {Second : Type w} {Tail : Type a}

/-- `Family` denotes sets of reals in the derived model. `InDTable` says that
the relevant joint sequence of codes lives in it, not just in the ambient V[G]. -/
structure OrbitInput (g : (i : I) → Val i) (Family : RealSet → Prop)
    (InDTable : (Nat → Real → Prop) → (Nat → Real → Real) → Prop) where
  condition : ((i : I) → Val i) → Prop
  through : condition g
  decodes : Real → ((i : I) → Val i) → Prop
  sectionSet : ((i : I) → Val i) → RealSet
  target : RealSet
  targetInD : Family target
  second : Second
  tail : Tail
  evaluateName : ((i : I) → Val i) → Second → Tail → Real → Real
  forcesReduction : ∀ h, FiniteEdit g h → condition h →
    ∀ z, sectionSet h z ↔ target (evaluateName h second tail z)
  pick : Nat → (i : I) → Val i
  pick_ok : ∀ n, FiniteEdit g (pick n) ∧ condition (pick n)
  pick_total : ∀ h, FiniteEdit g h → condition h → ∃ n, pick n = h
  tableInD : InDTable (fun n c => decodes c (pick n))
    (fun n => evaluateName (pick n) second tail)
  code : Real
  code_ok : decodes code g
  code_unique : ∀ h, decodes code h → h = g

structure RealPairing where
  pair : Real → Real → Real
  left : Real → Real
  right : Real → Real
  left_pair : ∀ c z, left (pair c z) = c
  right_pair : ∀ c z, right (pair c z) = z
  continuous_section : ∀ c, Wadge.Continuous (pair c)

def invariant {X : Type b} (F : ((i : I) → Val i) → X) : Prop :=
  ∀ g h, FiniteEdit g h → F g = F h

def join {g : (i : I) → Val i} {Family InDTable}
    (L : OrbitInput (Second := Second) (Tail := Tail) g Family InDTable)
    (p : RealPairing) (h : (i : I) → Val i) : RealSet :=
  fun r => OrbitJoin h L.condition L.decodes L.sectionSet (p.left r) (p.right r)

/-- Construct the parameter set from every code, not from a chosen code for
each orbit member. The enumeration is used only to prove membership in D. -/
theorem build_join {g : (i : I) → Val i} {Family InDTable}
    (L : OrbitInput (Second := Second) (Tail := Tail) g Family InDTable)
    (p : RealPairing)
    (imageClosure : ∀ codes eval target,
      InDTable codes eval → Family target →
      Family (fun r => ∃ n, codes n (p.left r) ∧ target (eval n (p.right r)))) :
    Family (join L p g) ∧ invariant (join L p) ∧
      Wadge.Reduces (L.sectionSet g) (join L p g) := by
  have eqTable : join L p g =
      (fun r => ∃ n, L.decodes (p.left r) (L.pick n) ∧
        L.target (L.evaluateName (L.pick n) L.second L.tail (p.right r))) := by
    funext r
    exact propext (orbitJoin_one_name g L.condition L.decodes L.sectionSet
      L.target () () (fun h _ _ => L.evaluateName h L.second L.tail) L.forcesReduction L.pick
      L.pick_ok L.pick_total (p.left r) (p.right r))
  refine ⟨?_, ?_, ?_⟩
  · rw [eqTable]
    exact imageClosure _ _ _ L.tableInD L.targetInD
  · intro h k e
    funext r
    exact propext (orbitJoin_invariant e L.condition L.decodes L.sectionSet
      (p.left r) (p.right r))
  · refine ⟨p.pair L.code, p.continuous_section L.code, ?_⟩
    intro z
    change L.sectionSet g z ↔ OrbitJoin g L.condition L.decodes L.sectionSet
      (p.left (p.pair L.code z)) (p.right (p.pair L.code z))
    rw [p.left_pair, p.right_pair]
    exact (orbitJoin_section g L.condition L.through L.decodes L.sectionSet
      L.code L.code_ok L.code_unique z).symm

/-- The internal countability and lifting steps for a definably selected family
of surjections. No countability of arbitrary external sequences is assumed. -/
structure Surjections (Stage : Type w) (Ord : Type a)
    (lt : Ord → Ord → Prop) (Small : (Ord → Prop) → Prop)
    (stageReals : Stage → Real → Prop) where
  map : Ord → Real → Option Ord
  total : ∀ v x, lt x v → ∃ r, map v r = some x
  range : ∀ v r x, map v r = some x → lt x v
  exhaust : ∀ r, ∃ i, stageReals i r
  entrySmall : ∀ i v, Small (stageImage stageReals map i v)
  ordSequenceInD : (Nat → Ord) → Prop
  realSequenceInD : (Nat → Real) → Prop
  enumerate : ∀ i v, ∃ d : Nat → Ord, ordSequenceInD d ∧
    ∀ x, stageImage stageReals map i v x → ∃ n, d n = x
  lift : ∀ v d, ordSequenceInD d → ∃ e : Nat → Real, realSequenceInD e ∧
    ∀ n, lt (d n) v → map v (e n) = some (d n)
  bounded : ∀ e, realSequenceInD e → ∃ i, ∀ n, stageReals i (e n)

/-- Groundness from forcing homogeneity and the combinatorial content of CP.
The last field combines CP with the supplied order-type bounds on the entries:
it supplies its set S, a column τ, and an element missed by each entry there. -/
structure CoveringInterface (Stage : Type w) (Ord : Type a)
    (lt : Ord → Ord → Prop) (Small : (Ord → Prop) → Prop)
    (Ground : (Stage → Ord → Ord → Prop) → Prop) where
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  casesAt : ∀ v t, v = t ∨ lt v t ∨ lt t v
  applyCP : ∀ K : Stage → Ord → Ord → Prop, Ground K →
    (∀ i v, Small (K i v)) →
    (∀ v x, lt x v ↔ ∃ i, K i v x) →
    (∀ i v t, ∃ j, ∀ x, lt x t → K i v x → K j t x) →
    ∃ (tau : Ord) (S : Ord → Prop),
      (∀ i, ∃ x, S x ∧ lt x tau ∧ ¬ K i tau x) ∧
      (∀ f : Stage → Ord, (∀ i, S (f i)) → ∃ i v, ∀ j, K i v (f j))

theorem contradiction_from_invariant_parameter
    {g : (i : I) → Val i} {Stage : Type w} {Ord : Type a}
    {lt : Ord → Ord → Prop} {Small Ground}
    (CP : CoveringInterface Stage Ord lt Small Ground)
    (stageReals : ((i : I) → Val i) → Stage → Real → Prop)
    (stageInvariant : invariant stageReals)
    (toGround : ∀ K : ((i : I) → Val i) → Stage → Ord → Ord → Prop,
      invariant K → Ground (K g))
    (B : ((i : I) → Val i) → RealSet) (hB : invariant B)
    (f : RealSet → Ord → Real → Option Ord)
    (s : Surjections Stage Ord lt Small (stageReals g))
    (sameMap : s.map = f (B g)) : False := by
  let K : ((i : I) → Val i) → Stage → Ord → Ord → Prop :=
    fun h => stageImage (stageReals h) (f (B h))
  have inv : invariant K := by
    intro h k he
    dsimp only [K]
    rw [stageInvariant h k he, hB h k he]
  have hg : Ground (stageImage (stageReals g) s.map) := by
    rw [sameMap]
    exact toGround K inv
  have transport := stageImage_transport (stageReals g) s.map lt
    s.ordSequenceInD s.realSequenceInD s.enumerate s.lift s.bounded
  obtain ⟨tau, S, miss, covers⟩ := CP.applyCP _ hg s.entrySmall
    (stageImage_column (stageReals g) s.map lt s.total s.range s.exhaust) transport
  exact stageImage_covering_contradiction (stageReals g) s.map lt tau S
    (fun v => CP.casesAt v tau) s.range CP.trans transport miss covers

/-- Proof skeleton of the stated Θ-bound without a non-LSA premise.
The three branches of the Solovay analysis are used separately. In the
successor branch the stable parameter is constructed, not assumed. -/
theorem theta_lt_of_covering_interfaces
    {g : (i : I) → Val i} {Stage : Type w} {Ord : Type a}
    {Family : RealSet → Prop} {InDTable} {Small Ground}
    (lt : Ord → Ord → Prop) (theta cap : Ord)
    (upper : theta = cap ∨ lt theta cap)
    (ADReal Initial : Prop) (CriticalRank : RealSet → Prop)
    (excludeADReal : ADReal → theta ≠ cap)
    (casesOfEquality : theta = cap → ADReal ∨ Initial ∨
       (∃ L : OrbitInput (Second := Second) (Tail := Tail) g Family InDTable,
          CriticalRank (L.sectionSet g)))
    (p : RealPairing)
    (imageClosure : ∀ codes eval target,
      InDTable codes eval → Family target →
      Family (fun r => ∃ n, codes n (p.left r) ∧ target (eval n (p.right r))))
    (CP : CoveringInterface Stage Ord lt Small Ground)
    (stageReals : ((i : I) → Val i) → Stage → Real → Prop)
    (stageInvariant : invariant stageReals)
    (toGround : ∀ K : ((i : I) → Val i) → Stage → Ord → Ord → Prop,
      invariant K → Ground (K g))
    (f : RealSet → Ord → Real → Option Ord)
    (initialSurj : theta = cap → Initial →
      ∃ s : Surjections Stage Ord lt Small (stageReals g), s.map = f (fun _ => False))
    (successorSurj : theta = cap →
      ∀ (L : OrbitInput (Second := Second) (Tail := Tail) g Family InDTable) B,
        CriticalRank (L.sectionSet g) → Family B → Wadge.Reduces (L.sectionSet g) B →
        ∃ s : Surjections Stage Ord lt Small (stageReals g), s.map = f B) :
    lt theta cap := by
  rcases upper with h | h
  · exfalso
    rcases casesOfEquality h with had | hi | ⟨L, hRank⟩
    · exact excludeADReal had h
    · obtain ⟨s, hs⟩ := initialSurj h hi
      exact contradiction_from_invariant_parameter CP stageReals stageInvariant
        toGround (fun _ _ => False) (fun _ _ _ => rfl) f s hs
    · obtain ⟨hD, hInv, hRed⟩ := build_join L p imageClosure
      obtain ⟨s, hs⟩ := successorSurj h L _ hRank hD hRed
      exact contradiction_from_invariant_parameter CP stageReals stageInvariant
        toGround (join L p) hInv f s hs
  · exact h

#print axioms build_join
#print axioms contradiction_from_invariant_parameter
#print axioms theta_lt_of_covering_interfaces

end PFADerivedModel.Theta
