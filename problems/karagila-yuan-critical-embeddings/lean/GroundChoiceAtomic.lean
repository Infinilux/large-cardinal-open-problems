import GroundActualChoice

namespace UniformSupportChoice.ActualNameBridge

open KYForcingNames
open KYForcingNames.Atomic
open KYGroundModel
open UniformSupportChoice.LosBridge

universe u v
variable {P I : Type u} [Preorder P] {G : Type v} [Group G] [MulAction G P]
variable {H : ℕ → Subgroup G} {Γ : Set P}

/-- Instantiate the three formulas in the exact ground-admitted bucket.
The raw-name cutoff is invariant and the ground-arena closure is preserved
under the actual permutation action. -/
noncomputable def groundFormulasFromSelected (V : GroundArena P) {top : P} (ht : top ∈ Γ)
    (htop : ∀ g : G, g • top = top)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundAction : ∀ (g : G) a, V.admits a → V.admits (g • a))
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    (idx : I → ZFSet.{u}) (D : I → ZFSet.{u}) (family : Name P)
    (hrows : ∀ i, ZFSet.pair (idx i) (D i) ∈ Name.val Γ family)
    (hfun : ∀ i v, ZFSet.pair (idx i) v ∈ Name.val Γ family → v = D i)
    (generic : GenericOver (obligations (choicePool top idx family) ∪ codeObligations H I) Γ)
    (m : ℕ) (hfixed : FixedAt H m family) :
    GroundFormula (Γ := Γ) (H := H) V family D m := by
  have inv (g : G) (a : Name P) (ha : admittedBound V family a) :
      admittedBound V family (g • a) :=
    ⟨by simpa only [nameRank_smul] using ha.1,groundAction g a ha.2⟩
  refine formulasFromRowMember ord hH hnorm
    (codeGeneric_of (generic.mono Set.subset_union_right)) inv
    (fun i => {v | v ∈ D i}) m (rowMemberForce top idx family)
    (fun g hg p i a => rowMemberForce_equivariant ord top htop idx g (hfixed g hg) p i a) ?_
  intro i a ha _
  exact rowMemberForce_truth top ht idx family D _
    (generic.mono Set.subset_union_left) (choicePool_closed top idx family)
    (choicePool_family top idx family) (choicePool_pair top idx family) hrows hfun i a (Or.inl ha.1)

/-- Actual U-choice *inside* the specified ground-admitted W. The only
admission hypotheses on the new names concern the displayed concrete
entry tables built by the atomic forcing construction. -/
theorem ground_u_choice_selectedGeneric {V : GroundArena P} {top : P} (ht : top ∈ Γ)
    (htop : ∀ g : G, g • top = top)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundAction : ∀ (g : G) a, V.admits a → V.admits (g • a))
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    {idx : I → ZFSet.{u}} (hidx : Function.Injective idx) {natIdx : ℕ → ZFSet.{u}}
    (C : GroundCodeClosure V top idx natIdx)
    (U : WType V (acceptable H) Γ) (hU : WIndexedUltra V H Γ idx U)
    (hCC : WCountablyComplete V H Γ natIdx U)
    (D : I → ZFSet.{u}) (family : Name P) (hfamily : V.admits family)
    (hHS : Name.HS (acceptable H) family) (hD : ∀ i, ∃ v, v ∈ D i)
    (hrows : ∀ i, ZFSet.pair (idx i) (D i) ∈ Name.val Γ family)
    (hfun : ∀ i v, ZFSet.pair (idx i) v ∈ Name.val Γ family → v = D i)
    (generic : GenericOver (obligations (choicePool top idx family) ∪ codeObligations H I) Γ)
    (tables : ∀ m (hm : FixedAt H m family),
      GroundChoiceTables C
        (groundFormulasFromSelected V ht htop ord groundAction hH hnorm idx D family
          hrows hfun generic m hm)) :
    ∃ S N : WType V (acceptable H) Γ, S.val ∈ U.val ∧
      (∀ i, idx i ∈ S.val ↔ ∃ v, ZFSet.pair (idx i) v ∈ N.val) ∧
      (∀ i v w, ZFSet.pair (idx i) v ∈ N.val → ZFSet.pair (idx i) w ∈ N.val → v = w) ∧
      (∀ i v, ZFSet.pair (idx i) v ∈ N.val → v ∈ D i) := by
  obtain ⟨m,hm⟩ := (Name.hs_iff _ _).mp hHS |>.1
  exact ground_actual_u_choice ht htop hH hidx C U hU hCC hfamily hHS hD hrows _
    (tables m hm)

#print axioms UniformSupportChoice.ActualNameBridge.ground_u_choice_selectedGeneric

end UniformSupportChoice.ActualNameBridge

