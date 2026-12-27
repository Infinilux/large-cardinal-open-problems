import KYConcreteGroundZF
import KYGroundCheckNames

/-! The actual ω belongs to a transitive coded ZF ground. A ground
Infinity witness bounds every finite ordinal, and the exact rank code of
that ground set supplies either ω itself or an ordinal containing ω. -/
namespace KYGroundModel.GroundForcing

open KYForcingNames GroundDischarge
open GroundOrbit (natSet_zero natSet_succ)
open KYFinalRank (ωSet natSet mem_ωSet)

universe u v
variable {P : Type u}

private theorem mk_ofNat_eq (n : ℕ) : ZFSet.mk (PSet.ofNat.{u} n) = natSet n := by
  induction n with
  | zero => exact natSet_zero.symm
  | succ n ih =>
    change insert (ZFSet.mk (PSet.ofNat.{u} n)) (ZFSet.mk (PSet.ofNat.{u} n)) = natSet (n+1)
    rw [ih,natSet_succ]

theorem omega_eq_ωSet : (ZFSet.omega : ZFSet.{u}) = ωSet := by
  apply ZFSet.ext
  intro x
  rw [mem_ωSet]
  induction x using Quotient.inductionOn with
  | h x =>
    change ZFSet.mk x ∈ ZFSet.mk PSet.omega ↔ ∃ n, ZFSet.mk x = natSet n
    rw [ZFSet.mk_mem_iff]
    constructor
    · rintro ⟨⟨n⟩,h⟩
      exact ⟨n,(ZFSet.sound h).trans (mk_ofNat_eq n)⟩
    · rintro ⟨n,h⟩
      exact ⟨⟨n⟩,ZFSet.exact (h.trans (mk_ofNat_eq n).symm)⟩

theorem actual_omega_in_ground (C : CodedGround P) (M : GroundModelZF C) :
    (ZFSet.omega : ZFSet.{u}) ∈ C.ground := by
  obtain ⟨a,⟨e,hea,hempty⟩,hsucc⟩ :=
    (PowerNames.Pure.realize_axInfinity (GroundMem (C := C))).mp (M _ .infinity)
  have he : e.1 = (∅ : ZFSet.{u}) := by
    apply ZFSet.ext
    intro z
    exact ⟨fun hz ↦ (hempty ⟨z,C.transitive hz e.2⟩ hz).elim,
      fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
  have succClosed {x : ZFSet.{u}} (hx : x ∈ a.1) : insert x x ∈ a.1 := by
    let xc : GroundType C := ⟨x,C.transitive hx a.2⟩
    obtain ⟨y,hy,hstep⟩ := hsucc xc hx
    have hys : y.1 = insert x x := by
      apply ZFSet.ext
      intro z
      rw [ZFSet.mem_insert_iff]
      constructor
      · intro hz
        rcases (hstep ⟨z,C.transitive hz y.2⟩).mp hz with hs | hs
        · exact Or.inl (congrArg Subtype.val hs)
        · exact Or.inr hs
      · rintro (rfl|hz)
        · exact (hstep xc).mpr (.inl rfl)
        · exact (hstep ⟨z,C.transitive hz xc.2⟩).mpr (.inr hz)
    exact hys ▸ hy
  have hnat (n : ℕ) : natSet n ∈ a.1 := by
    induction n with
    | zero => rw [natSet_zero]; exact he ▸ hea
    | succ n ih => rw [natSet_succ]; exact succClosed ih
  have hr : Ordinal.omega0 ≤ a.1.rank := by
    by_contra hn
    obtain ⟨n,h⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge hn)
    have hlt := ZFSet.rank_lt_of_mem (hnat n)
    unfold natSet at hlt
    rw [Ordinal.rank_toZFSet,h] at hlt
    exact (lt_irrefl _) hlt
  rw [omega_eq_ωSet]
  have hrG : a.1.rank.toZFSet ∈ C.ground := GroundRank.rankGround_of_groundZF C M a.1 a.2
  rcases lt_or_eq_of_le hr with hlt | heq
  · exact C.transitive (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hrG
  · change Ordinal.omega0.toZFSet ∈ C.ground
    rwa [heq]

theorem actual_omega_check_admitted (C : CodedGround P) (M : GroundModelZF C)
    (D : RootCoding C) (p₀ : P) : C.arena.admits (Name.check p₀ ZFSet.omega.{u}) :=
  GroundCheck.arbitrary_checkName_admitted C M D p₀ (actual_omega_in_ground C M)

variable [Preorder P] {G : Type v} [Group G] [MulAction G P] [Small.{u} G]

/-- The corresponding full ZF model theorem now only uses the exact
Replacement witness collection as an outstanding code-closure premise. -/
theorem concrete_W_modelOfZF_of_collect (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
    (F : Set P) (p₀ : P)
    (hH : Antitone H) (hNormal : ∀ n, (H n).Normal)
    (hOrder : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (hFixed : ∀ g : G, g • p₀ = p₀) (hActive : p₀ ∈ F)
    (hn : F.Nonempty)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (dir : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q)
    (meet : ∀ E ∈ GroundConditionSets (CanonicalDecoder.codedGround enc inj V hV) enc,
      (∀ q : P, ∃ r ≤ q, r ∈ E) → ∃ q ∈ F, q ∈ E)
    (collect : let C := CanonicalDecoder.codedGround enc inj V hV
      ∀ {n} (φ : FirstOrder.Formula (n+2)) (ρ : Fin n → Name P) (x : Name P),
        FirstOrder.EnvIn (ZFPool C H) ρ → x ∈ ZFPool C H →
        Nonempty (GroundReplacementInput C H φ ρ x)) :
    ZFSyntax.WModelOfZF
      (WMem (V := (CanonicalDecoder.codedGround enc inj V hV).arena) (S := Generated H) (F := F)) :=
  concrete_W_modelOfZF enc inj V hV M H D F p₀ hH hNormal hOrder hFixed hActive hn up dir meet
    (actual_omega_check_admitted _ M (CanonicalDecoder.rootCoding enc inj V hV D.poset.conditions.1
      D.poset.conditions.2 D.poset.complete) p₀) collect

#print axioms actual_omega_in_ground
#print axioms actual_omega_check_admitted
#print axioms concrete_W_modelOfZF_of_collect

end KYGroundModel.GroundForcing
