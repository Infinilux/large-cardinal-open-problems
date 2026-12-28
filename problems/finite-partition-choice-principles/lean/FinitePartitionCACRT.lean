import FinitePartitionSplitting
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Antichain

namespace Banerjee
open Equiv Function Set Classical Cardinal Venkataramani
open scoped Cardinal Pointwise
universe u
variable {α : Type u}

/-- A supported infinite subfamily has both a genuine strictly
comparable pair and a genuine incomparable pair. -/
theorem mixed_pairs [Countable α] (Y : Set (ModFin α)) (hY : Y.Infinite) (hSym : FinSymmetric (α:=α) Y) :
    (∃ a∈Y, ∃ b∈Y, a≤b ∧ ¬b≤a) ∧ (∃ a∈Y, ∃ b∈Y, ¬a≤b ∧ ¬b≤a) := by
  obtain ⟨P,hP⟩ := hSym
  obtain ⟨S,i,hS,hR,hRc⟩ := exists_split P hY
  let B := Fiber P.lab i
  let R : Set B := {x | x.val∈S}
  have hRI : R.Infinite := by
    intro h
    have he : Subtype.val '' R=S∩Block P i := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩; exact ⟨hy,y.property⟩
      · rintro ⟨hx,hi⟩; exact ⟨⟨x,hi⟩,hx,rfl⟩
    exact hR (he ▸ h.image Subtype.val)
  have hRcI : Rᶜ.Infinite := by
    intro h
    have he : Subtype.val '' (Rᶜ : Set B)=Block P i\S := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩
      · rintro ⟨hi,hx⟩; exact ⟨⟨x,hi⟩,hx,rfl⟩
    exact hRc (he ▸ h.image Subtype.val)
  obtain ⟨D,hD,hDI,hRest⟩ := split_infinite_set hRcI
  let T := R∪D
  have hTI : T.Infinite := hRI.mono subset_union_left
  have hTcI : Tᶜ.Infinite := by
    apply hRest.mono
    intro x hx
    exact fun ht => ht.elim hx.1 hx.2
  obtain ⟨p,hp⟩ := countable_subset_permutation hRI hRcI hTI hTcI
  obtain ⟨r,hr⟩ := countable_subset_permutation hRI hRcI hRcI (by simpa using hRI)
  let g := localize P i p
  let f := localize P i r
  have hgY : cls (g '' S)∈Y := by
    change g • cls S∈Y
    rw [←hP g (localize_preserves P i p)]
    exact Set.smul_mem_smul_set hS
  have hfY : cls (f '' S)∈Y := by
    change f • cls S∈Y
    rw [←hP f (localize_preserves P i r)]
    exact Set.smul_mem_smul_set hS
  have hin_g (x : B) : x.val∈g '' S ↔ x∈T := (localized_image_inside P i p S x).trans (by rw [hp])
  have hin_f (x : B) : x.val∈f '' S ↔ x∈Rᶜ := (localized_image_inside P i r S x).trans (by rw [hr])
  have hSg : S⊆g '' S := by
    intro x hx
    by_cases h : P.lab x=i
    · exact (hin_g ⟨x,h⟩).mpr (Or.inl hx)
    · exact (localized_image_outside P i p S h).mpr hx
  have hDg : Subtype.val '' D ⊆ g '' S \ S := by
    rintro x ⟨y,hy,rfl⟩
    exact ⟨(hin_g y).mpr (Or.inr hy),hD hy⟩
  have hGn : (g '' S \ S).Infinite := (hDI.image Subtype.val_injective.injOn).mono hDg
  have hRf : Subtype.val '' R ⊆ S \ f '' S := by
    rintro x ⟨y,hy,rfl⟩
    exact ⟨hy,fun hf' => (hin_f y).mp hf' hy⟩
  have hRcf : Subtype.val '' (Rᶜ : Set B) ⊆ f '' S \ S := by
    rintro x ⟨y,hy,rfl⟩
    exact ⟨(hin_f y).mpr hy,hy⟩
  have hFn1 : (S\f '' S).Infinite := (hRI.image Subtype.val_injective.injOn).mono hRf
  have hFn2 : (f '' S\S).Infinite := (hRcI.image Subtype.val_injective.injOn).mono hRcf
  refine ⟨⟨cls S,hS,cls (g '' S),hgY,?_,hGn⟩,⟨cls S,hS,cls (f '' S),hfY,hFn1,hFn2⟩⟩
  change (S\g '' S).Finite
  rw [sdiff_eq_empty.mpr hSg]
  exact Set.finite_empty

/-- The actual order relation is a globally invariant set of ordered pairs. -/
def orderGraph (α : Type u) : Set (ModFin α × ModFin α) := {p | p.1≤p.2}

theorem orderGraph_invariant (g : Perm α) : g • orderGraph α=orderGraph α := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (smul_le_iff g q.1 q.2).mpr hq
  · intro hp
    refine ⟨g⁻¹ • p,?_,smul_inv_smul g p⟩
    exact (smul_le_iff g⁻¹ p.1 p.2).mpr hp

/-- The actual infinite partial order has no infinite supported chain
and no infinite supported antichain. This is the CAC counterexample. -/
theorem question7_1_not_CAC [Countable α] [Infinite α] : Infinite (ModFin α) ∧ FinSymmetric (α:=α) (orderGraph α) ∧
    (∀ x : ModFin α, FinSymmetric (α:=α) x) ∧
    ∀ Y : Set (ModFin α), Y.Infinite → FinSymmetric (α:=α) Y →
      ¬ IsChain (·≤·) Y ∧ ¬ IsAntichain (·≤·) Y := by
  refine ⟨modFin_infinite,invariant_finSymmetric orderGraph_invariant,?_,?_⟩
  · intro x
    obtain ⟨S,rfl⟩ := Quotient.exists_rep x
    exact cls_finSymmetric S
  · intro Y hY hSym
    obtain ⟨⟨a,ha,b,hb,hab,hba⟩,⟨c,hc,d,hd,hcd,hdc⟩⟩ := mixed_pairs Y hY hSym
    have habne : a≠b := fun he => hba (he ▸ le_rfl)
    have hcdne : c≠d := fun he => hcd (he ▸ le_rfl)
    exact ⟨fun h => (h hc hd hcdne).elim hcd hdc,fun h => h ha hb habne hab⟩

/-- The actual two-colour test, restricted below to unordered pairs of
distinct elements. True means comparable. -/
noncomputable def pairColor (Y : Set (ModFin α)) : Bool := decide (∀ a∈Y,∀ b∈Y, a≤b ∨ b≤a)

theorem pairColor_two (a b : ModFin α) : pairColor {a,b}=true ↔ a≤b ∨ b≤a := by
  unfold pairColor
  rw [decide_eq_true_eq]
  constructor
  · intro h
    exact h a (by simp) b (by simp)
  · intro h x hx y hy
    simp only [mem_insert_iff,mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact Or.inl le_rfl
    · exact h
    · exact h.symm
    · exact Or.inl le_rfl

theorem pairColor_invariant (g : Perm α) (Y : Set (ModFin α)) : pairColor (g•Y)=pairColor Y := by
  unfold pairColor
  apply decide_eq_decide.mpr
  constructor
  · intro h a ha b hb
    have hh := h (g•a) (Set.smul_mem_smul_set ha) (g•b) (Set.smul_mem_smul_set hb)
    exact hh.imp (smul_le_iff _ _ _).mp (smul_le_iff _ _ _).mp
  · intro h a ha b hb
    obtain ⟨x,hx,rfl⟩ := Set.mem_smul_set.mp ha
    obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hb
    exact (h x hx y hy).imp (smul_le_iff _ _ _).mpr (smul_le_iff _ _ _).mpr

def TwoColorGraph (α : Type u) : Set (Set (ModFin α) × Bool) :=
  {p | ∃ a b : ModFin α, a≠b ∧ p.1={a,b} ∧ p.2=pairColor p.1}

theorem twoColorGraph_invariant (g : Perm α) :
    (fun p : Set (ModFin α) × Bool => (g•p.1,p.2)) '' TwoColorGraph α=TwoColorGraph α := by
  have hforward (p : Set (ModFin α) × Bool) (h : p∈TwoColorGraph α) (g : Perm α) :
      (g•p.1,p.2)∈TwoColorGraph α := by
    obtain ⟨a,b,hab,hp,hc⟩ := h
    refine ⟨g•a,g•b,?_,?_,?_⟩
    · intro he
      exact hab (by simpa using congrArg (fun x : ModFin α => g⁻¹•x) he)
    · rw [hp,Set.smul_set_insert,Set.smul_set_singleton]
    · exact hc.trans (pairColor_invariant _ _).symm
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact hforward q hq g
  · intro h
    refine ⟨(g⁻¹•p.1,p.2),hforward p h g⁻¹,?_⟩
    exact Prod.ext (smul_inv_smul g p.1) rfl

/-- Ramsey's theorem fails: this one genuine two-colour graph on
unordered pairs has no infinite supported homogeneous subset. -/
theorem question7_1_not_RT [Countable α] [Infinite α] : Infinite (ModFin α) ∧
    (∀ g : Perm α, (fun p : Set (ModFin α) × Bool => (g•p.1,p.2)) '' TwoColorGraph α=TwoColorGraph α) ∧
    ∀ Y : Set (ModFin α), Y.Infinite → FinSymmetric (α:=α) Y →
      ¬ ∃ c : Bool, ∀ a∈Y, ∀ b∈Y, a≠b → pairColor {a,b}=c := by
  refine ⟨modFin_infinite,twoColorGraph_invariant,?_⟩
  intro Y hY hSym
  obtain ⟨⟨a,ha,b,hb,hab,hba⟩,⟨c,hc,d,hd,hcd,hdc⟩⟩ := mixed_pairs Y hY hSym
  rintro ⟨k,hk⟩
  have habne : a≠b := fun he => hba (he ▸ le_rfl)
  have hcdne : c≠d := fun he => hcd (he ▸ le_rfl)
  have hk1 := hk a ha b hb habne
  have hk2 := hk c hc d hd hcdne
  have htrue : pairColor {a,b}=true := (pairColor_two _ _).mpr (Or.inl hab)
  have hfalse : pairColor {c,d}≠true := fun h => ((pairColor_two _ _).mp h).elim hcd hdc
  exact hfalse (hk2.trans (hk1.symm.trans htrue))

end Banerjee

#print axioms Banerjee.question7_1_not_CAC
#print axioms Banerjee.question7_1_not_RT
