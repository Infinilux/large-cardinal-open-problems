import PartitionNormalFilter
import Mathlib.SetTheory.Cardinal.Aleph

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal Pointwise
universe u
variable {α β : Type u}

/-- If a sum of at most θ cardinals exceeds the infinite θ, it is exactly
the supremum of its summands, without a regularity assumption. -/
theorem sum_eq_iSup_large (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) {ι : Type u} (hι : #ι≤θ)
    (f : ι→Cardinal.{u}) (hlarge : θ<Cardinal.sum f) : Cardinal.sum f=⨆ i,f i := by
  have hu := sum_le_mk_mul_iSup f
  have hs : θ<⨆ i, f i := by
    by_contra! h
    exact hlarge.not_ge (hu.trans ((mul_le_mul' hι h).trans (mul_eq_self hθ).le))
  have hm : θ*(⨆ i,f i) = ⨆ i,f i :=
    Cardinal.mul_eq_right (hθ.trans hs.le) hs.le (ne_of_gt (aleph0_pos.trans_le hθ))
  exact (hu.trans ((mul_le_mul' hι le_rfl).trans hm.le)).antisymm (ciSup_le' (fun i => Cardinal.le_sum f i))

/-- Choose the least actual block size strictly above a given cardinal;
the chosen label itself is a small code for a cut. -/
noncomputable def aboveMin (v : β→Cardinal.{u}) (c : Cardinal.{u}) (h : ∃ j, c<v j) : β :=
  ((InvImage.wf v Cardinal.lt_wf).has_min {j | c<v j} h).choose

theorem aboveMin_gt (v : β→Cardinal.{u}) (c : Cardinal.{u}) (h : ∃ j, c<v j) : c<v (aboveMin v c h) :=
  ((InvImage.wf v Cardinal.lt_wf).has_min {j | c<v j} h).choose_spec.1

theorem aboveMin_le (v : β→Cardinal.{u}) (c : Cardinal.{u}) (h : ∃ j, c<v j) {j : β} (hj : c<v j) :
    v (aboveMin v c h) ≤ v j :=
  le_of_not_gt (((InvImage.wf v Cardinal.lt_wf).has_min {j | c<v j} h).choose_spec.2 j hj)

noncomputable def cutCode (v : β→Cardinal.{u}) (c : Cardinal.{u}) : Option β :=
  if h : ∃ j,c<v j then some (aboveMin v c h) else none

theorem cutCode_separates (v : β→Cardinal.{u}) {c d : Cardinal.{u}} (hcd : c<d)
    (hd : ∃ J : Set β, d=⨆ j:J,v j.val) : cutCode v c ≠ cutCode v d := by
  obtain ⟨J,hJ⟩ := hd
  have hex : ∃ j : J, c<v j.val := by
    by_contra! h
    rw [hJ] at hcd
    exact hcd.not_ge (ciSup_le' h)
  obtain ⟨j,hj⟩ := hex
  have h₁ : ∃ j : β, c<v j := ⟨j.val,hj⟩
  have hvd : v j.val≤d := by
    rw [hJ]
    exact le_ciSup Cardinal.bddAbove_of_small j
  have hmin : v (aboveMin v c h₁)≤d := (aboveMin_le v c h₁ hj).trans hvd
  unfold cutCode
  rw [dite_eq_left h₁]
  by_cases h₂ : ∃ j,d<v j
  · rw [dite_eq_left h₂]
    intro he
    have he' := Option.some.inj he
    rw [he'] at hmin
    exact (aboveMin_gt v d h₂).not_ge hmin
  · rw [dite_eq_right h₂]
    exact Option.some_ne_none _

theorem cutCode_injOn_sup (v : β→Cardinal.{u}) :
    InjOn (cutCode v) {c | ∃ J : Set β, c=⨆ j:J,v j.val} := by
  intro a ha b hb he
  rcases lt_trichotomy a b with h|h|h
  · exact (cutCode_separates v h hb he).elim
  · exact h
  · exact (cutCode_separates v h ha he.symm).elim

/-- A subset invariant under the actual partition stabilizer is a union
of whole blocks; the proof uses an actual transposition inside a block. -/
theorem invariant_is_union (p : α→β) (S : Set α)
    (hS : ∀ g : Perm α, Preserves p g → g '' S=S) {x y : α} (hxy : p x=p y) (hx : x∈S) : y∈S := by
  let g := Equiv.swap x y
  have hg : Preserves p g := by
    intro z
    by_cases hzx : z=x
    · subst z
      simpa [g] using hxy.symm
    · by_cases hzy : z=y
      · subst z
        simpa [g] using hxy
      · rw [show g z=z from Equiv.swap_apply_of_ne_of_ne hzx hzy]
  rw [← hS g hg]
  exact ⟨x,hx,Equiv.swap_apply_left _ _⟩

abbrev IncludedBlocks (p : α→β) (S : Set α) := {i : β // ∀x : Fiber p i, x.val∈S}

noncomputable def invariantUnionEquiv (p : α→β) (S : Set α)
    (hS : ∀ g : Perm α, Preserves p g → g '' S=S) :
    (Σ i : IncludedBlocks p S, Fiber p i.val) ≃ S := by
  let f : (Σ i : IncludedBlocks p S, Fiber p i.val) → S := fun x => ⟨x.2.val,x.1.property x.2⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hxy : x.val=y.val := congrArg (fun z : S => z.val) he
    have hij : i=j := Subtype.ext (x.property.symm.trans ((congrArg p hxy).trans y.property))
    subst j
    have hh : x=y := Subtype.ext hxy
    subst y
    rfl
  · intro x
    have hi : ∀ y : Fiber p (p x.val), y.val∈S := fun y => invariant_is_union p S hS y.property.symm x.property
    exact ⟨⟨⟨p x.val,hi⟩,⟨x.val,rfl⟩⟩,Subtype.ext rfl⟩

theorem invariant_card_is_sup (p : α→β) (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (hb : #β≤θ)
    (S : Set α) (hS : ∀ g : Perm α, Preserves p g → g '' S=S) (hlarge : θ<#S) :
    ∃ J : Set β, #S = ⨆ i:J,#(Fiber p i.val) := by
  have he := Cardinal.mk_congr (invariantUnionEquiv p S hS).symm
  rw [Cardinal.mk_sigma] at he
  have hJ : #(IncludedBlocks p S)≤θ := (mk_subtype_le _).trans hb
  refine ⟨{i | ∀x : Fiber p i, x.val∈S},?_⟩
  exact he.trans (sum_eq_iSup_large θ hθ hJ _ (he ▸ hlarge))

/-- The concrete cardinal spectrum obstruction: a single support with
at most θ blocks can fix subsets of at most θ distinct cardinalities
strictly above θ. -/
theorem fixed_large_cards_le (p : α→β) (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (hb : #β≤θ)
    {ι : Type u} (S : ι→Set α) (hinv : ∀ i g, Preserves p g → g '' S i=S i)
    (hlarge : ∀ i, θ<#(S i)) (hdist : Injective (fun i => #(S i))) : #ι≤θ := by
  let f : ι→Option β := fun i => cutCode (fun j => #(Fiber p j)) #(S i)
  have hf : Injective f := by
    intro i j h
    apply hdist
    exact cutCode_injOn_sup (fun j => #(Fiber p j))
      (invariant_card_is_sup p θ hθ hb (S i) (hinv i) (hlarge i))
      (invariant_card_is_sup p θ hθ hb (S j) (hinv j) (hlarge j)) h
  have hh := mk_le_of_injective hf
  rw [Cardinal.mk_option] at hh
  exact hh.trans ((add_le_add hb le_rfl).trans (Cardinal.add_eq_left hθ (one_le_aleph0.trans hθ)).le)

end Venkataramani

#print axioms Venkataramani.fixed_large_cards_le
