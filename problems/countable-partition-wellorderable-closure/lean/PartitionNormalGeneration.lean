import PartitionRespecting

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal
universe u
variable {α : Type u}

/-- A partition given by its block-label map. Empty label fibres do not
contribute blocks; every partition into ≤θ actual nonempty blocks has such a map. -/
structure Support (α : Type u) (θ : Cardinal.{u}) where
  Labels : Type u
  lab : α→Labels
  bound : #Labels≤θ

variable {θ : Cardinal.{u}}

/-- Refine small original blocks into singleton blocks, retaining all
large original blocks. This construction depends only on the original partition. -/
noncomputable def refineSingletons (P : Support α θ) (hθ : ℵ₀≤θ) : Support α θ where
  Labels := P.Labels ⊕ SmallPart P.lab θ
  lab := fun x => if h : x∈SmallPart P.lab θ then Sum.inr (⟨x,h⟩ : SmallPart P.lab θ) else Sum.inl (P.lab x)
  bound := by
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact (add_le_add P.bound (smallPart_card P.lab θ P.bound hθ)).trans (Cardinal.add_eq_self hθ).le

theorem star_fixes_small (P : Support α θ) (hθ : ℵ₀≤θ) {g : Perm α}
    (hg : Preserves (refineSingletons P hθ).lab g) {x : α} (hx : x∈SmallPart P.lab θ) : g x=x := by
  have he := hg x
  change (if h : g x∈SmallPart P.lab θ then Sum.inr (⟨g x,h⟩ : SmallPart P.lab θ) else Sum.inl (P.lab (g x))) =
      (if h : x∈SmallPart P.lab θ then Sum.inr (⟨x,h⟩ : SmallPart P.lab θ) else Sum.inl (P.lab x)) at he
  rw [dite_eq_left hx] at he
  split at he
  · exact congrArg Subtype.val (Sum.inr.inj he)
  · contradiction

theorem star_preserves_original (P : Support α θ) (hθ : ℵ₀≤θ) {g : Perm α}
    (hg : Preserves (refineSingletons P hθ).lab g) : Preserves P.lab g := by
  intro x
  by_cases h : x∈SmallPart P.lab θ
  · rw [star_fixes_small P hθ hg h]
  · have he := hg x
    change (if h : g x∈SmallPart P.lab θ then Sum.inr (⟨g x,h⟩ : SmallPart P.lab θ) else Sum.inl (P.lab (g x))) =
      (if h : x∈SmallPart P.lab θ then Sum.inr (⟨x,h⟩ : SmallPart P.lab θ) else Sum.inl (P.lab x)) at he
    rw [dite_eq_right h] at he
    split at he
    · contradiction
    · exact Sum.inl.inj he

noncomputable def commonSupport (P Q : Support α θ) (hθ : ℵ₀≤θ) : Support α θ where
  Labels := P.Labels × Q.Labels
  lab := fun x => (P.lab x,Q.lab x)
  bound := by rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]; exact (mul_le_mul' P.bound Q.bound).trans (mul_eq_self hθ).le

theorem common_preserves_left (P Q : Support α θ) (hθ : ℵ₀≤θ) {g : Perm α}
    (hg : Preserves (commonSupport P Q hθ).lab g) : Preserves P.lab g := fun x => congrArg Prod.fst (hg x)

theorem common_preserves_right (P Q : Support α θ) (hθ : ℵ₀≤θ) {g : Perm α}
    (hg : Preserves (commonSupport P Q hθ).lab g) : Preserves Q.lab g := fun x => congrArg Prod.snd (hg x)

noncomputable def blockBalanced (P Q : Support α θ) (hθ : ℵ₀≤θ) (i : P.Labels) : Perm (Fiber P.lab i) :=
  if h : θ<#(Fiber P.lab i) then (respecting_balanced (Q.lab ∘ Subtype.val) θ hθ Q.bound h).choose else 1

theorem blockBalanced_big (P Q : Support α θ) (hθ : ℵ₀≤θ) (i : P.Labels) (h : θ<#(Fiber P.lab i)) :
    Balanced (blockBalanced P Q hθ i) := by
  unfold blockBalanced
  rw [dite_eq_left h]
  exact (respecting_balanced (Q.lab ∘ Subtype.val) θ hθ Q.bound h).choose_spec.1

theorem blockBalanced_preserves (P Q : Support α θ) (hθ : ℵ₀≤θ) (i : P.Labels) :
    Preserves (Q.lab ∘ Subtype.val) (blockBalanced P Q hθ i) := by
  unfold blockBalanced
  by_cases h : θ<#(Fiber P.lab i)
  · rw [dite_eq_left h]
    exact (respecting_balanced (Q.lab ∘ Subtype.val) θ hθ Q.bound h).choose_spec.2
  · rw [dite_eq_right h]
    exact fun _ => rfl

theorem blockBalanced_invol (P Q : Support α θ) (hθ : ℵ₀≤θ) (i : P.Labels) :
    Involutive (blockBalanced P Q hθ i) := by
  by_cases h : θ<#(Fiber P.lab i)
  · exact (blockBalanced_big P Q hθ i h).1
  · unfold blockBalanced
    rw [dite_eq_right h]
    exact fun _ => rfl

/-- The actual countable-partition stabilizer normal-generation theorem.
One element t of the refining support suffices simultaneously across an
arbitrary number of large blocks. The bound four is uniform. -/
theorem normal_four (P Q : Support α θ) (hθ : ℵ₀≤θ) :
    ∃ t : Perm α, Preserves Q.lab t ∧ Involutive t ∧
      ∀ g : Perm α, Preserves (refineSingletons P hθ).lab g →
        ∃ a b c d : Perm α, Preserves P.lab a ∧ Preserves P.lab b ∧ Preserves P.lab c ∧ Preserves P.lab d ∧
        g=(a*t*a⁻¹)*(b*t*b⁻¹)*(c*t*c⁻¹)*(d*t*d⁻¹) := by
  let T := blockBalanced P Q hθ
  let t := assemble P.lab T
  have htQ : Preserves Q.lab t := by
    intro x
    rw [assemble_apply]
    exact blockBalanced_preserves P Q hθ (P.lab x) ⟨x,rfl⟩
  refine ⟨t,htQ,assemble_involutive P.lab T (blockBalanced_invol P Q hθ),?_⟩
  intro g hg
  have hgP := star_preserves_original P hθ hg
  let G := restrictFiber P.lab hgP
  have hlocal (i : P.Labels) : ∃ a b c d : Perm (Fiber P.lab i),
      G i=(a*T i*a⁻¹)*(b*T i*b⁻¹)*(c*T i*c⁻¹)*(d*T i*d⁻¹) := by
    by_cases h : θ<#(Fiber P.lab i)
    · exact four_conjugates (G i) (T i) (blockBalanced_big P Q hθ i h) (hθ.trans h.le)
    · have ht : T i=1 := by simp [T,blockBalanced,h]
      have hgi : G i=1 := by
        ext x
        change g x.val=x.val
        apply star_fixes_small P hθ hg
        change #(Fiber P.lab (P.lab x.val))≤θ
        rw [x.property]
        exact le_of_not_gt h
      exact ⟨1,1,1,1,by simp [ht,hgi]⟩
  choose a b c d h using hlocal
  refine ⟨assemble P.lab a,assemble P.lab b,assemble P.lab c,assemble P.lab d,
    assemble_preserves _ _,assemble_preserves _ _,assemble_preserves _ _,assemble_preserves _ _,?_⟩
  have hG : G = (a*T*a⁻¹)*(b*T*b⁻¹)*(c*T*c⁻¹)*(d*T*d⁻¹) := funext h
  have hgl : assemble P.lab G=g := assemble_restrict _ _
  rw [← hgl,hG]
  simp only [assemble_mul,assemble_inv]
  rfl

end Venkataramani

#print axioms Venkataramani.normal_four
