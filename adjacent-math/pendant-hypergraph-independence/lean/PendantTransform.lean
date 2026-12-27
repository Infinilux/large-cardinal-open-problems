import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma

/-! Exact nonuniform pendant-extension transform for strong independent sets. -/
namespace NonuniformPendant

open Finset
open scoped BigOperators Classical

variable {V : Type*} {J : V → Type*}

abbrev Block (J : V → Type*) := Sigma J
abbrev Expanded (a : Block J → ℕ) := V ⊕ (Σ b : Block J, Fin (a b))

def baseEmb (a : Block J → ℕ) : V ↪ Expanded a :=
  ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩

def newVertex {a : Block J → ℕ} (b : Block J) (k : Fin (a b)) : Expanded a :=
  Sum.inr ⟨b,k⟩

def pendantEdge (a : Block J → ℕ) (b : Block J) : Set (Expanded a) :=
  {x | x = baseEmb a b.1 ∨ ∃ k, x = newVertex b k}

def extension (H : Set (Set V)) (a : Block J → ℕ) : Set (Set (Expanded a)) :=
  ((fun e : Set V => (baseEmb a) '' e) '' H) ∪ Set.range (pendantEdge a)

def Independent {U : Type*} (H : Set (Set U)) (s : Finset U) : Prop :=
  ∀ e ∈ H, ∀ x y, x ∈ e → y ∈ e → x ∈ s → y ∈ s → x = y

variable [Fintype V] [∀ v, Fintype (J v)]
variable {a : Block J → ℕ} {H : Set (Set V)}

noncomputable def oldOf (t : Finset (Expanded a)) : Finset V := by
  classical
  exact univ.filter (fun v => baseEmb a v ∈ t)

omit [∀ v, Fintype (J v)] in
@[simp] theorem oldOf_mem (t : Finset (Expanded a)) (v : V) :
    v ∈ oldOf t ↔ baseEmb a v ∈ t := by
  classical
  simp [oldOf]

omit [Fintype V] [∀ v, Fintype (J v)] in
theorem newVertex_inj (b : Block J) {k l : Fin (a b)}
    (h : newVertex b k = newVertex b l) : k = l := by
  simpa [newVertex] using h

omit [∀ v, Fintype (J v)] in
/-- Actual membership in the enlarged hypergraph is equivalent to the old
condition and one independent local constraint per attached edge. -/
theorem independent_iff (t : Finset (Expanded a)) :
    Independent (extension H a) t ↔
      Independent H (oldOf t) ∧
      (∀ (b : Block J) (k : Fin (a b)), baseEmb a b.1 ∈ t → newVertex b k ∉ t) ∧
      (∀ (b : Block J) (k l : Fin (a b)), newVertex b k ∈ t → newVertex b l ∈ t → k = l) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro e he x y hx hy hxt hyt
      apply (baseEmb a).injective
      exact h ((baseEmb a) '' e) (Or.inl ⟨e,he,rfl⟩) _ _
        ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ((oldOf_mem t x).mp hxt) ((oldOf_mem t y).mp hyt)
    · intro b k hb hk
      have he := h _ (Or.inr ⟨b,rfl⟩) _ _ (Or.inl rfl) (Or.inr ⟨k,rfl⟩) hb hk
      cases he
    · intro b k l hk hl
      exact newVertex_inj b
        (h _ (Or.inr ⟨b,rfl⟩) _ _ (Or.inr ⟨k,rfl⟩) (Or.inr ⟨l,rfl⟩) hk hl)
  · rintro ⟨ho,hb,hu⟩ e (⟨u,hu',rfl⟩ | ⟨b,rfl⟩) x y hx hy hxt hyt
    · obtain ⟨r,hr,rfl⟩ := hx
      obtain ⟨s,hs,rfl⟩ := hy
      exact congrArg (baseEmb a) (ho u hu' r s hr hs ((oldOf_mem t r).mpr hxt) ((oldOf_mem t s).mpr hyt))
    · rcases hx with rfl | ⟨k,rfl⟩ <;> rcases hy with rfl | ⟨l,rfl⟩
      · rfl
      · exact (hb b l hxt hyt).elim
      · exact (hb b k hyt hxt).elim
      · exact congrArg (newVertex b) (hu b k l hxt hyt)

abbrev Available (s : Finset V) := {b : Block J // b.1 ∉ s}
abbrev Choices (a : Block J → ℕ) (s : Finset V) :=
  (b : Available s) → Option (Fin (a b.val))

noncomputable def picked {s : Finset V} (o : Choices a s) : Finset (Available (J:=J) s) := by
  classical
  exact univ.filter (fun b => (o b).isSome)

@[simp] theorem picked_mem {s : Finset V} (o : Choices a s) (b : Available s) :
    b ∈ picked o ↔ (o b).isSome = true := by
  classical
  simp [picked]

noncomputable def selectedEmb {s : Finset V} (o : Choices a s) : (picked o) ↪ Expanded a where
  toFun b := newVertex b.val.val ((o b.val).get ((picked_mem o b.val).mp b.property))
  inj' := by
    intro b c h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg Sigma.fst (Sum.inr.inj h)

noncomputable def build (s : Finset V) (o : Choices a s) : Finset (Expanded a) := by
  classical
  exact s.map (baseEmb a) ∪ (picked o).attach.map (selectedEmb o)

@[simp] theorem base_mem_build (s : Finset V) (o : Choices a s) (v : V) :
    baseEmb a v ∈ build s o ↔ v ∈ s := by
  classical
  unfold build
  rw [Finset.mem_union]
  constructor
  · rintro (h|h)
    · exact (Finset.mem_map.mp h).elim (fun u hu => (baseEmb a).injective hu.2 ▸ hu.1)
    · obtain ⟨b,_,hb⟩ := Finset.mem_map.mp h
      cases hb
  · intro h
    exact Or.inl (Finset.mem_map.mpr ⟨v,h,rfl⟩)

@[simp] theorem new_mem_build (s : Finset V) (o : Choices a s) (b : Block J)
    (k : Fin (a b)) :
    newVertex b k ∈ build s o ↔ ∃ h : b.1 ∉ s, o ⟨b,h⟩ = some k := by
  classical
  unfold build
  rw [Finset.mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨v,_,hv⟩ := Finset.mem_map.mp h
      cases hv
    · obtain ⟨c,_,hc⟩ := Finset.mem_map.mp h
      have hb : c.val.val = b := congrArg Sigma.fst (Sum.inr.inj hc)
      subst b
      have hk : (o c.val).get ((picked_mem o c.val).mp c.property) = k :=
        newVertex_inj c.val.val hc
      exact ⟨c.val.property, (Option.some_get _).symm.trans (congrArg some hk)⟩
  · rintro ⟨hb,hk⟩
    let c : Available s := ⟨b,hb⟩
    have h' : (o c).isSome = true := by
      change (o ⟨b,hb⟩).isSome = true
      rw [hk]
      rfl
    let u : (picked o) := ⟨c,(picked_mem o c).mpr h'⟩
    have he : (o c).get h' = k :=
      Option.some.inj ((Option.some_get h').trans hk)
    exact Or.inr (Finset.mem_map.mpr
      ⟨u,Finset.mem_attach _ u, congrArg (newVertex b) he⟩)

@[simp] theorem old_build (s : Finset V) (o : Choices a s) : oldOf (build s o) = s := by
  ext v
  simp

theorem build_independent (s : Finset V) (o : Choices a s) (hs : Independent H s) :
    Independent (extension H a) (build s o) := by
  rw [independent_iff, old_build]
  refine ⟨hs,?_,?_⟩
  · intro b k hv hk
    obtain ⟨hb,_⟩ := (new_mem_build s o b k).mp hk
    exact hb ((base_mem_build s o b.1).mp hv)
  · intro b k l hk hl
    obtain ⟨_,he⟩ := (new_mem_build s o b k).mp hk
    obtain ⟨_,he'⟩ := (new_mem_build s o b l).mp hl
    exact Option.some.inj (he.symm.trans he')

omit [Fintype V] [∀ v, Fintype (J v)] in
noncomputable def readChoices (s : Finset V) (t : Finset (Expanded a)) : Choices a s := by
  classical
  exact fun b => if h : ∃ k, newVertex b.val k ∈ t then some (Classical.choose h) else none

omit [∀ v, Fintype (J v)] in
theorem readChoices_some (s : Finset V) (t : Finset (Expanded a))
    (ht : Independent (extension H a) t) (b : Available s) (k : Fin (a b.val)) :
    readChoices s t b = some k ↔ newVertex b.val k ∈ t := by
  classical
  unfold readChoices
  split
  · rename_i he
    have hn := Classical.choose_spec he
    constructor
    · intro h
      exact Option.some.inj h ▸ hn
    · intro h
      exact congrArg some ((independent_iff t).mp ht |>.2.2 _ _ _ hn h)
  · rename_i he
    exact ⟨fun h => by contradiction,fun h => (he ⟨k,h⟩).elim⟩

abbrev IndependentSets (H : Set (Set V)) := {s : Finset V // Independent H s}

private noncomputable def projectOld (t : IndependentSets (extension H a)) :
    IndependentSets H :=
  ⟨oldOf t.val, (independent_iff t.val).mp t.property |>.1⟩

private noncomputable def overBase (s : IndependentSets H) :
    {t : IndependentSets (extension H a) // projectOld t = s} ≃ Choices a s.val where
  toFun t := readChoices s.val t.val.val
  invFun o := ⟨⟨build s.val o,build_independent s.val o s.property⟩, Subtype.ext (old_build _ _)⟩
  left_inv := by
    rintro ⟨⟨t,ht⟩,hs⟩
    change projectOld ⟨t,ht⟩ = s at hs
    have hold : oldOf t = s.val := congrArg Subtype.val hs
    apply Subtype.ext
    apply Subtype.ext
    ext x
    rcases x with v | ⟨b,k⟩
    · change baseEmb a v ∈ build _ _ ↔ baseEmb a v ∈ t
      rw [base_mem_build, ← hold,oldOf_mem]
    · change newVertex b k ∈ build _ _ ↔ newVertex b k ∈ t
      rw [new_mem_build]
      constructor
      · rintro ⟨hb,he⟩
        exact (readChoices_some s.val t ht ⟨b,hb⟩ k).mp he
      · intro h
        have hb : b.1 ∉ s.val := by
          rw [← hold, oldOf_mem]
          intro hm
          exact ((independent_iff t).mp ht).2.1 b k hm h
        exact ⟨hb,(readChoices_some s.val t ht ⟨b,hb⟩ k).mpr h⟩
  right_inv o := by
    funext b
    have he (k : Fin (a b.val)) :
        readChoices s.val (build s.val o) b = some k ↔ o b = some k := by
      rw [readChoices_some s.val (build s.val o) (build_independent s.val o s.property),
        new_mem_build]
      exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨b.property,h⟩⟩
    change readChoices s.val (build s.val o) b = o b
    cases h : o b with
    | some k => exact (he k).mpr h
    | none =>
      cases h' : readChoices s.val (build s.val o) b with
      | none => rfl
      | some k => have hh := (he k).mp h'; rw [h] at hh; contradiction

/-- A true bijection of independent sets, not merely a numerical count. -/
noncomputable def decompose :
    IndependentSets (extension H a) ≃ Σ s : IndependentSets H, Choices a s.val :=
  (Equiv.sigmaFiberEquiv (projectOld (a:=a) (H:=H))).symm.trans
    (Equiv.sigmaCongrRight overBase)

theorem card_build (s : Finset V) (o : Choices a s) :
    (build s o).card = s.card + (picked o).card := by
  classical
  unfold build
  rw [Finset.card_union_of_disjoint,Finset.card_map,Finset.card_map,Finset.card_attach]
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b,_,he⟩ := Finset.mem_map.mp hy
  cases he


section Transform

variable {R : Type*} [CommSemiring R]

noncomputable def independenceSum {U : Type*} [Fintype U] (H : Set (Set U)) (x : R) : R :=
  ∑ s : IndependentSets H, x ^ s.val.card

noncomputable def pendantFactor (a : Block J → ℕ) (x : R) (v : V) : R :=
  ∏ j : J v, (1 + (a ⟨v,j⟩ : R) * x)

private def optionWeight {d : ℕ} (x : R) : Option (Fin d) → R
  | none => 1
  | some _ => x

private theorem optionWeight_sum (d : ℕ) (x : R) :
    (∑ o : Option (Fin d), optionWeight x o) = 1 + (d : R) * x := by
  simp [Fintype.sum_option, optionWeight, nsmul_eq_mul]

private theorem cardWeight_build (x : R) (s : Finset V) (o : Choices a s) :
    x ^ (build s o).card = x ^ s.card * ∏ b, optionWeight x (o b) := by
  classical
  rw [card_build, pow_add]
  congr 1
  have hc : (picked o).card = ∑ b, if (o b).isSome then (1 : ℕ) else 0 := by
    simp [picked]
  rw [hc, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro b _
  cases o b <;> simp [optionWeight]

private noncomputable def availableEquiv (s : Finset V) :
    Available (J:=J) s ≃ Σ v : {v : V // v ∉ s}, J v.val where
  toFun b := ⟨⟨b.val.1,b.property⟩,b.val.2⟩
  invFun b := ⟨⟨b.1.val,b.2⟩,b.1.property⟩
  left_inv := by rintro ⟨⟨v,j⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨v,h⟩,j⟩; rfl

private theorem factor_group (s : Finset V) (x : R) :
    (∏ b : Available (J:=J) s, (1 + (a b.val : R) * x)) =
      ∏ v : {v : V // v ∉ s}, pendantFactor a x v.val := by
  classical
  let e := availableEquiv (J:=J) s
  rw [← e.symm.prod_comp]
  rw [Fintype.prod_sigma]
  rfl

private theorem sum_over_base (s : Finset V) (x : R) :
    (∑ o : Choices a s, x ^ (build s o).card) =
      x ^ s.card * ∏ v : {v : V // v ∉ s}, pendantFactor a x v.val := by
  classical
  simp_rw [cardWeight_build]
  rw [← Finset.mul_sum, ← factor_group]
  congr 1
  rw [← Fintype.prod_sum]
  exact Finset.prod_congr rfl (fun b _ => optionWeight_sum (a b.val) x)

/-- The full nonuniform formula, for arbitrary varying counts and
sizes of attachments (including empty lists), over any commutative
semiring. In particular it is a polynomial identity. -/
theorem exactTransform (H : Set (Set V)) (a : Block J → ℕ) (x : R) :
    independenceSum (extension H a) x =
      ∑ s : IndependentSets H,
        x ^ s.val.card * ∏ v : {v : V // v ∉ s.val}, pendantFactor a x v.val := by
  classical
  unfold independenceSum
  rw [← (decompose (H:=H) (a:=a)).symm.sum_comp]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro s _
  exact sum_over_base s.val x

#print axioms exactTransform
#print axioms decompose

end Transform


section Factored

variable {K : Type*} [Field K]

/-- The multivariable strong independence sum evaluated at vertex weights. -/
noncomputable def multivariateSum (H : Set (Set V)) (y : V → K) : K :=
  ∑ s : IndependentSets H, ∏ v ∈ s.val, y v

/-- The rational-substitution expression equals the polynomial expression
where the individual denominators are nonzero. -/
theorem factoredTransform (H : Set (Set V)) (a : Block J → ℕ) (x : K)
    (hn : ∀ v, pendantFactor a x v ≠ 0) :
    independenceSum (extension H a) x =
      (∏ v, pendantFactor a x v) *
        multivariateSum H (fun v => x / pendantFactor a x v) := by
  classical
  rw [exactTransform, multivariateSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  let A := pendantFactor a x
  have hsel : (∏ v ∈ s.val, A v) * (∏ v ∈ s.val, x / A v) = x ^ s.val.card := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro v _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hn v)]
  have hsplit : (∏ v ∈ s.val, A v) * (∏ v : {v : V // v ∉ s.val}, A v.val) = ∏ v, A v := by
    rw [Finset.prod_subtype (F := Subtype.fintype (fun v : V => v ∈ s.val))
      s.val (fun _ => Iff.rfl) A]
    exact Fintype.prod_subtype_mul_prod_subtype (fun v => v ∈ s.val) A
  change x ^ s.val.card * (∏ v : {v : V // v ∉ s.val}, A v.val) =
    (∏ v, A v) * (∏ v ∈ s.val, x / A v)
  rw [← hsel, mul_right_comm, hsplit]

#print axioms factoredTransform

end Factored

end NonuniformPendant
