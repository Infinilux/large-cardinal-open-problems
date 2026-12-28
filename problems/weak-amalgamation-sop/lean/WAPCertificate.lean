import WAPData

open Set Function
open scoped Classical
namespace HiddenClique
noncomputable section
variable {A : Type}

/-- A predicate on the finite cycle that contains one point and is
closed under the cyclic successor contains all points. -/
theorem rotate_all {n : ℕ} {Q : Fin n → Prop} (a : Fin n) (ha : Q a)
    (h : ∀ i, Q i → Q (finRotate n i)) : ∀ i, Q i := by
  let _ := a.neZero
  have hi (k : ℕ) : Q ((finRotate n)^[k] a) := by
    induction k with
    | zero => exact ha
    | succ k ih => rw [Function.iterate_succ',Function.comp_apply]; exact h _ ih
  intro j
  let k := j-a
  have hj := hi k.val
  rw [←finCycle_eq_finRotate_iterate (k:=k)] at hj
  simp only [finCycle_apply,k] at hj
  -- addition in Fin is commutative
  simpa [add_comm,add_sub_cancel_right] using hj

/-- Add exactly the certificate gadget from the paper proof. The fresh
vertices have one directed cycle and exactly one outgoing T-target. -/
def certify (d : Data A) {n : ℕ} (r z : Fin n ↪ A) (b : Bool) : Data A where
  G := fun x y => d.G x y ∨ (x∈range r ∪ range z ∧ y∈range r ∪ range z ∧ x≠y)
  S := fun x y => d.S x y ∨ ∃ i, x=z i ∧ y=z (finRotate n i)
  T := fun x y => d.T x y ∨ ∃ i, x=z i ∧ y=r i
  U := fun x => d.U x ∨ (x∈range z ∧ b=true)
  P := d.P

variable {d : Data A} {D : Set A} {n : ℕ} {r z : Fin n ↪ A} {b : Bool}
variable (hd : Supported d D) (hr : range r ⊆ D) (hf : Disjoint D (range z))
variable (hcl : Clique d (range r))

include hd hr in
theorem certify_supported : Supported (certify d r z b) (D∪range z) := by
  have hsub : range r ∪ range z ⊆ D ∪ range z := union_subset_union hr Subset.rfl
  constructor
  · intro x y h; rcases h with h|h
    · exact ⟨Or.inl (hd.G h).1,Or.inl (hd.G h).2⟩
    · exact ⟨hsub h.1,hsub h.2.1⟩
  · intro x y h; rcases h with h|⟨i,rfl,rfl⟩
    · exact ⟨Or.inl (hd.S h).1,Or.inl (hd.S h).2⟩
    · exact ⟨Or.inr (mem_range_self i),Or.inr (mem_range_self (finRotate n i))⟩
  · intro x y h; rcases h with h|⟨i,rfl,rfl⟩
    · exact ⟨Or.inl (hd.T h).1,Or.inl (hd.T h).2⟩
    · exact ⟨Or.inr (mem_range_self i),Or.inl (hr (mem_range_self i))⟩
  · intro x h; rcases h with h|h
    · exact Or.inl (hd.U h)
    · exact Or.inr h.1
  · exact fun h => (hd.P h).trans subset_union_left

include hf hcl in
theorem certify_agree : Agree (certify d r z b) d D := by
  have hnr (x : A) (hx : x∈D) (h : x∈range r ∪ range z) : x∈range r :=
    h.resolve_right (fun hz => Set.disjoint_left.mp hf hx hz)
  constructor
  · intro x hx y hy; constructor
    · rintro (h|h); exact h; exact hcl x (hnr x hx h.1) y (hnr y hy h.2.1) h.2.2
    · exact Or.inl
  · intro x hx y hy; constructor
    · rintro (h|⟨i,rfl,_⟩); exact h; exact (Set.disjoint_left.mp hf hx (mem_range_self i)).elim
    · exact Or.inl
  · intro x hx y hy; constructor
    · rintro (h|⟨i,rfl,_⟩); exact h; exact (Set.disjoint_left.mp hf hx (mem_range_self i)).elim
    · exact Or.inl
  · intro x hx; constructor
    · rintro (h|h); exact h; exact (Set.disjoint_left.mp hf hx h.1).elim
    · exact Or.inl
  · exact fun _ _ => Iff.rfl

include hd hf in
/-- All marker vertices of a certificate in the extension are either old
or all in the new private cycle. -/
theorem markers_side {m : ℕ} {r' z' : Fin m ↪ A} {b' : Bool} (hc : Cert (certify d r z b) r' z' b') :
    range z' ⊆ D ∨ range z' ⊆ range z := by
  by_cases h : ∃ i : Fin m, z' i∈range z
  · obtain ⟨i,hi⟩ := h
    right
    have hall := rotate_all i hi (fun j hj => by
      rcases hc.cycle j with hh|⟨k,_,he⟩
      · exact (Set.disjoint_left.mp hf (hd.S hh).1 hj).elim
      · rw [he]; exact mem_range_self _)
    rintro _ ⟨j,rfl⟩; exact hall j
  · left
    rintro _ ⟨j,rfl⟩
    rcases hc.cycle j with hh|⟨k,he,_⟩
    · exact (hd.S hh).1
    · exact (h ⟨j,he ▸ mem_range_self k⟩).elim

include hd hf in
/-- If the markers lie in the private cycle they fill the ENTIRE cycle;
then the unique T-targets force exactly the prescribed rooted clique. -/
theorem private_roots {m : ℕ} {r' z' : Fin m ↪ A} {b' : Bool} (hc : Cert (certify d r z b) r' z' b')
    (hZ : range z' ⊆ range z) : range r'=range r ∧ b'=b := by
  have hm : 0<m := by have := hc.size; omega
  let i0 : Fin m := ⟨0,hm⟩
  obtain ⟨j0,hj0⟩ := hZ (mem_range_self i0)
  have hj : z j0∈range z' := hj0 ▸ mem_range_self i0
  have hclosed (j : Fin n) (hj : z j∈range z') : z (finRotate n j)∈range z' := by
    obtain ⟨i,hi⟩ := hj
    have hsz : z' i∈range z := hZ (mem_range_self i)
    rcases hc.cycle i with hh|⟨k,hk,he⟩
    · exact (Set.disjoint_left.mp hf (hd.S hh).1 hsz).elim
    · have hkj : k=j := z.injective (hk.symm.trans hi)
      subst k
      exact ⟨finRotate m i,he⟩
  have hfull (j : Fin n) : z j∈range z' := rotate_all j0 hj hclosed j
  have hmatch (i : Fin m) : ∃ j, z' i=z j ∧ r' i=r j := by
    rcases hc.matching i with hh|⟨j,h1,h2⟩
    · exact (Set.disjoint_left.mp hf (hd.T hh).1 (hZ (mem_range_self i))).elim
    · exact ⟨j,h1,h2⟩
  constructor
  · ext x
    constructor
    · rintro ⟨i,rfl⟩; obtain ⟨j,_,he⟩ := hmatch i; exact ⟨j,he.symm⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,hi⟩ := hfull j
      obtain ⟨k,hk,he⟩ := hmatch i
      have hkj : k=j := z.injective (hk.symm.trans hi)
      subst k
      exact ⟨i,he⟩
  · apply Bool.eq_iff_iff.mpr
    have hU : (certify d r z b).U (z' i0) ↔ b=true := by
      constructor
      · rintro (h|h); exact (Set.disjoint_left.mp hf (hd.U h) (hZ (mem_range_self i0))).elim; exact h.2
      · exact fun h => Or.inr ⟨hZ (mem_range_self i0),h⟩
    exact (hc.sign i0).symm.trans hU

include hd hf hcl in
/-- The certificate extension is legal: existing certificates are
unchanged, and any wholly new marker cycle can certify only the intended
clique. All new hidden bits may simply be false. -/
theorem valid_certify (hv : Valid d) (hb : d.P (range r) ↔ b=true) : Valid (certify d r z b) := by
  have ha := certify_agree (b:=b) hf hcl
  refine ⟨fun {_ _} h => h.elim (fun h => Or.inl (hv.symm h)) (fun h => Or.inr ⟨h.2.1,h.1,h.2.2.symm⟩),
    fun x h => h.elim (hv.irrefl x) (fun h => h.2.2 rfl),?_,?_⟩
  · intro R h
    obtain ⟨hfin,hn,hcl'⟩ := hv.support R h
    exact ⟨hfin,hn,fun x hx y hy hn => Or.inl (hcl' x hx y hy hn)⟩
  · intro m r' z' b' hc
    rcases markers_side hd hf hc with hD|hZ
    · have hrD : range r'⊆D := by
        rintro _ ⟨i,rfl⟩
        rcases hc.matching i with hh|⟨j,hj,_⟩
        · exact (hd.T hh).2
        · exact (Set.disjoint_left.mp hf (hD (mem_range_self i)) (hj ▸ mem_range_self j)).elim
      exact hv.rule r' z' b' (hc.transfer ha (union_subset hrD hD))
    · obtain ⟨he,hb'⟩ := private_roots hd hf hc hZ
      change d.P (range r') ↔ b'=true
      rwa [he,hb']

include hd hr hf in
/-- The prescribed certificate really is present in the extension. -/
theorem certify_contains (hn : 3≤n) : Cert (certify d r z b) r z b := by
  refine ⟨hn,Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp hf (hr hx) hy),
    fun x hx y hy hne => Or.inr ⟨hx,hy,hne⟩,fun i => Or.inr ⟨i,rfl,rfl⟩,fun i => Or.inr ⟨i,rfl,rfl⟩,?_⟩
  intro i
  constructor
  · rintro (h|h)
    · exact (Set.disjoint_left.mp hf (hd.U h) (mem_range_self i)).elim
    · exact h.2
  · exact fun h => Or.inr ⟨mem_range_self i,h⟩

/-- Flip an uncertified hidden clique, keeping ALL visible relations. -/
def flipBit (d : Data A) (R : Set A) : Data A := {d with P := fun Q => if Q=R then ¬d.P Q else d.P Q}

theorem valid_flip {R : Set A} (hv : Valid d) (hR : R.Finite) (hn : 3≤R.ncard) (hc : Clique d R)
    (hno : ∀ {m} (r' z' : Fin m ↪ A) b', Cert d r' z' b' → range r'≠R) : Valid (flipBit d R) := by
  refine ⟨hv.symm,hv.irrefl,?_ ,?_⟩
  · intro Q h
    by_cases hq : Q=R
    · exact hq.symm ▸ ⟨hR,hn,hc⟩
    · exact hv.support Q (by simpa [flipBit,hq] using h)
  · intro m r' z' b' h
    have h' : Cert d r' z' b' := ⟨h.size,h.separate,h.clique,h.cycle,h.matching,h.sign⟩
    simpa [flipBit,hno r' z' b' h'] using hv.rule r' z' b' h'

#print axioms valid_certify
#print axioms certify_contains
#print axioms valid_flip
end
end HiddenClique
