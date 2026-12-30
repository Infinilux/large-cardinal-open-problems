import PartitionBalanced

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal
universe u
variable {α : Type u}

/-- Finite splitting of an infinite ambient cardinal, without any
regularity assumption on the cardinal. -/
noncomputable def equivFinProd (α : Type u) (n : ℕ) (hinf : ℵ₀≤#α) (hn : n≠0) : α ≃ α × Fin n := by
  apply Classical.choice
  apply Cardinal.eq.mp
  rw [Cardinal.mk_prod]
  simp only [lift_uzero,Cardinal.mk_fin,lift_natCast]
  exact (Cardinal.mul_eq_left hinf ((Cardinal.natCast_le_aleph0).trans hinf) (by exact_mod_cast hn)).symm

noncomputable def equivBoolProd (α : Type u) (hinf : ℵ₀≤#α) : α ≃ α × Bool := by
  apply Classical.choice
  apply Cardinal.eq.mp
  rw [Cardinal.mk_prod]
  simp only [lift_uzero,Cardinal.mk_fintype,Fintype.card_bool,lift_natCast]
  exact (Cardinal.mul_eq_left hinf ((Cardinal.natCast_le_aleph0).trans hinf) (by simp)).symm

/-- Restrict an involution to a union of its orbits. -/
noncomputable def toggleFun (s : Perm α) (p : α→Prop) (x : α) := if p x then s x else x

theorem toggleFun_inv (s : Perm α) (hs : Involutive s) (p : α→Prop)
    (hp : ∀ x, p (s x) ↔ p x) : Involutive (toggleFun s p) := by
  intro x
  by_cases h : p x
  · have h' := (hp _).mpr h
    simp only [toggleFun,ite_eq_left h,ite_eq_left h']
    exact hs _
  · simp [toggleFun,h]

noncomputable def toggle (s : Perm α) (hs : Involutive s) (p : α→Prop)
    (hp : ∀ x, p (s x) ↔ p x) : Perm α := (toggleFun_inv s hs p hp).toPerm _

theorem toggle_apply (s : Perm α) (hs : Involutive s) (p : α→Prop)
    (hp : ∀ x, p (s x) ↔ p x) (x : α) : toggle s hs p hp x = if p x then s x else x := rfl

theorem toggle_inv (s : Perm α) (hs : Involutive s) (p : α→Prop)
    (hp : ∀ x, p (s x) ↔ p x) : Involutive (toggle s hs p hp) := toggleFun_inv s hs p hp

/-- If the two-cycle family has maximal cardinality, split that family
into two equal large pieces. The two restricted involutions are balanced. -/
theorem split_rep_case {s : Perm α} (hs : Involutive s) (hinf : ℵ₀≤#α) (hr : #(Rep s)=#α) :
    ∃ u v : Perm α, Balanced u ∧ Balanced v ∧ s=u*v := by
  let E : Rep s ≃ α × Bool := (Cardinal.eq.mp hr).some.trans (equivBoolProd α hinf)
  let p : α→Prop := fun x => ∃ h : repPoint s x∈Rep s, (E ⟨repPoint s x,h⟩).2=true
  have hp (x : α) : p (s x) ↔ p x := by
    unfold p
    rw [repPoint_invariant hs]
  have hpn (x : α) : (¬ p (s x)) ↔ ¬ p x := not_congr (hp x)
  let u := toggle s hs p hp
  let v := toggle s hs (fun x => ¬p x) hpn
  let pt : Bool→α→α := fun b a => (E.symm (a,b)).val
  have hpt (b : Bool) : Injective (pt b) := by
    intro a a' h
    have he := E.symm.injective (Subtype.ext h)
    exact congrArg Prod.fst he
  have hpr (b : Bool) (a : α) : pt b a ∈ Rep s := (E.symm (a,b)).property
  have hpm (b : Bool) (a : α) : p (pt b a) ↔ b=true := by
    have hh : repPoint s (pt b a)=pt b a := ite_eq_left (hpr b a)
    unfold p
    simp only [hh]
    constructor
    · rintro ⟨h,hE⟩
      change (E (E.symm (a,b))).2=true at hE
      simpa using hE
    · intro h
      refine ⟨hpr b a,?_⟩
      change (E (E.symm (a,b))).2=true
      simpa
  have huf (a : α) : pt false a∈Fixed u := by
    change u (pt false a)=pt false a
    rw [toggle_apply,ite_eq_right]
    exact fun h => Bool.false_ne_true ((hpm false a).mp h)
  have hum (a : α) : pt true a∈Moved u := by
    change u (pt true a)≠pt true a
    rw [toggle_apply,ite_eq_left ((hpm true a).mpr rfl)]
    exact rep_moved (hpr true a)
  have hvf (a : α) : pt true a∈Fixed v := by
    change v (pt true a)=pt true a
    rw [toggle_apply,ite_eq_right]
    exact not_not.mpr ((hpm true a).mpr rfl)
  have hvm (a : α) : pt false a∈Moved v := by
    change v (pt false a)≠pt false a
    rw [toggle_apply,ite_eq_left]
    · exact rep_moved (hpr false a)
    · exact fun h => Bool.false_ne_true ((hpm false a).mp h)
  have huF : #α≤ #(Fixed u) := mk_le_of_injective (f:=fun a => ⟨pt false a,huf a⟩) (fun _ _ he => hpt false (congrArg (fun z : Fixed u => z.val) he))
  have huM : #α≤ #(Moved u) := mk_le_of_injective (f:=fun a => ⟨pt true a,hum a⟩) (fun _ _ he => hpt true (congrArg (fun z : Moved u => z.val) he))
  have hvF : #α≤ #(Fixed v) := mk_le_of_injective (f:=fun a => ⟨pt true a,hvf a⟩) (fun _ _ he => hpt true (congrArg (fun z : Fixed v => z.val) he))
  have hvM : #α≤ #(Moved v) := mk_le_of_injective (f:=fun a => ⟨pt false a,hvm a⟩) (fun _ _ he => hpt false (congrArg (fun z : Moved v => z.val) he))
  refine ⟨u,v,balanced_from_full_moved u (toggle_inv s hs p hp) hinf huF huM,
    balanced_from_full_moved v (toggle_inv s hs _ hpn) hinf hvF hvM,?_⟩
  ext x
  change s x=u (v x)
  by_cases h : p x
  · have hv : v x=x := by rw [toggle_apply,ite_eq_right (not_not.mpr h)]
    rw [hv,toggle_apply,ite_eq_left h]
  · have hv : v x=s x := by rw [toggle_apply,ite_eq_left h]
    rw [hv,toggle_apply,ite_eq_right ((not_congr (hp x)).mpr h)]

/-- Lift a permutation of the genuinely fixed points to the whole base,
acting identically elsewhere. -/
noncomputable def fixedActFun (s : Perm α) (p : Perm (Fixed s)) (x : α) : α :=
  if h : x∈Fixed s then (p ⟨x,h⟩).val else x

theorem fixedActFun_inv (s : Perm α) (p : Perm (Fixed s)) (hp : Involutive p) : Involutive (fixedActFun s p) := by
  intro x
  by_cases h : x∈Fixed s
  · have h' : (p ⟨x,h⟩).val ∈ Fixed s := (p ⟨x,h⟩).property
    simp only [fixedActFun,dite_eq_left h,dite_eq_left h']
    exact congrArg Subtype.val (hp ⟨x,h⟩)
  · simp [fixedActFun,h]

noncomputable def fixedAct (s : Perm α) (p : Perm (Fixed s)) (hp : Involutive p) : Perm α :=
  (fixedActFun_inv s p hp).toPerm _

theorem fixedAct_fixed (s : Perm α) (p : Perm (Fixed s)) (hp : Involutive p) {x : α} (h : x∈Fixed s) :
    fixedAct s p hp x = (p ⟨x,h⟩).val := by simp [fixedAct,fixedActFun,h]

theorem fixedAct_other (s : Perm α) (p : Perm (Fixed s)) (hp : Involutive p) {x : α} (h : x∉Fixed s) :
    fixedAct s p hp x=x := by simp [fixedAct,fixedActFun,h]

theorem fixedAct_commute (s : Perm α) (_hs : Involutive s) (p : Perm (Fixed s)) (hp : Involutive p) (x : α) :
    s (fixedAct s p hp x) = fixedAct s p hp (s x) := by
  by_cases h : x∈Fixed s
  · have he : s x=x := h
    rw [he,fixedAct_fixed s p hp h]
    exact (p ⟨x,h⟩).property
  · have h' : s x∉Fixed s := fun he => h (s.injective he)
    rw [fixedAct_other s p hp h,fixedAct_other s p hp h']

/-- If fewer than maximally many two-cycles occur, the fixed-point set is
maximal. Split it into three large pieces, exchange two and retain one. -/
theorem split_fixed_case (s : Perm α) (hs : Involutive s) (hinf : ℵ₀≤#α) (hr : #(Rep s)<#α) :
    ∃ u v : Perm α, Balanced u ∧ Balanced v ∧ s=u*v := by
  have hf : #(Fixed s)=#α := by
    apply le_antisymm (mk_subtype_le _)
    by_contra! hh
    have hrep := Cardinal.mul_lt_of_lt hinf hr (lt_of_lt_of_le (show (2:Cardinal)<ℵ₀ by simp) hinf)
    have hlt := Cardinal.add_lt_of_lt hinf hh hrep
    rw [← card_fixed_rep s hs] at hlt
    exact lt_irrefl _ hlt
  let E : Fixed s ≃ α × Fin 3 := (Cardinal.eq.mp hf).some.trans (equivFinProd α 3 hinf (by decide))
  let q : Perm (α × Fin 3) := Equiv.prodCongr (Equiv.refl α) (Equiv.swap 0 1)
  let p : Perm (Fixed s) := E.trans (q.trans E.symm)
  have hp : Involutive p := by
    intro x
    change E.symm (q (E (E.symm (q (E x)))))=x
    rw [Equiv.apply_symm_apply]
    apply E.injective
    rw [Equiv.apply_symm_apply]
    have hswa : ∀ z : Fin 3, Equiv.swap 0 1 (Equiv.swap 0 1 z)=z := fun z => congrArg (fun e : Perm (Fin 3) => e z) (Equiv.swap_swap 0 1)
    exact Prod.ext rfl (hswa (E x).2)
  let r := fixedAct s p hp
  let u := s*r
  have hrI : Involutive r := fixedActFun_inv s p hp
  have huI : Involutive u := by
    intro x
    change s (r (s (r x)))=x
    rw [← fixedAct_commute s hs p hp (r x)]
    change s (s (r (r x)))=x
    rw [hrI]
    exact hs x
  let pt : Fin 3 → α→α := fun i a => (E.symm (a,i)).val
  have hpt (i : Fin 3) : Injective (pt i) := by
    intro a b h
    exact congrArg Prod.fst (E.symm.injective (Subtype.ext h))
  have hpt_fix (i : Fin 3) (a : α) : pt i a∈Fixed s := (E.symm (a,i)).property
  have hract (i : Fin 3) (a : α) : r (pt i a)=pt (Equiv.swap 0 1 i) a := by
    rw [fixedAct_fixed s p hp (hpt_fix i a)]
    change (p (E.symm (a,i))).val=(E.symm (a,Equiv.swap 0 1 i)).val
    simp [p,q]
  have hufix (i : Fin 3) (a : α) : u (pt i a)=r (pt i a) := by
    change s (r (pt i a))=r (pt i a)
    rw [hract]
    exact hpt_fix _ _
  have hfix (a : α) : pt 2 a∈Fixed r := by
    change r (pt 2 a)=pt 2 a
    rw [hract, Equiv.swap_apply_of_ne_of_ne (by decide : (2:Fin 3)≠0) (by decide : (2:Fin 3)≠1)]
  have hmov (a : α) : pt 0 a∈Moved r := by
    change r (pt 0 a)≠pt 0 a
    rw [hract]
    simp only [Equiv.swap_apply_left]
    intro h
    have he := congrArg Prod.snd (E.symm.injective (Subtype.ext h))
    exact (show (1:Fin 3)≠0 by decide) he
  have hfixu (a : α) : pt 2 a∈Fixed u := by simpa [Fixed,hufix] using hfix a
  have hmovu (a : α) : pt 0 a∈Moved u := by simpa [Moved,hufix] using hmov a
  have hrF : #α≤ #(Fixed r) := mk_le_of_injective (f:=fun a => ⟨pt 2 a,hfix a⟩) (fun _ _ he => hpt 2 (congrArg (fun z : Fixed r => z.val) he))
  have hrM : #α≤ #(Moved r) := mk_le_of_injective (f:=fun a => ⟨pt 0 a,hmov a⟩) (fun _ _ he => hpt 0 (congrArg (fun z : Moved r => z.val) he))
  have huF : #α≤ #(Fixed u) := mk_le_of_injective (f:=fun a => ⟨pt 2 a,hfixu a⟩) (fun _ _ he => hpt 2 (congrArg (fun z : Fixed u => z.val) he))
  have huM : #α≤ #(Moved u) := mk_le_of_injective (f:=fun a => ⟨pt 0 a,hmovu a⟩) (fun _ _ he => hpt 0 (congrArg (fun z : Moved u => z.val) he))
  refine ⟨u,r,balanced_from_full_moved u huI hinf huF huM,balanced_from_full_moved r hrI hinf hrF hrM,?_⟩
  ext x
  change s x=s (r (r x))
  rw [hrI]

theorem involution_two_balanced (s : Perm α) (hs : Involutive s) (hinf : ℵ₀≤#α) :
    ∃ u v : Perm α, Balanced u ∧ Balanced v ∧ s=u*v := by
  rcases (mk_subtype_le (fun x => x∈Rep s)).eq_or_lt with h|h
  · exact split_rep_case hs hinf h
  · exact split_fixed_case s hs hinf h

theorem exists_balanced (hinf : ℵ₀≤#α) : ∃ t : Perm α, Balanced t := by
  obtain ⟨t,_,ht,_,_⟩ := involution_two_balanced (1 : Perm α) (fun _ => rfl) hinf
  exact ⟨t,ht⟩

/-- Every permutation is a product of precisely four conjugates of any one
balanced involution, uniformly for infinite cardinals. -/
theorem four_conjugates (g t : Perm α) (ht : Balanced t) (hinf : ℵ₀≤#α) :
    ∃ a b c d : Perm α, g=(a*t*a⁻¹)*(b*t*b⁻¹)*(c*t*c⁻¹)*(d*t*d⁻¹) := by
  obtain ⟨u,v,hu,hv,hg⟩ := two_involutions g
  obtain ⟨u1,u2,h1,h2,hu'⟩ := involution_two_balanced u hu hinf
  obtain ⟨v1,v2,h3,h4,hv'⟩ := involution_two_balanced v hv hinf
  obtain ⟨a,ha⟩ := balanced_conjugate h1 ht
  obtain ⟨b,hb⟩ := balanced_conjugate h2 ht
  obtain ⟨c,hc⟩ := balanced_conjugate h3 ht
  obtain ⟨d,hd⟩ := balanced_conjugate h4 ht
  exact ⟨a,b,c,d,by rw [hg,hu',hv',ha,hb,hc,hd,mul_assoc (a*t*a⁻¹ * (b*t*b⁻¹))]⟩

end Venkataramani

#print axioms Venkataramani.four_conjugates
