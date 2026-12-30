import Std

namespace WildMatchingRamsey

def Copy {V W : Type} (E : V → V → Prop) (F : W → W → Prop) : Prop :=
  ∃ f : V → W, Function.Injective f ∧ ∀ ⦃a b⦄, E a b → F (f a) (f b)

def Nonbipartite {V : Type} (E : V → V → Prop) : Prop :=
  ∀ s : V → Bool, ∃ a b, E a b ∧ s a = s b

def MatchingCut {V : Type} (E : V → V → Prop) (s : V → Bool) : Prop :=
  ∀ ⦃a b c⦄, E a b → E a c → s a ≠ s b → s a ≠ s c → b = c

def MatchingImmune {V : Type} (E : V → V → Prop) : Prop :=
  ∀ s : V → Bool, MatchingCut E s → ∀ a b, s a = s b

def wild {W : Type} (a b : W × Bool) : Prop :=
  a.1 = b.1 ∧ a.2 ≠ b.2

def usable {W C : Type} (color : W → W → C) (i : Option C)
    (a b : W × Bool) : Prop :=
  a ≠ b ∧ (wild a b ∨
    match i with
    | none => a.2 ≠ b.2
    | some j => a.2 = b.2 ∧ color a.1 b.1 = j)

theorem wild_matching {W : Type} {a b c : W × Bool}
    (hab : wild a b) (hac : wild a c) : b = c := by
  apply Prod.ext
  · exact hab.1.symm.trans hac.1
  · have hb := hab.2
    have hc := hac.2
    cases h0 : a.2 <;> cases h1 : b.2 <;> cases h2 : c.2 <;> simp_all

theorem wild_perfect {W : Type} (a : W × Bool) :
    ∃ b, wild a b ∧ ∀ c, wild a c → c = b := by
  have h : wild a (a.1, !a.2) := by
    exact ⟨rfl, by change a.2 ≠ !a.2; cases a.2 <;> decide⟩
  exact ⟨_, h, fun _ hc => wild_matching hc h⟩

/-- Section 2, Lemma 2: the two-layer host has no usable monochromatic copy.
The wild perfect matching is the vertical pairing, and `none` is the extra color. -/
theorem two_layer {V W C : Type} {E : V → V → Prop}
    (hn : Nonbipartite E) (hm : MatchingImmune E)
    (color : W → W → C)
    (avoid : ∀ i, ¬ Copy E (fun a b => a ≠ b ∧ color a b = i)) :
    ∀ i, ¬ Copy E (usable color i) := by
  intro i ⟨f, hf, he⟩
  cases i with
  | none =>
    obtain ⟨a,b,hab,hs⟩ := hn (fun a => (f a).2)
    rcases (he hab).2 with hw | hd
    · exact hw.2 hs
    · exact hd hs
  | some j =>
    have hc : MatchingCut E (fun a => (f a).2) := by
      intro a b c hab hac hb hc
      have getWild {x y : V} (hxy : E x y) (hs : (f x).2 ≠ (f y).2) :
          wild (f x) (f y) := by
        rcases (he hxy).2 with h | h
        · exact h
        · exact False.elim (hs h.1)
      exact hf (wild_matching (getWild hab hb) (getWild hac hc))
    have constant := hm _ hc
    apply avoid j
    refine ⟨fun a => (f a).1, ?_, ?_⟩
    · intro a b hab
      exact hf (Prod.ext hab (constant a b))
    · intro a b hab
      have h := he hab
      refine ⟨?_, ?_⟩
      · intro hp
        exact h.1 (Prod.ext hp (constant a b))
      · rcases h.2 with hw | hh
        · exact False.elim (hw.2 (constant a b))
        · exact hh.2

abbrev triangle (a b : Fin 3) : Prop := a ≠ b

theorem triangle_nonbipartite : Nonbipartite triangle := by
  intro s
  by_cases h01 : s 0 = s 1
  · exact ⟨0, 1, by decide, h01⟩
  by_cases h02 : s 0 = s 2
  · exact ⟨0, 2, by decide, h02⟩
  exact ⟨1, 2, by decide, by
    cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;> simp_all⟩

theorem triangle_matching_immune : MatchingImmune triangle := by
  intro s hs a b
  by_cases h : s a = s b
  · exact h
  exfalso
  have hab : a ≠ b := by intro e; subst b; exact h rfl
  have hc : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
    by_cases h0 : a = 0 ∨ b = 0
    · by_cases h1 : a = 1 ∨ b = 1
      · exact ⟨2, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  obtain ⟨c,hca,hcb⟩ := hc
  by_cases hsc : s a = s c
  · exact hca (hs (Ne.symm hab) (Ne.symm hcb) (Ne.symm h)
      (fun e => h (hsc.trans e.symm))).symm
  · exact hcb (hs hab (Ne.symm hca) h hsc).symm

theorem triangle_two_layer {W C : Type} (color : W → W → C)
    (avoid : ∀ i, ¬ Copy triangle (fun a b => a ≠ b ∧ color a b = i)) :
    ∀ i, ¬ Copy triangle (usable color i) :=
  two_layer triangle_nonbipartite triangle_matching_immune color avoid

/-- Section 4: the integer form of the lower comparison in (2).
The three inputs are the numerical bounds (4), (5) in its weakened form,
and (7); this checks their combination, not the entire core-pruning lemma. -/
theorem triangular_core_bound {k g P R rG rM : Nat}
    (hk : 2 ≤ k) (hM : 2 * (P-1) + 1 ≤ rM)
    (hR : R ≤ k * (P-1) + 2) (hG : rG ≤ (2*k*(g-1)+1)*R) :
    rG ≤ k*(2*k*(g-1)+1)*rM := by
  have h : R ≤ k*rM := calc
    R ≤ k*(P-1)+2 := hR
    _ ≤ k*(P-1)+k := Nat.add_le_add_left hk _
    _ = k*((P-1)+1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ k*rM := Nat.mul_le_mul_left _ (by omega)
  calc
    rG ≤ (2*k*(g-1)+1)*R := hG
    _ ≤ (2*k*(g-1)+1)*(k*rM) := Nat.mul_le_mul_left _ h
    _ = k*(2*k*(g-1)+1)*rM := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2*k*(g-1)+1) k]

#print axioms wild_perfect
#print axioms two_layer
#print axioms triangle_two_layer
#print axioms triangular_core_bound
end WildMatchingRamsey
