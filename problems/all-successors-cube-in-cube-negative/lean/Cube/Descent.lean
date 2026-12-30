module

public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# A cyclic obstruction using only first-kind subadditivity

All labels are well ordered. The three sets may overlap. We extract
mutual strict cofinality from a putative homogeneous box, so no thinning
of the sets or case distinction on their suprema is needed.
-/
@[expose] public section

namespace Cube
universe u v

variable {X : Type u} {I : Type v} [LinearOrder X] [LinearOrder I]
variable {d : X → X → I} {A B C : Set X}

def Subadditive (d : X → X → I) : Prop :=
  ∀ ⦃x y z⦄, x < y → y < z → d x z ≤ max (d x y) (d y z)

/-- If A is bounded by z, a point strictly below z has rank above i. -/
def Large (d : X → X → I) (A : Set X) : Prop :=
  ∀ z i, (∀ a ∈ A, a ≤ z) → ∃ a ∈ A, a < z ∧ i < d a z

/-- Lexicographic comparison, with the original point breaking ties.
The weak comparison accommodates equal entries on overlapping sides. -/
def Before (d : X → X → I) (x y z : X) : Prop :=
  d x z < d y z ∨ (d x z = d y z ∧ x ≤ y)

theorem reverse {x y z} (h : ¬ Before d x y z) : Before d y x z := by
  rcases lt_trichotomy (d x z) (d y z) with hl | he | hg
  · exact False.elim (h (.inl hl))
  · exact .inr ⟨he.symm, le_of_not_ge (fun e => h (.inr ⟨he, e⟩))⟩
  · exact .inl hg

theorem drop (hd : Subadditive d) {x y z} (hxy : x < y) (hyz : y < z)
    (h : Before d y x z) : d y z < d x y := by
  have hl : d y z < d x z := h.elim id (fun e => False.elim (hxy.not_ge e.2))
  exact lt_of_not_ge fun he => hl.not_ge ((hd hxy hyz).trans (max_le he le_rfl))

/-- Comparison forced at the largest coordinate of a rotated box. -/
def Rule (d : X → X → I) (A B C : Set X) : Prop :=
  ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → ∀ ⦃c⦄, c ∈ C →
    a < c → b < c → Before d a b c

def Cross (A B : Set X) : Prop := ∀ ⦃a⦄, a ∈ A → ∃ b ∈ B, a < b

theorem Cross.comp (h : Cross A B) (g : Cross B C) : Cross A C := by
  intro a ha
  obtain ⟨b,hb,hab⟩ := h ha
  obtain ⟨c,hc,hbc⟩ := g hb
  exact ⟨c,hc,lt_trans hab hbc⟩

theorem extend (ha : Large d A) (hc : Rule d A B C)
    {b c} (hb : b ∈ B) (h : c ∈ C) (hbc : b < c) : ∃ a ∈ A, c < a := by
  by_contra hn
  obtain ⟨a,hA,hac,hd⟩ := ha c (d b c) (fun a hA => le_of_not_gt fun e => hn ⟨a,hA,e⟩)
  exact (hc hA hb h hac hbc).elim (fun e => hd.asymm e) (fun e => hd.ne e.1.symm)

/-- The extra intermediate point is needed if the chosen b is already
above c. This also covers coincident suprema or last elements. -/
theorem cross (ha : Large d A) (hb : B.Nonempty) (hc : Large d C)
    (r : Rule d A B C) (s : Rule d C A B) : Cross C A := by
  intro c hC
  obtain ⟨b,hB⟩ := hb
  rcases lt_or_ge b c with hbc | hcb
  · exact extend ha r hB hC hbc
  by_contra hn
  obtain ⟨a,hA,hac,_⟩ := ha c (d b c) (fun a hA => le_of_not_gt fun e => hn ⟨a,hA,e⟩)
  obtain ⟨c',hC',hbc'⟩ := extend hc s hA hB (lt_of_lt_of_le hac hcb)
  obtain ⟨a',hA',hc'a'⟩ := extend ha r hB hC' hbc'
  exact hn ⟨a',hA',lt_of_le_of_lt hcb (lt_trans hbc' hc'a')⟩

theorem no_cycle [WellFoundedLT I] (hd : Subadditive d)
    (na : A.Nonempty) (nb : B.Nonempty) (nc : C.Nonempty)
    (ha : Large d A) (hb : Large d B) (hc : Large d C)
    (ra : Rule d B C A) (rb : Rule d C A B) (rc : Rule d A B C) : False := by
  have ab := cross hb nc ha ra rc
  have bc := cross hc na hb rb ra
  have ca := cross ha nb hc rc rb
  have cb := ca.comp ab
  have ba := bc.comp ca
  have ac := ab.comp bc
  let S : Set I := {i | ∃ c ∈ C, ∃ b ∈ B, c < b ∧ i = d c b}
  have ne : S.Nonempty := by
    obtain ⟨c,hc'⟩ := nc
    obtain ⟨b,hb',lt⟩ := cb hc'
    exact ⟨d c b,c,hc',b,hb',lt,rfl⟩
  obtain ⟨c,hC,b,hB,hcb,e⟩ := wellFounded_lt.min_mem S ne
  obtain ⟨a,hA,hba⟩ := ba hB
  obtain ⟨c',hC',hac'⟩ := ac hA
  obtain ⟨b',hB',hc'b'⟩ := cb hC'
  have h₁ := drop hd hcb hba (ra hB hC hA hba (lt_trans hcb hba))
  have h₂ := drop hd hba hac' (rc hA hB hC' hac' (lt_trans hba hac'))
  have h₃ := drop hd hac' hc'b' (rb hC' hA hB' hc'b' (lt_trans hac' hc'b'))
  apply wellFounded_lt.not_lt_min S (x := d c' b') ⟨c',hC',b',hB',hc'b',rfl⟩
  rw [e]
  exact lt_trans h₃ (lt_trans h₂ h₁)

def Positive (d : X → X → I) (a b c : X) : Prop :=
  (b < a ∧ c < a ∧ Before d b c a) ∨
  (c < b ∧ a < b ∧ Before d c a b) ∨
  (a < c ∧ b < c ∧ Before d a b c)

noncomputable def color (d : X → X → I) (a b c : X) : Bool :=
  open Classical in decide (Positive d a b c)

theorem color_iff (a b c : X) : color d a b c = true ↔ Positive d a b c := by
  classical
  exact decide_eq_true_iff

/-- Both colours occur on pairwise-distinct triples, even if the three
sets overlap. Thus the colouring on diagonals is irrelevant. -/
theorem nonconstant [WellFoundedLT I] (hd : Subadditive d)
    (na : A.Nonempty) (nb : B.Nonempty) (nc : C.Nonempty)
    (ha : Large d A) (hb : Large d B) (hc : Large d C) (v : Bool) :
    ¬ ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a ≠ b → b ≠ c → c ≠ a → color d a b c = v := by
  intro h
  cases v with
  | true =>
    have pos {a b c} (x : a ∈ A) (y : b ∈ B) (z : c ∈ C) (l : a ≠ b) (m : b ≠ c) (n : c ≠ a) :=
      (color_iff a b c).mp (h a x b y c z l m n)
    apply no_cycle hd na nb nc ha hb hc
    · intro b y c z a x l m
      by_cases e : b = c
      · subst b
        exact .inr ⟨rfl,le_rfl⟩
      rcases pos x y z l.ne' e m.ne with u|u|u
      · exact u.2.2
      · exact False.elim (l.asymm u.2.1)
      · exact False.elim (m.asymm u.1)
    · intro c z a x b y l m
      by_cases e : c = a
      · subst c
        exact .inr ⟨rfl,le_rfl⟩
      rcases pos x y z m.ne l.ne' e with u|u|u
      · exact False.elim (m.asymm u.1)
      · exact u.2.2
      · exact False.elim (l.asymm u.2.1)
    · intro a x b y c z l m
      by_cases e : a = b
      · subst a
        exact .inr ⟨rfl,le_rfl⟩
      rcases pos x y z e m.ne l.ne' with u|u|u
      · exact False.elim (l.asymm u.2.1)
      · exact False.elim (m.asymm u.1)
      · exact u.2.2
  | false =>
    have neg {a b c} (x : a ∈ A) (y : b ∈ B) (z : c ∈ C) (l : a ≠ b) (m : b ≠ c) (n : c ≠ a) :
        ¬ Positive d a b c :=
      fun e => Bool.false_ne_true ((h a x b y c z l m n).symm.trans ((color_iff a b c).mpr e))
    apply no_cycle hd na nc nb ha hc hb
    · intro c z b y a x l m
      by_cases e : b = c
      · subst b
        exact .inr ⟨rfl,le_rfl⟩
      exact reverse (fun g => neg x y z m.ne' e l.ne (.inl ⟨m,l,g⟩))
    · intro b y a x c z l m
      by_cases e : a = b
      · subst a
        exact .inr ⟨rfl,le_rfl⟩
      exact reverse (fun g => neg x y z e l.ne m.ne' (.inr (.inr ⟨m,l,g⟩)))
    · intro a x c z b y l m
      by_cases e : c = a
      · subst c
        exact .inr ⟨rfl,le_rfl⟩
      exact reverse (fun g => neg x y z l.ne m.ne' e (.inr (.inl ⟨m,l,g⟩)))

end Cube
