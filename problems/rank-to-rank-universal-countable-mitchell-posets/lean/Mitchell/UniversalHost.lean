import Mitchell.LayeredTheory

/-! # Universality beyond two layers -/
namespace Mitchell
open V
universe u v

/-- The reflexive closure of the order is cylinder-closed on the given
binary labels. This expresses precisely the needed product separation,
without assuming a topology on the Lean carrier. -/
def ClosedOrder {P : Type v} (r : P → P → Prop) (c : P → Branch) : Prop :=
  ∀ s t, s ≠ t → ¬ r s t → ∃ a b : List Bool,
    InCylinder a (c s) ∧ InCylinder b (c t) ∧
      ∀ x y, InCylinder a (c x) → InCylinder b (c y) → x ≠ y ∧ ¬ r x y

namespace ClosedOrder
variable {P : Type v} {r : P → P → Prop} {c : P → Branch}

def downset (c : P → Branch) (r : P → P → Prop) (n : Nat) (x : P) : Prop :=
  ∃ b : List Bool, bits b = n ∧ ∃ y, (x = y ∨ r x y) ∧ InCylinder b (c y)

/-- A basic rectangle excluding the reflexive order supplies a downset
containing the second point and excluding the first. -/
def cuts (hr : Strict r) (h : ClosedOrder r c)
    (color : P → Nat) (apart : ∀ ⦃s t⦄, r s t → color s ≠ color t) : Cuts r where
  color := color
  apart := fun h => apart h
  test := downset c r
  down := by
    intro n s t hst ⟨b,hb,y,ht,hy⟩
    exact ⟨b,hb,y,.inr (ht.elim (fun e => e ▸ hst) (hr.trans hst)),hy⟩
  split := by
    intro s t hn hst
    obtain ⟨a,b,ha,hb,hsep⟩ := h s t hn hst
    refine ⟨bits b,⟨b,rfl,t,.inl rfl,hb⟩,?_⟩
    rintro ⟨b',he,y,hs,hy⟩
    have e := bits_injective he
    subst b'
    exact hs.elim (hsep s y ha hy).1 (hsep s y ha hy).2

end ClosedOrder

/-- The closed-order theorem does not restrict the carrier to two layers,
or force the different critical-point classes to be linearly ordered. -/
theorem grouped_closed_order {lam : V.{u}} {P : Type v} {r : P → P → Prop}
    (E₀ : RankExtender lam) (hr : Strict r) (c : P → Branch)
    (h : ClosedOrder r c) (color : P → Nat)
    (apart : ∀ ⦃s t⦄, r s t → color s ≠ color t) :
    ∃ (F : P → RankExtender lam) (E : P → V.{u}),
      (∀ s, E s = (F s).A.groupedCode (F s).good) ∧ Function.Injective E ∧
      (∀ s t, (F s).crit = (F t).crit ↔ color s = color t) ∧
      ∀ s t, (F t).target (E s) ↔ r s t :=
  grouped_from_separating_downsets E₀ hr (ClosedOrder.cuts hr h color apart)

namespace RankedHost

abbrev Vertex := Nat × Branch

def order (s t : Vertex) : Prop :=
  s.1 < t.1 ∧ ∀ n, t.2 n = true → s.2 n = true

theorem strict : Strict order where
  irrefl _ h := Nat.lt_irrefl _ h.1
  trans h k := ⟨Nat.lt_trans h.1 k.1,fun n e => h.2 n (k.2 n e)⟩

def layerBit (b : Bool) (i k : Nat) (x : Vertex) : Prop :=
  x.1 < i ∨ (x.1 = i ∧ x.2 k = b)

def test (n : Nat) (x : Vertex) : Prop :=
  match n % 4 with
  | 0 => x.2 (n/4) = true
  | 1 => x.1 ≤ n/4
  | 2 => ∃ i k, n/4 = Slots.cell i k ∧ layerBit true i k x
  | _ => ∃ i k, n/4 = Slots.cell i k ∧ layerBit false i k x

private theorem layerBit_down {b : Bool} {i k : Nat} {x y : Vertex}
    (h : order x y) (hb : layerBit b i k y) : layerBit b i k x := by
  have hlt := h.1
  exact .inl (by rcases hb with hb | ⟨hb,_⟩ <;> omega)

def cuts : Cuts order where
  color := Prod.fst
  apart := fun h => Nat.ne_of_lt h.1
  test := test
  down := by
    intro n s t h hs
    have he : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
    rcases he with he|he|he|he
    · simp only [test,he] at hs ⊢
      exact h.2 _ hs
    · simp only [test,he] at hs ⊢
      exact Nat.le_trans (Nat.le_of_lt h.1) hs
    · simp only [test,he] at hs ⊢
      obtain ⟨i,k,e,hb⟩ := hs
      exact ⟨i,k,e,layerBit_down h hb⟩
    · simp only [test,he] at hs ⊢
      obtain ⟨i,k,e,hb⟩ := hs
      exact ⟨i,k,e,layerBit_down h hb⟩
  split := by
    rintro ⟨i,x⟩ ⟨j,y⟩ hne hn
    by_cases hlt : i < j
    · have e : ∃ k, y k = true ∧ x k ≠ true := Classical.byContradiction fun h =>
        hn ⟨hlt,fun k hy => Classical.byContradiction fun hx => h ⟨k,hy,hx⟩⟩
      obtain ⟨k,hy,hx⟩ := e
      have hm : (4*k)%4 = 0 := by omega
      have hd : (4*k)/4 = k := by omega
      exact ⟨4*k,by simpa [test,hm,hd] using hy,by simpa [test,hm,hd] using hx⟩
    · by_cases he : i = j
      · subst j
        have hxy : x ≠ y := fun h => hne (congrArg (Prod.mk i) h)
        obtain ⟨k,hk⟩ : ∃ k, x k ≠ y k := Classical.byContradiction fun h =>
          hxy (funext fun k => Classical.byContradiction fun h' => h ⟨k,h'⟩)
        cases hy : y k
        · have hm : (4*Slots.cell i k+3)%4 = 3 := by omega
          have hd : (4*Slots.cell i k+3)/4 = Slots.cell i k := by omega
          refine ⟨4*Slots.cell i k+3,?_ ,?_⟩
          · simp only [test,hm,hd]
            exact ⟨i,k,rfl,.inr ⟨rfl,hy⟩⟩
          · simp only [test,hm,hd]
            rintro ⟨l,m,e,h⟩
            obtain ⟨rfl,rfl⟩ := Slots.cell_inj e
            exact h.elim (Nat.lt_irrefl _) (fun e => hk (e.2.trans hy.symm))
        · have hm : (4*Slots.cell i k+2)%4 = 2 := by omega
          have hd : (4*Slots.cell i k+2)/4 = Slots.cell i k := by omega
          refine ⟨4*Slots.cell i k+2,?_ ,?_⟩
          · simp only [test,hm,hd]
            exact ⟨i,k,rfl,.inr ⟨rfl,hy⟩⟩
          · simp only [test,hm,hd]
            rintro ⟨l,m,e,h⟩
            obtain ⟨rfl,rfl⟩ := Slots.cell_inj e
            exact h.elim (Nat.lt_irrefl _) (fun e => hk (e.2.trans hy.symm))
      · have hgt : j < i := by omega
        have hm : (4*j+1)%4 = 1 := by omega
        have hd : (4*j+1)/4 = j := by omega
        refine ⟨4*j+1,?_ ,?_⟩
        · simp [test,hm,hd]
        · simp [test,hm,hd,Nat.not_le_of_lt hgt]

noncomputable def encode {P : Type v} {r : P → P → Prop}
    (C : Cuts r) (grade : P → Nat) (s : P) : Vertex :=
  open Classical in (grade s,fun n => decide (C.test n s))

theorem encode_test {P : Type v} {r : P → P → Prop}
    (C : Cuts r) (grade : P → Nat) (s : P) (n : Nat) :
    (encode C grade s).2 n = true ↔ C.test n s := by
  classical
  simp [encode]

theorem encode_order {P : Type v} {r : P → P → Prop}
    (C : Cuts r) (grade : P → Nat) (rise : ∀ ⦃s t⦄, r s t → grade s < grade t)
    (s t : P) : order (encode C grade s) (encode C grade t) ↔ r s t := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hne : s ≠ t := fun e => by subst t; exact Nat.lt_irrefl _ h.1
    obtain ⟨n,ht,hs⟩ := C.split hne hn
    exact hs ((encode_test C grade s n).mp (h.2 n ((encode_test C grade t n).mpr ht)))
  · intro h
    exact ⟨rise h,fun n ht => (encode_test C grade s n).mpr (C.down h ((encode_test C grade t n).mp ht))⟩

theorem encode_injective {P : Type v} {r : P → P → Prop}
    (C : Cuts r) (grade : P → Nat) (rise : ∀ ⦃s t⦄, r s t → grade s < grade t) :
    Function.Injective (encode C grade) := by
  intro s t h
  apply Classical.byContradiction
  intro hne
  have hg : grade s = grade t := congrArg Prod.fst h
  have hn : ¬ r s t := fun he => (Nat.ne_of_lt (rise he)) hg
  obtain ⟨n,ht,hs⟩ := C.split hne hn
  have ht' := (encode_test C grade t n).mpr ht
  rw [← h] at ht'
  exact hs ((encode_test C grade s n).mp ht')

end RankedHost

/-- A single induced family of grouped extenders contains every countably
separated-poset realization with an increasing natural-number grading.
The critical point of the image depends exactly on the grade. -/
theorem one_universal_ranked_family {lam : V.{u}} (E₀ : RankExtender lam) :
    ∃ (F : RankedHost.Vertex → RankExtender lam) (E : RankedHost.Vertex → V.{u}),
      (∀ s, E s = (F s).A.groupedCode (F s).good) ∧ Function.Injective E ∧
      (∀ s t, (F s).crit = (F t).crit ↔ s.1 = t.1) ∧
      ∀ {P : Type v} {r : P → P → Prop} (_C : Cuts r) (grade : P → Nat)
        (_rise : ∀ ⦃s t⦄, r s t → grade s < grade t),
        ∃ i : P → RankedHost.Vertex, Function.Injective i ∧
          (∀ s, (i s).1 = grade s) ∧
          (∀ s t, (F (i s)).crit = (F (i t)).crit ↔ grade s = grade t) ∧
          ∀ s t, (F (i t)).target (E (i s)) ↔ r s t := by
  obtain ⟨F,E,hE,hinj,hcrit,hord⟩ :=
    grouped_from_separating_downsets E₀ RankedHost.strict RankedHost.cuts
  exact ⟨F,E,hE,hinj,hcrit,fun C grade rise =>
    ⟨RankedHost.encode C grade,RankedHost.encode_injective C grade rise,fun _ => rfl,
      fun s t => hcrit _ _,fun s t => (hord _ _).trans (RankedHost.encode_order C grade rise s t)⟩⟩

end Mitchell

#print axioms Mitchell.grouped_closed_order
#print axioms Mitchell.one_universal_ranked_family
