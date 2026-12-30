import TraceLocalEquation
import QuotientForcing

namespace TraceIdeal
open TraceQuotient
open Chromatic (Branch)

def Diff (X Y : Points) : Points := fun i => X i ∧ ¬Y i
def SymDiff (X Y : Points) : Points := fun i => Diff X Y i ∨ Diff Y X i

def LeLocal (e : Nat → Branch) (s : Node) (X Y : Points) : Prop :=
  LaverSmall e (Diff X Y) s

def EqLocal (e : Nat → Branch) (s : Node) (X Y : Points) : Prop :=
  LaverSmall e (SymDiff X Y) s

theorem leLocal_refl (e : Nat → Branch) (s : Node) (X : Points) :
    LeLocal e s X X :=
  small_mono (empty_small e s) (fun _ h => h.2 h.1)

theorem leLocal_trans {e : Nat → Branch} {s : Node} {X Y Z : Points}
    (hxy : LeLocal e s X Y) (hyz : LeLocal e s Y Z) : LeLocal e s X Z := by
  classical
  apply small_mono (small_union hxy hyz)
  intro i h
  by_cases hy : Y i
  · exact Or.inr ⟨hy,h.2⟩
  · exact Or.inl ⟨h.1,hy⟩

theorem eqLocal_iff_le {e : Nat → Branch} {s : Node} {X Y : Points} :
    EqLocal e s X Y ↔ LeLocal e s X Y ∧ LeLocal e s Y X :=
  ⟨fun h => ⟨small_mono h (fun _ h => Or.inl h),small_mono h (fun _ h => Or.inr h)⟩,
    fun h => small_union h.1 h.2⟩

def localSetoid (e : Nat → Branch) (s : Node) : Setoid Points where
  r := EqLocal e s
  iseqv := by
    refine ⟨fun x => ?_,fun h => ?_,fun h1 h2 => ?_⟩
    · exact eqLocal_iff_le.mpr ⟨leLocal_refl e s x,leLocal_refl e s x⟩
    · exact eqLocal_iff_le.mpr ⟨(eqLocal_iff_le.mp h).2,(eqLocal_iff_le.mp h).1⟩
    · exact eqLocal_iff_le.mpr ⟨leLocal_trans (eqLocal_iff_le.mp h1).1 (eqLocal_iff_le.mp h2).1,
        leLocal_trans (eqLocal_iff_le.mp h2).2 (eqLocal_iff_le.mp h1).2⟩

def LocalQuot (e : Nat → Branch) (s : Node) := Quotient (localSetoid e s)

def localClass (e : Nat → Branch) (s : Node) (X : Points) : LocalQuot e s :=
  Quotient.mk _ X

def localLe (e : Nat → Branch) (s : Node) : LocalQuot e s → LocalQuot e s → Prop :=
  Quotient.lift₂ (LeLocal e s) (by
    intro x y x' y' hx hy
    have h1 := eqLocal_iff_le.mp hx
    have h2 := eqLocal_iff_le.mp hy
    exact propext ⟨fun h => leLocal_trans h1.2 (leLocal_trans h h2.1),
      fun h => leLocal_trans h1.1 (leLocal_trans h h2.2)⟩)

theorem local_small_eventual {e : Nat → Branch} {X : Points} {s : Node} :
    LaverSmall e X s ↔ Eventually (fun n => LaverSmall e X (s ++ [n])) := by
  constructor
  · intro h
    exact Chromatic.not_unbounded_bound (fun h' => h (local_equation.mpr h'))
  · rintro ⟨N,hN⟩ h
    obtain ⟨i,hi,hp⟩ := local_equation.mp h N
    exact hN i hi hp

def DepProduct (e : Nat → Branch) (s : Node) := (n : Nat) → LocalQuot e (s ++ [n])
def productEq {e : Nat → Branch} {s : Node} (x y : DepProduct e s) : Prop :=
  Eventually (fun n => x n = y n)
def productLe {e : Nat → Branch} {s : Node} (x y : DepProduct e s) : Prop :=
  Eventually (fun n => localLe e (s ++ [n]) (x n) (y n))

def prodSetoid (e : Nat → Branch) (s : Node) : Setoid (DepProduct e s) where
  r := productEq
  iseqv := ⟨fun _ => ⟨0,fun _ _ => rfl⟩,
    fun h => eventually_mono h (fun _ h => h.symm),
    fun h h' => eventually_mono (eventually_inter h h') (fun _ h => h.1.trans h.2)⟩

def ReducedProduct (e : Nat → Branch) (s : Node) := Quotient (prodSetoid e s)

def productClass (e : Nat → Branch) (s : Node) (x : DepProduct e s) : ReducedProduct e s :=
  Quotient.mk _ x

def reducedLe (e : Nat → Branch) (s : Node) :
    ReducedProduct e s → ReducedProduct e s → Prop :=
  Quotient.lift₂ (productLe (e := e) (s := s)) (by
    intro x y x' y' hx hy
    apply propext
    constructor
    · intro h
      exact eventually_mono (eventually_inter (eventually_inter hx hy) h) (fun n hn => by
        change localLe e (s ++ [n]) (x' n) (y' n)
        rw [← hn.1.1,← hn.1.2]; exact hn.2)
    · intro h
      exact eventually_mono (eventually_inter (eventually_inter hx hy) h) (fun n hn => by
        change localLe e (s ++ [n]) (x n) (y n)
        rw [hn.1.1,hn.1.2]; exact hn.2))

def sectionMap (e : Nat → Branch) (s : Node) (X : Points) : DepProduct e s :=
  fun n => localClass e (s ++ [n]) X

theorem sectionMap_eq {e : Nat → Branch} {s : Node} {X Y : Points} :
    EqLocal e s X Y ↔ productEq (sectionMap e s X) (sectionMap e s Y) := by
  rw [EqLocal,local_small_eventual]
  exact ⟨fun h => eventually_mono h (fun _ h => Quotient.sound h),
    fun h => eventually_mono h (fun _ h => Quotient.exact h)⟩

theorem sectionMap_le {e : Nat → Branch} {s : Node} {X Y : Points} :
    LeLocal e s X Y ↔ productLe (sectionMap e s X) (sectionMap e s Y) :=
  local_small_eventual

def decomposition (e : Nat → Branch) (s : Node) :
    LocalQuot e s → ReducedProduct e s :=
  Quotient.lift (fun X => productClass e s (sectionMap e s X))
    (fun _ _ h => Quotient.sound (sectionMap_eq.mp h))

theorem decomposition_inj (e : Nat → Branch) (s : Node) :
    ∀ {x y : LocalQuot e s}, decomposition e s x = decomposition e s y → x = y := by
  intro x y h
  obtain ⟨X,rfl⟩ := Quotient.exists_rep x
  obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound (sectionMap_eq.mpr (Quotient.exact h))

theorem cylinder_disjoint {b : Branch} {s : Node} {m n : Nat}
    (hm : Extends b (s ++ [m])) (hn : Extends b (s ++ [n])) : m = n := by
  induction s generalizing b with
  | nil => exact hm.1.symm.trans hn.1
  | cons a s ih => exact ih hm.2 hn.2

theorem eq_on_cylinder {e : Nat → Branch} {s : Node} {X Y : Points}
    (h : ∀ i, Extends (e i) s → (X i ↔ Y i)) : EqLocal e s X Y := by
  rintro ⟨f,hf,ht⟩
  obtain ⟨i,_,hx,he⟩ := ht [] 0
  have hi := h i he
  rcases hx with hx | hx
  · exact hx.2 (hi.mp hx.1)
  · exact hx.2 (hi.mpr hx.1)

theorem decomposition_surj (e : Nat → Branch) (s : Node) (q : ReducedProduct e s) :
    ∃ x : LocalQuot e s, decomposition e s x = q := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep q
  let X := fun n => Classical.choose (Quotient.exists_rep (z n))
  have hX := fun n => Classical.choose_spec (Quotient.exists_rep (z n))
  let Y : Points := fun i => ∃ n, Extends (e i) (s ++ [n]) ∧ X n i
  refine ⟨localClass e s Y,Quotient.sound ⟨0,fun n _ => ?_⟩⟩
  change localClass e (s ++ [n]) Y = z n
  rw [← hX n]
  apply Quotient.sound
  apply eq_on_cylinder
  intro i hi
  exact ⟨fun h => by obtain ⟨m,hm,hx⟩ := h; have := cylinder_disjoint hm hi; subst m; exact hx,
    fun h => ⟨n,hi,h⟩⟩

theorem decomposition_order (e : Nat → Branch) (s : Node) (x y : LocalQuot e s) :
    localLe e s x y ↔ reducedLe e s (decomposition e s x) (decomposition e s y) := by
  obtain ⟨X,rfl⟩ := Quotient.exists_rep x
  obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
  exact sectionMap_le

noncomputable def local_reduced_product_iso (e : Nat → Branch) (s : Node) :
    PosetIso (LocalQuot e s) (ReducedProduct e s) (localLe e s) (reducedLe e s) where
  toFun := decomposition e s
  invFun := fun q => Classical.choose (decomposition_surj e s q)
  left_inv := fun _ => decomposition_inj e s (Classical.choose_spec (decomposition_surj e s _))
  right_inv := fun q => Classical.choose_spec (decomposition_surj e s q)
  order_iff := decomposition_order e s


theorem localLe_refl (e : Nat → Branch) (s : Node) (x : LocalQuot e s) :
    localLe e s x x := by
  obtain ⟨X,rfl⟩ := Quotient.exists_rep x
  exact leLocal_refl e s X

theorem localLe_trans {e : Nat → Branch} {s : Node} {x y z : LocalQuot e s}
    (hxy : localLe e s x y) (hyz : localLe e s y z) : localLe e s x z := by
  obtain ⟨X,rfl⟩ := Quotient.exists_rep x
  obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
  obtain ⟨Z,rfl⟩ := Quotient.exists_rep z
  exact leLocal_trans hxy hyz

theorem localLe_antisymm {e : Nat → Branch} {s : Node} {x y : LocalQuot e s}
    (hxy : localLe e s x y) (hyx : localLe e s y x) : x = y := by
  obtain ⟨X,rfl⟩ := Quotient.exists_rep x
  obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound (eqLocal_iff_le.mpr ⟨hxy,hyx⟩)

def localMeet (e : Nat → Branch) (s : Node) :
    LocalQuot e s → LocalQuot e s → LocalQuot e s :=
  Quotient.lift₂ (fun X Y => localClass e s (fun i => X i ∧ Y i)) (by
    intro X Y X' Y' hx hy
    apply Quotient.sound
    apply small_mono (small_union hx hy)
    intro i hi
    classical
    change Diff (fun i => X i ∧ Y i) (fun i => X' i ∧ Y' i) i ∨
      Diff (fun i => X' i ∧ Y' i) (fun i => X i ∧ Y i) i at hi
    by_cases hX : X i <;> by_cases hX' : X' i <;> by_cases hY : Y i <;>
      by_cases hY' : Y' i <;> simp [Diff,SymDiff,hX,hX',hY,hY'] at hi ⊢)

def localNeg (e : Nat → Branch) (s : Node) : LocalQuot e s → LocalQuot e s :=
  Quotient.lift (fun X => localClass e s (fun i => ¬X i)) (by
    intro X Y h
    apply Quotient.sound
    apply small_mono h
    intro i hi
    classical
    by_cases hX : X i <;> by_cases hY : Y i <;> simp [SymDiff,Diff,hX,hY] at hi ⊢)

def localZero (e : Nat → Branch) (s : Node) : LocalQuot e s := localClass e s (fun _ => False)
def localOne (e : Nat → Branch) (s : Node) : LocalQuot e s := localClass e s (fun _ => True)

theorem local_nonzero_iff {e : Nat → Branch} {s : Node} {X : Points} :
    localClass e s X ≠ localZero e s ↔ LaverPositive e X s := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    apply Quotient.sound
    exact small_mono hn (fun i hi => by simpa [SymDiff,Diff] using hi)
  · intro h he
    have hh : EqLocal e s X (fun _ => False) := Quotient.exact he
    exact (small_mono hh (fun i hi => by simp [SymDiff,Diff,hi])) h

def localBoolAlgebra (e : Nat → Branch) (s : Node)
    (hd : ∀ t, Chromatic.Unbounded (fun i => Extends (e i) t)) :
    BoolAlgebra (LocalQuot e s) where
  le := localLe e s
  zero := localZero e s
  one := localOne e s
  meet := localMeet e s
  neg := localNeg e s
  refl := localLe_refl e s
  trans := localLe_trans
  antisymm := localLe_antisymm
  zero_le := fun x => by
    obtain ⟨X,rfl⟩ := Quotient.exists_rep x
    exact small_mono (empty_small e s) (fun _ h => h.1)
  le_one := fun x => by
    obtain ⟨X,rfl⟩ := Quotient.exists_rep x
    exact small_mono (empty_small e s) (fun _ h => h.2 trivial)
  nontriv := local_nonzero_iff.mpr (full_positive e s hd)
  meet_left := fun x y => by
    obtain ⟨X,rfl⟩ := Quotient.exists_rep x
    obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
    exact small_mono (empty_small e s) (fun _ h => h.2 h.1.1)
  meet_right := fun x y => by
    obtain ⟨X,rfl⟩ := Quotient.exists_rep x
    obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
    exact small_mono (empty_small e s) (fun _ h => h.2 h.1.2)
  le_meet := by
    intro x y z hx hy
    obtain ⟨X,rfl⟩ := Quotient.exists_rep x
    obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
    obtain ⟨Z,rfl⟩ := Quotient.exists_rep z
    classical
    apply small_mono (small_union hx hy)
    intro i h
    by_cases hX : X i
    · exact Or.inr ⟨h.1,fun hy => h.2 ⟨hX,hy⟩⟩
    · exact Or.inl ⟨h.1,hX⟩
  le_iff := fun x y => by
    obtain ⟨X,rfl⟩ := Quotient.exists_rep x
    obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
    constructor
    · intro h
      apply Quotient.sound
      exact small_mono h (fun i hi => by simpa [SymDiff,Diff] using hi)
    · intro h
      have hh : EqLocal e s (Diff X Y) (fun _ => False) := Quotient.exact h
      exact small_mono hh (fun i hi => by simp [SymDiff,Diff,hi.1,hi.2])

-- This instantiates the generic quotient calculation in the concrete
-- localized Laver-trace algebra after the source's local identification.
noncomputable def local_ultra_quotient (e : Nat → Branch) (s : Node)
    (hd : ∀ t, Chromatic.Unbounded (fun i => Extends (e i) t))
    (U : FreeUltrafilter) :=
  quotient_forcing_iso (localBoolAlgebra e s hd) U


theorem local_atomless (e : Nat → Branch) (s : Node)
    (hd : ∀ t, Chromatic.Unbounded (fun i => Extends (e i) t)) :
    Atomless (localBoolAlgebra e s hd) := by
  intro q hq
  obtain ⟨X,rfl⟩ := Quotient.exists_rep q
  have hX : LaverPositive e X s := local_nonzero_iff.mp hq
  obtain ⟨a,ha,hm⟩ := Chromatic.unbounded_enumeration (local_equation.mp hX)
  let Y : Points := fun i => X i ∧ ∃ n, Extends (e i) (s ++ [a (2*n)])
  let Z : Points := fun i => X i ∧ ∃ n, Extends (e i) (s ++ [a (2*n+1)])
  have hY : LaverPositive e Y s := by
    apply local_equation.mpr
    intro n
    have hge := Chromatic.increasing_ge ha (2*n)
    refine ⟨a (2*n),by omega,?_⟩
    apply positive_mono (section_positive_iff.mpr (hm (2*n)))
    intro i hi
    exact ⟨hi.1,n,hi.2⟩
  have hZ : LaverPositive e Z s := by
    apply local_equation.mpr
    intro n
    have hge := Chromatic.increasing_ge ha (2*n+1)
    refine ⟨a (2*n+1),by omega,?_⟩
    apply positive_mono (section_positive_iff.mpr (hm (2*n+1)))
    intro i hi
    exact ⟨hi.1,n,hi.2⟩
  have hdisj : ∀ i, Z i → ¬Y i := by
    intro i hz hy
    obtain ⟨n,hn⟩ := hz.2
    obtain ⟨m,hm⟩ := hy.2
    have h := cylinder_disjoint hn hm
    rcases Nat.lt_trichotomy (2*n+1) (2*m) with hh | hh | hh
    · have := ha _ _ hh; omega
    · omega
    · have := ha _ _ hh; omega
  refine ⟨localClass e s Y,local_nonzero_iff.mpr hY,?_,?_⟩
  · exact small_mono (empty_small e s) (fun i h => h.2 h.1.1)
  · intro he
    have hh : EqLocal e s Y X := Quotient.exact he
    have hs : LaverSmall e Z s := small_mono hh
      (fun i hi => Or.inr ⟨hi.1,hdisj i hi⟩)
    exact hs hZ

theorem local_ultra_properties (e : Nat → Branch) (s : Node)
    (hd : ∀ t, Chromatic.Unbounded (fun i => Extends (e i) t))
    (U : FreeUltrafilter) :
    (∀ a : Nat → PositiveUltraProduct (localBoolAlgebra e s hd) U,
      (∀ j, ultraLe (localBoolAlgebra e s hd) U (a (j+1)).val (a j).val) →
      ∃ b : PositiveUltraProduct (localBoolAlgebra e s hd) U, ∀ j, ultraLe (localBoolAlgebra e s hd) U b.val (a j).val) ∧
    (∀ x : PositiveUltraProduct (localBoolAlgebra e s hd) U,
      continuumAntichain (localBoolAlgebra e s hd) U x) :=
  ⟨fun a h => ultra_countably_closed (localBoolAlgebra e s hd) U a h,
    fun x => ultra_continuum_antichain (localBoolAlgebra e s hd) U (local_atomless e s hd) x⟩

#print axioms local_reduced_product_iso
#print axioms localBoolAlgebra
#print axioms local_ultra_quotient
#print axioms local_atomless
#print axioms local_ultra_properties
end TraceIdeal
