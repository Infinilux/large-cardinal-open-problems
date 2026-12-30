import ForcedFirst

namespace Granular


def Unary (w : Nat) (b : Bool) : Prop := bitNat b≤w ∧ w≤bitNat b+1

def Binary (w : Nat) (a b : Bool) : Prop :=
  bitNat a+bitNat b≤w ∧ w≤bitNat a+bitNat b+1

theorem unary_zero (b : Bool) : Unary 0 b ↔ b=false := by cases b <;> simp [Unary,bitNat]
theorem unary_one (b : Bool) : Unary 1 b := by cases b <;> simp [Unary,bitNat]
theorem unary_two (b : Bool) : Unary 2 b ↔ b=true := by cases b <;> simp [Unary,bitNat]

theorem binary_zero (a b : Bool) : Binary 0 a b ↔ a=false ∧ b=false := by cases a <;> cases b <;> simp [Binary,bitNat]
theorem binary_one (a b : Bool) : Binary 1 a b ↔ ¬(a=true ∧ b=true) := by cases a <;> cases b <;> simp [Binary,bitNat]
theorem binary_two (a b : Bool) : Binary 2 a b ↔ ¬(a=false ∧ b=false) := by cases a <;> cases b <;> simp [Binary,bitNat]
theorem binary_three (a b : Bool) : Binary 3 a b ↔ a=true ∧ b=true := by cases a <;> cases b <;> simp [Binary,bitNat]

theorem binary_fix (w : Nat) (a b : Bool) (h : bitNat a≤w) :
    Binary w a b ↔ Unary (w-bitNat a) b := by
  unfold Binary Unary; omega

inductive TailRule : Nat → Type where
  | last (r : Nat) : TailRule 0
  | more {n : Nat} (w : Nat) (tail : TailRule n) : TailRule (n+1)

def firstOf {n : Nat} (s : Bits (n+1)) : Bool := s (zeroIndex n)

def secondOf {n : Nat} (s : Bits (n+2)) : Bool := firstOf (dropFirst s)

def tailOK : {n : Nat} → TailRule n → Bits (n+1) → Prop
  | _,.last r,s => Unary r (firstOf s)
  | _,.more w tail,s => Binary w (firstOf s) (secondOf s) ∧ tailOK tail (dropFirst s)

def WeightedPath {n : Nat} (l : Nat) (tail : TailRule n) (s : Bits (n+1)) : Prop :=
  Unary l (firstOf s) ∧ tailOK tail s

theorem path_cons_form {n : Nat} (l w : Nat) (t : TailRule n) (s : Bits (n+2)) :
    WeightedPath l (.more w t) s ↔ Unary l (firstOf s) ∧ Binary w (firstOf s) (secondOf s) ∧ tailOK t (dropFirst s) := Iff.rfl

def BitLE {n : Nat} (a b : Bits n) : Prop := ∀ i, bitNat (a i)≤bitNat (b i)

theorem tail_interval {n : Nat} (t : TailRule n) {a b c : Bits (n+1)}
    (hab : BitLE a b) (hbc : BitLE b c) (ha : tailOK t a) (hc : tailOK t c) : tailOK t b := by
  induction t with
  | last r =>
    have h1 := hab (zeroIndex 0)
    have h2 := hbc (zeroIndex 0)
    unfold tailOK Unary firstOf at *
    exact ⟨by omega,by omega⟩
  | @more n w t ih =>
    have h1 := hab (zeroIndex (n+1))
    have h2 := hbc (zeroIndex (n+1))
    have h3 := hab (Fin.succ (zeroIndex n))
    have h4 := hbc (Fin.succ (zeroIndex n))
    obtain ⟨ha1,ha2⟩ := ha
    obtain ⟨hc1,hc2⟩ := hc
    refine ⟨?_,ih (fun i => hab i.succ) (fun i => hbc i.succ) ha2 hc2⟩
    unfold Binary secondOf firstOf dropFirst at *
    exact ⟨by omega,by omega⟩

theorem path_interval {n : Nat} (l : Nat) (t : TailRule n) {a b c : Bits (n+1)}
    (hab : BitLE a b) (hbc : BitLE b c)
    (ha : WeightedPath l t a) (hc : WeightedPath l t c) : WeightedPath l t b := by
  have h1 := hab (zeroIndex n)
  have h2 := hbc (zeroIndex n)
  have ha1 := ha.1
  have hc1 := hc.1
  refine ⟨?_,tail_interval t hab hbc ha.2 hc.2⟩
  unfold Unary firstOf at *
  exact ⟨by omega,by omega⟩

theorem weighted_path_convex {n : Nat} (l : Nat) (t : TailRule n) :
    CubeConvex (WeightedPath l t) := by
  intro s i j hne hi hj hs hl
  have hl' : WeightedPath l t (clear (clear s j) i) := clear_swap s i j ▸ hl
  exact ⟨path_interval l t (fun k => clear_le _ _ k) (fun k => clear_le _ _ k) hl hs,
    path_interval l t (fun k => clear_le _ _ k) (fun k => clear_le _ _ k) hl' hs⟩

theorem path_forced_reduce {n : Nat} (l w : Nat) (t : TailRule n) (b : Bool)
    (hb : Unary l b) (hw : bitNat b≤w)
    (hf : ∀ s, WeightedPath l (.more w t) s → firstOf s=b) :
    WeightedPath l (.more w t)=FixedFirst b (WeightedPath (w-bitNat b) t) := by
  funext s; apply propext
  constructor
  · intro hs
    have he := hf s hs
    obtain ⟨hl,hbin,ht⟩ := (path_cons_form _ _ _ _).mp hs
    rw [he] at hbin
    exact ⟨he,(binary_fix w b (secondOf s) hw).mp hbin,ht⟩
  · intro hs
    change firstOf s=b ∧ WeightedPath (w-bitNat b) t (dropFirst s) at hs
    apply (path_cons_form _ _ _ _).mpr
    refine ⟨hs.1.symm ▸ hb,?_,hs.2.2⟩
    rw [hs.1]
    exact (binary_fix w b (secondOf s) hw).mpr hs.2.1

theorem path_forced_impossible {n : Nat} (l w : Nat) (t : TailRule n) (b : Bool)
    (hw : w<bitNat b) (hf : ∀ s, WeightedPath l (.more w t) s → firstOf s=b) :
    ∀ s, ¬WeightedPath l (.more w t) s := by
  intro s hs
  have he := hf s hs
  have hh := ((path_cons_form _ _ _ _).mp hs).2.1
  rw [he] at hh
  unfold Binary at hh
  omega

def secondFalse {n : Nat} (s : Bits (n+2)) : Prop := secondOf s=false
def secondTrue {n : Nat} (s : Bits (n+2)) : Prop := secondOf s=true

theorem drop_clear_first {n : Nat} (s : Bits (n+1)) :
    dropFirst (clear s (zeroIndex n))=dropFirst s := by
  funext i
  exact clear_other s (fun h => by have he := congrArg Fin.val h; change i.val+1=0 at he; omega)

theorem drop_set_first {n : Nat} (s : Bits (n+1)) (b : Bool) :
    dropFirst (setBit s (zeroIndex n) b)=dropFirst s := by
  funext i
  exact set_other s (fun h => by have he := congrArg Fin.val h; change i.val+1=0 at he; omega) b

theorem path_lower_pair {n : Nat} (t : TailRule n) :
    LowerPairData (n+1) (WeightedPath 1 (.more 1 t)) secondFalse where
  convex := weighted_path_convex _ _
  qDown := by
    intro s hs i; unfold secondFalse secondOf firstOf dropFirst at *
    by_cases h : (zeroIndex n).succ=i
    · rw [h,clear_same]
    · rwa [clear_other _ h]
  qRaise := by intro s h; unfold secondFalse secondOf; rwa [drop_set_first]
  pClear := by
    intro s hp hq
    apply (path_cons_form _ _ _ _).mpr
    refine ⟨unary_one _,?_,?_⟩
    · apply (binary_one _ _).mpr
      change ¬(clear s (zeroIndex (n+1)) (zeroIndex (n+1))=true ∧ _)
      rw [clear_same]; simp
    · rw [drop_clear_first]; exact ((path_cons_form _ _ _ _).mp hp).2.2
  pRaise := by
    intro s hp hq
    apply (path_cons_form _ _ _ _).mpr
    refine ⟨unary_one _,?_,?_⟩
    · apply (binary_one _ _).mpr
      unfold secondFalse secondOf at *
      rw [drop_set_first,hq]; simp
    · rw [drop_set_first]; exact ((path_cons_form _ _ _ _).mp hp).2.2

theorem path_upper_pair {n : Nat} (t : TailRule n) :
    UpperPairData (n+1) (WeightedPath 1 (.more 2 t)) secondTrue where
  convex := weighted_path_convex _ _
  qUp := by
    intro s i h
    unfold secondTrue secondOf firstOf dropFirst at *
    exact clear_true _ _ _ h
  qClear := by intro s h; unfold secondTrue secondOf; rwa [drop_clear_first]
  pClear := by
    intro s hp hq
    apply (path_cons_form _ _ _ _).mpr
    refine ⟨unary_one _,?_,?_⟩
    · apply (binary_two _ _).mpr
      unfold secondTrue secondOf at *
      rw [drop_clear_first,hq]; simp
    · rw [drop_clear_first]; exact ((path_cons_form _ _ _ _).mp hp).2.2
  pRaise := by
    intro s hp hq
    apply (path_cons_form _ _ _ _).mpr
    refine ⟨unary_one _,?_,?_⟩
    · apply (binary_two _ _).mpr
      change ¬(setBit s (zeroIndex (n+1)) true (zeroIndex (n+1))=false ∧ _)
      rw [set_same]; simp
    · rw [drop_set_first]; exact ((path_cons_form _ _ _ _).mp hp).2.2

theorem lower_outside_path {n : Nat} (t : TailRule n) :
    outside (WeightedPath 1 (.more 1 t)) secondFalse=FixedFirst false (WeightedPath 2 t) := by
  funext s; apply propext
  change ((Unary 1 (firstOf s) ∧ Binary 1 (firstOf s) (secondOf s) ∧ tailOK t (dropFirst s)) ∧ ¬(secondOf s=false)) ↔
    firstOf s=false ∧ (Unary 2 (secondOf s) ∧ tailOK t (dropFirst s))
  cases h1 : firstOf s <;> cases h2 : secondOf s <;> simp [Unary,Binary,bitNat]

theorem upper_outside_path {n : Nat} (t : TailRule n) :
    outside (WeightedPath 1 (.more 2 t)) secondTrue=FixedFirst true (WeightedPath 0 t) := by
  funext s; apply propext
  change ((Unary 1 (firstOf s) ∧ Binary 2 (firstOf s) (secondOf s) ∧ tailOK t (dropFirst s)) ∧ ¬(secondOf s=true)) ↔
    firstOf s=true ∧ (Unary 0 (secondOf s) ∧ tailOK t (dropFirst s))
  cases h1 : firstOf s <;> cases h2 : secondOf s <;> simp [Unary,Binary,bitNat]

theorem zero_cube_concentrated {K : Type} [Coeff K] (P : Bits 0→Prop) : Concentrated K P := by
  refine ⟨0,fun d hd x hx hg hc => ?_⟩
  have he : x=vzero := by funext s; exact hg s (by have := edgeDegree_le s; omega)
  exact ⟨vzero,by intro s hs; rfl,by rw [he]; exact (cubeLinear P).mapZero⟩

theorem one_weight_path {K : Type} [Coeff K] (l r : Nat) :
    Concentrated K (WeightedPath l (.last r)) := by
  classical
  let P := WeightedPath l (.last r)
  change Concentrated K P
  let p0 := Unary l false ∧ Unary r false
  let p1 := Unary l true ∧ Unary r true
  have ht : ∀ s : Bits 1, P s ↔ Unary l (firstOf s) ∧ Unary r (firstOf s) := fun _ => Iff.rfl
  by_cases h0 : p0
  · by_cases h1 : p1
    · have he : P=@PathValid 1 := by
        funext s; apply propext
        constructor
        · intro h i j hij; have hi := i.isLt; have hj := j.isLt; omega
        · intro h
          rw [ht]
          cases he : firstOf s
          · exact h0
          · exact h1
      rw [he]; exact ⟨0,fun d hd => path_one_base d⟩
    · have he : P=FixedFirst false (fun _ : Bits 0 => True) := by
        funext s; apply propext
        change P s ↔ firstOf s=false ∧ True
        rw [ht]
        cases h : firstOf s <;> simp_all [p0,p1]
      rw [he]; exact fixed_first_concentration _ _ (zero_cube_concentrated _)
  · by_cases h1 : p1
    · have he : P=FixedFirst true (fun _ : Bits 0 => True) := by
        funext s; apply propext
        change P s ↔ firstOf s=true ∧ True
        rw [ht]
        cases h : firstOf s <;> simp_all [p0,p1]
      rw [he]; exact fixed_first_concentration _ _ (zero_cube_concentrated _)
    · exact empty_pred_concentrated (fun s hs => by
        change P s at hs
        rw [ht] at hs
        cases h : firstOf s
        · rw [h] at hs; exact h0 hs
        · rw [h] at hs; exact h1 hs)

theorem weighted_path_concentration {K : Type} [Coeff K] {n : Nat}
    (t : TailRule n) (l : Nat) : Concentrated K (WeightedPath l t) := by
  classical
  induction t generalizing l with
  | last r => exact one_weight_path l r
  | @more n w t ih =>
    have force : ∀ b, Unary l b → (∀ s, WeightedPath l (.more w t) s → firstOf s=b) →
        Concentrated K (WeightedPath l (.more w t)) := by
      intro b hb hf
      by_cases hw : bitNat b≤w
      · rw [path_forced_reduce l w t b hb hw hf]
        exact fixed_first_concentration _ _ (ih _)
      · exact empty_pred_concentrated (path_forced_impossible l w t b (by omega) hf)
    by_cases h0 : l=0
    · subst l; exact force false ((unary_zero _).mpr rfl) (fun s hs => (unary_zero _).mp hs.1)
    by_cases h2 : l=2
    · subst l; exact force true ((unary_two _).mpr rfl) (fun s hs => (unary_two _).mp hs.1)
    by_cases h1 : l=1
    · subst l
      by_cases hw0 : w=0
      · subst w
        exact force false (unary_one _) (fun s hs => ((binary_zero _ _).mp hs.2.1).1)
      by_cases hw3 : w=3
      · subst w
        exact force true (unary_one _) (fun s hs => ((binary_three _ _).mp hs.2.1).1)
      by_cases hw1 : w=1
      · subst w
        have h := fixed_first_concentration (K := K) false (WeightedPath 2 t) (ih 2)
        rw [←lower_outside_path t] at h
        obtain ⟨j,hj⟩ := h
        exact ⟨j,fun d hd => lower_pair_vanish_from_outside (path_lower_pair t) (hj d hd)⟩
      by_cases hw2 : w=2
      · subst w
        have h := fixed_first_concentration (K := K) true (WeightedPath 0 t) (ih 0)
        rw [←upper_outside_path t] at h
        obtain ⟨j,hj⟩ := h
        exact ⟨j,fun d hd => (upper_pair_vanishing (path_upper_pair t)).mpr (hj d hd)⟩
      exact empty_pred_concentrated (fun s hs => by
        have hh := hs.2.1
        have ha := bitNat_le_one (firstOf s)
        have hb := bitNat_le_one (secondOf s)
        unfold Binary at hh; omega)
    exact empty_pred_concentrated (fun s hs => by
      have hh := hs.1
      have ha := bitNat_le_one (firstOf s)
      unfold Unary at hh; omega)

#print axioms weighted_path_concentration
end Granular
