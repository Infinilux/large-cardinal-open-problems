import BinaryMortality

namespace ClockMortality

variable (X : Params)

def stateCount : Nat := M X + X.periods.sum

private theorem nodup_map {f : α → β} {l : List α} (hf : Function.Injective f)
    (hl : l.Nodup) : (l.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp hl).imp (fun hn he => hn (hf he))

def cycleEnum (i : I X) : List (State X) := (List.finRange (p X i)).map (State.clk i)
def reservoirEnum : List (State X) := (List.finRange (X.r+1)).map State.res
def stateEnum : List (State X) :=
  reservoirEnum X ++ (List.finRange X.periods.length).flatMap (cycleEnum X)

private theorem cycle_nodup (i : I X) : (cycleEnum X i).Nodup := by
  unfold cycleEnum
  apply nodup_map _ (List.nodup_finRange _)
  intro a b h
  cases h
  rfl

private theorem cycle_mem {i : I X} {q : State X} (h : q ∈ cycleEnum X i) :
    ∃ j, q = .clk i j := by
  obtain ⟨j,_,hj⟩ := List.mem_map.mp h
  exact ⟨j,hj.symm⟩

private theorem cycle_block_nodup {l : List (I X)} (h : l.Nodup) :
    (l.flatMap (cycleEnum X)).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hN⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨cycle_nodup X i,ih hN,?_⟩
    intro a ha b hb he
    obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨u,hu⟩ := cycle_mem X ha
    obtain ⟨v,hv⟩ := cycle_mem X hb
    rw [hu,hv] at he
    have e : i = j := by cases he; rfl
    exact hi (e ▸ hj)

theorem state_enum_nodup : (stateEnum X).Nodup := by
  unfold stateEnum
  apply List.nodup_append.mpr
  refine ⟨nodup_map (fun _ _ h => State.res.inj h) (List.nodup_finRange _),
    cycle_block_nodup X (List.nodup_finRange _),?_⟩
  intro a ha b hb he
  obtain ⟨j,_,hja⟩ := List.mem_map.mp ha
  obtain ⟨i,_,hbi⟩ := List.mem_flatMap.mp hb
  obtain ⟨k,hbk⟩ := cycle_mem X hbi
  rw [← hja,hbk] at he
  cases he

theorem state_enum_mem (q : State X) : q ∈ stateEnum X := by
  unfold stateEnum
  apply List.mem_append.mpr
  cases q with
  | res j => exact Or.inl (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
  | clk i j => exact Or.inr (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
      List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩)

private theorem map_periods : (List.finRange X.periods.length).map (p X) = X.periods := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [p,List.get_eq_getElem]

theorem state_enum_length : (stateEnum X).length = stateCount X := by
  unfold stateEnum stateCount reservoirEnum
  rw [List.length_append,List.length_map,List.length_finRange,List.length_flatMap]
  have h : (List.finRange X.periods.length).map (fun i => (cycleEnum X i).length) =
      (List.finRange X.periods.length).map (p X) := by
    apply List.map_congr_left
    intro i _
    simp [cycleEnum]
  rw [h,map_periods]
  rfl

def binaryStateEnum : List (BinState X) :=
  (stateEnum X).map BinState.old ++
    (stateEnum X).map (BinState.half false) ++
    (stateEnum X).map (BinState.half true)

theorem binary_state_enum_length : (binaryStateEnum X).length = 3*stateCount X := by
  simp only [binaryStateEnum,List.length_append,List.length_map,state_enum_length]
  omega

theorem binary_state_enum_mem (q : BinState X) : q ∈ binaryStateEnum X := by
  have hold (q : State X) : BinState.old q ∈ (stateEnum X).map BinState.old :=
    List.mem_map.mpr ⟨q,state_enum_mem X q,rfl⟩
  have hhalf (a : Bool) (q : State X) : BinState.half a q ∈
      (stateEnum X).map (BinState.half a) := List.mem_map.mpr ⟨q,state_enum_mem X q,rfl⟩
  cases q with
  | old q => simp [binaryStateEnum,hold]
  | half a q => cases a <;> simp [binaryStateEnum,hhalf]

theorem binary_state_enum_nodup : (binaryStateEnum X).Nodup := by
  unfold binaryStateEnum
  have h0 : ((stateEnum X).map BinState.old).Nodup :=
    nodup_map (fun _ _ h => BinState.old.inj h) (state_enum_nodup X)
  have h1 (b : Bool) : ((stateEnum X).map (BinState.half b)).Nodup :=
    nodup_map (fun _ _ h => (BinState.half.inj h).2) (state_enum_nodup X)
  apply List.nodup_append.mpr
  refine ⟨?_,h1 true,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨h0,h1 false,?_⟩
    intro a ha b hb he
    obtain ⟨u,_,hu⟩ := List.mem_map.mp ha
    obtain ⟨v,_,hv⟩ := List.mem_map.mp hb
    rw [← hu,← hv] at he
    cases he
  · intro a ha b hb he
    obtain ⟨v,_,hv⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨u,_,hu⟩ := List.mem_map.mp ha
      rw [← hu,← hv] at he
      cases he
    · obtain ⟨u,_,hu⟩ := List.mem_map.mp ha
      rw [← hu,← hv] at he
      cases he

def fac : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fac k

theorem fac_positive (k : Nat) : 0 < fac k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (by omega) ih

theorem dvd_fac {i k : Nat} (hi : 0 < i) (hik : i ≤ k) : i ∣ fac k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : i = k+1
    · rw [he]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

def periodFamily (k t i : Nat) : Nat := fac k * (t+i) + 1

theorem family_coprime {i j k t : Nat} (hij : i < j) (hjk : j < k) :
    Nat.Coprime (periodFamily k t i) (periodFamily k t j) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  let f := periodFamily k t
  let d := Nat.gcd (f i) (f j)
  change d = 1
  have hi : d ∣ f i := Nat.gcd_dvd_left _ _
  have hj : d ∣ f j := Nat.gcd_dvd_right _ _
  have hd : d ∣ fac k * (j-i) := by
    have hh := Nat.dvd_sub hj hi
    change d ∣ fac k*(t+j)+1 - (fac k*(t+i)+1) at hh
    rwa [Nat.add_sub_add_right,← Nat.mul_sub, Nat.add_sub_add_left] at hh
  have Hcop : d.Coprime (fac k) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 := Nat.dvd_trans (Nat.gcd_dvd_left d (fac k)) hi
    have h2 := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right d (fac k)) (t+i)
    have hh := Nat.dvd_sub h1 h2
    change Nat.gcd d (fac k) ∣ fac k*(t+i)+1 - fac k*(t+i) at hh
    have he : fac k*(t+i)+1 - fac k*(t+i) = 1 := by omega
    rw [he] at hh
    exact Nat.eq_one_of_dvd_one hh
  have h₁ : d ∣ j-i := Hcop.dvd_of_dvd_mul_left hd
  have h₂ := Nat.dvd_trans h₁ (dvd_fac (by omega : 0 < j-i) (by omega : j-i ≤ k))
  have ht : d ∣ fac k*(t+i) := Nat.dvd_mul_right_of_dvd h₂ _
  have hh := Nat.dvd_sub hi ht
  change d ∣ fac k*(t+i)+1 - fac k*(t+i) at hh
  have he : fac k*(t+i)+1 - fac k*(t+i) = 1 := by omega
  rw [he] at hh
  exact Nat.eq_one_of_dvd_one hh

def family (k t : Nat) (hk : 0 < k) (ht : 0 < t) : Params where
  r := t-1
  periods := (List.range k).map (periodFamily k t)
  nonempty := by
    intro he
    have hl := congrArg List.length he
    simp at hl
    omega
  period_min := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    have hf := fac_positive k
    have hp : 0 < fac k*(t+i) := Nat.mul_pos hf (by omega)
    exact Nat.succ_le_succ hp
  coprime := by
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa only [List.getElem_range] using
      family_coprime (t := t) hij (show j < k by simpa using hj)

@[simp] theorem family_cycles {k t : Nat} (hk : 0 < k) (ht : 0 < t) :
    (family k t hk ht).periods.length = k := by simp [family]

def linearConstant (k : Nat) : Nat := 1 + k*(fac k*(k+1)+1)

private theorem family_period_lower {k t : Nat} (hk : 0 < k) (ht : 0 < t) :
    ∀ a ∈ (family k t hk ht).periods, t ≤ a := by
  intro a ha
  obtain ⟨i,_,h⟩ := List.mem_map.mp ha
  rw [← h]
  have hp : 1 ≤ fac k := fac_positive k
  have hh := Nat.mul_le_mul hp (show t ≤ t+i by omega)
  simp only [Nat.one_mul] at hh
  exact Nat.le_trans hh (by simp [periodFamily])

private theorem family_period_upper {k t : Nat} (hk : 0 < k) (ht : 0 < t) :
    ∀ a ∈ (family k t hk ht).periods, a ≤ (fac k*(k+1)+1)*t := by
  intro a ha
  obtain ⟨i,hi,h⟩ := List.mem_map.mp ha
  have hi' : i < k := List.mem_range.mp hi
  have hK : k ≤ k*t := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1 ≤ t by omega)
  have hL : t+i ≤ (k+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hM := Nat.mul_le_mul_left (fac k) hL
  rw [← Nat.mul_assoc] at hM
  rw [← h]
  unfold periodFamily
  rw [Nat.add_mul,Nat.one_mul]
  omega

private theorem prod_atleast {l : List Nat} {t : Nat} (h : ∀ a ∈ l, t ≤ a) :
    t^(l.length) ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a r ih =>
    rw [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun _ hx => h _ (by simp [hx])))

private theorem sum_atmost {l : List Nat} {c : Nat} (h : ∀ a ∈ l, a ≤ c) :
    l.sum ≤ l.length*c := by
  induction l with
  | nil => simp
  | cons a r ih =>
    have ha := h a (by simp)
    have hr := ih (fun _ hx => h _ (by simp [hx]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem family_M {k t : Nat} (hk : 0 < k) (ht : 0 < t) : M (family k t hk ht) = t := by
  change t-1+1 = t
  omega

theorem family_state_growth {k t : Nat} (hk : 0 < k) (ht : 0 < t) :
    t ≤ stateCount (family k t hk ht) ∧
      stateCount (family k t hk ht) ≤ linearConstant k*t := by
  have ho := sum_atmost (family_period_upper hk ht)
  rw [family_cycles] at ho
  rw [stateCount,family_M,linearConstant,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

theorem family_length_growth {k t : Nat} (hk : 0 < k) (ht : 0 < t)
    {w : List Letter} (hw : Mortal (family k t hk ht) w) : t^(k+1) ≤ w.length := by
  have hP := prod_atleast (family_period_lower hk ht)
  rw [family_cycles] at hP
  have he : t^k ≤ P (family k t hk ht)+1 :=
    Nat.le_trans (show t^k ≤ P (family k t hk ht) from hP) (by omega)
  have hm := mortality_lower _ hw
  rw [family_M] at hm
  rw [Nat.pow_succ,Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ he) hm

theorem binary_family_length_growth {k t : Nat} (hk : 0 < k) (ht : 0 < t)
    {w : List Bool} (hw : BinMortal (family k t hk ht) w) : 2*t^(k+1) ≤ w.length := by
  have hP := prod_atleast (family_period_lower hk ht)
  rw [family_cycles] at hP
  have he : t^k ≤ P (family k t hk ht)+1 :=
    Nat.le_trans (show t^k ≤ P (family k t hk ht) from hP) (by omega)
  have hm := bin_mortality_lower _ hw
  rw [family_M] at hm
  rw [Nat.pow_succ,Nat.mul_comm (t^k)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)) hm

/-- A precise fixed-k polynomial lower bound in the actual binary state count.
    The coefficient `(3*linearConstant k)^(k+1)` is independent of t. -/
theorem binary_family_state_lower {k t : Nat} (hk : 0 < k) (ht : 0 < t)
    {w : List Bool} (hw : BinMortal (family k t hk ht) w) :
    (binaryStateEnum (family k t hk ht)).length^(k+1) ≤
      (3*linearConstant k)^(k+1) * w.length := by
  have hN := (family_state_growth hk ht).2
  have hN' : (binaryStateEnum (family k t hk ht)).length ≤ (3*linearConstant k)*t := by
    rw [binary_state_enum_length,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hN
  have H := Nat.pow_le_pow_left hN' (k+1)
  rw [Nat.mul_pow] at H
  have hL := binary_family_length_growth hk ht hw
  exact Nat.le_trans H (Nat.mul_le_mul_left _ (by omega))

#print axioms state_enum_length
#print axioms state_enum_nodup
#print axioms binary_state_enum_length
#print axioms binary_family_length_growth
#print axioms binary_family_state_lower

end ClockMortality
