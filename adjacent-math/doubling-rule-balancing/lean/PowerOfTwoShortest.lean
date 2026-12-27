import NearUniformShortest

namespace DoublingRule

private theorem sum_perm'' {s t : List Nat} (h : s.Perm t) : s.sum = t.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap a b r => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def OddCount (s : List Nat) : Nat := s.countP fun x => decide (x%2 = 1)
def PrimitiveOdd (s : List Nat) : Prop :=
  ∀ d, d % 2 = 1 → (∀ x ∈ s, d ∣ x) → d = 1

private theorem oddsum (s : List Nat) : s.sum % 2 = OddCount s % 2 := by
  induction s with
  | nil => rfl
  | cons a r ih =>
    unfold OddCount at *
    simp only [List.sum_cons, List.countP_cons, decide_eq_true_eq]
    split <;> omega

private theorem odd_coprime_two {d : Nat} (ho : d % 2 = 1) : d.Coprime 2 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd := Nat.gcd_dvd_left d 2
  have ht := Nat.gcd_dvd_right d 2
  obtain ⟨q,hq⟩ := ht
  have hb : 0 < d.gcd 2 ∧ d.gcd 2 ≤ 2 := by
    constructor
    · by_cases hz : d.gcd 2 = 0
      · simp [hz] at hq
      · omega
    · exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right d 2)
  by_cases he : d.gcd 2 = 1
  · exact he
  · have he2 : d.gcd 2 = 2 := by omega
    rw [he2, Nat.dvd_iff_mod_eq_zero] at hd
    omega

theorem primitive_odd_move {s t : List Nat} (h : Move s t) :
    PrimitiveOdd s → PrimitiveOdd t := by
  obtain ⟨a,b,r,_,hab,hσ,hτ⟩ := h
  intro hs d hd hdiv
  apply hs d hd
  intro x hx
  have hda : d ∣ a :=
    (odd_coprime_two hd).dvd_of_dvd_mul_left (hdiv (2*a) (hτ.mem_iff.mpr (by simp)))
  have hdiff : d ∣ b-a := hdiv (b-a) (hτ.mem_iff.mpr (by simp))
  have hdb : d ∣ b := by
    have hh := Nat.dvd_add hdiff hda
    have he : b-a+a = b := by omega
    simpa only [he] using hh
  have h : x ∈ a :: b :: r := hσ.mem_iff.mp hx
  simp only [List.mem_cons] at h
  rcases h with rfl | rfl | hx
  · exact hda
  · exact hdb
  · exact hdiv x (hτ.mem_iff.mpr (by simp [hx]))

private theorem choose_two {s : List Nat} {a b : Nat} (ha : a ∈ s) (hb : b ∈ s)
    (hn : a ≠ b) : ∃ r, s.Perm (a :: b :: r) := by
  have hb' : b ∈ s.erase a := (List.mem_erase_of_ne (Ne.symm hn)).mpr hb
  exact ⟨_, (List.perm_cons_erase ha).trans (.cons _ (List.perm_cons_erase hb'))⟩

private theorem odd_pair {s : List Nat} {x y : Nat} (hs : Positive s)
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (hxo : x % 2 = 1) (hyo : y % 2 = 1) :
    ∃ t, Move s t ∧ OddCount s = OddCount t + 2 := by
  suffices ordered : ∀ a b : Nat, a ∈ s → b ∈ s → a < b → a%2 = 1 → b%2 = 1 →
      ∃ t, Move s t ∧ OddCount s = OddCount t + 2 by
    by_cases h : x < y
    · exact ordered x y hx hy h hxo hyo
    · exact ordered y x hy hx (by omega) hyo hxo
  intro a b ha hb hab hao hbo
  obtain ⟨r, hp⟩ := choose_two ha hb (by omega)
  refine ⟨2*a :: (b-a) :: r, ⟨a,b,r,hs a ha,hab,hp,.rfl⟩, ?_⟩
  unfold OddCount
  rw [hp.countP_eq]
  simp [hao,hbo,show (b-a)%2 ≠ 1 by omega]

private theorem all_equal {s : List Nat} {w : Nat} (h : ∀ x ∈ s, x = w) :
    s.sum = s.length*w := by
  induction s with
  | nil => simp
  | cons a r ih =>
    have ha := h a (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons,List.length_cons,hr,ha,Nat.add_mul,Nat.one_mul]
    omega

private theorem odd_break {k n : Nat} {s : List Nat} (hv : Valid k n s)
    (hp : PrimitiveOdd s) (hn : 2 ≤ n) (hnEven : n%2 = 0) (hs : OddCount s ≠ 0) :
    ∃ t m, ReachIn m s t ∧ m ≤ 2 ∧ OddCount s = OddCount t + 2 := by
  classical
  by_cases hd : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x%2 = 1 ∧ y%2 = 1
  · obtain ⟨x,hx,y,hy,hxy,hxo,hyo⟩ := hd
    obtain ⟨t,hm,ho⟩ := odd_pair hv.2.2 hx hy hxy hxo hyo
    exact ⟨t,1,.step hm (.refl t),by decide,ho⟩
  · obtain ⟨u,hu,huo⟩ : ∃ u ∈ s, u%2 = 1 := by
      have hx : 0 < OddCount s := by omega
      simpa only [OddCount, List.countP_pos_iff, decide_eq_true_eq] using hx
    have honly : ∀ x ∈ s, x%2 = 1 → x = u := by
      intro x hx hxo
      by_cases hxu : x = u
      · exact hxu
      · exact False.elim (hd ⟨x,hx,u,hu,hxu,hxo,huo⟩)
    have henough : ∃ y ∈ s, y%2 = 0 ∧ y ≠ 2*u := by
      apply Classical.byContradiction
      intro h
      have hall (x) (hx : x ∈ s) : x = u ∨ x = 2*u := by
        by_cases hh : x%2 = 1
        · exact Or.inl (honly x hx hh)
        · apply Or.inr
          apply Classical.byContradiction
          intro hne
          exact h ⟨x,hx,by omega,hne⟩
      have he : u = 1 := hp u huo (fun x hx => by
        rcases hall x hx with hh | hh
        · rw [hh]; exact Nat.dvd_refl _
        · rw [hh]; exact Nat.dvd_mul_left ..)
      have hbound : ∀ x ∈ s, x ≤ 2 := fun x hx => by
        have hh := hall x hx
        omega
      have hper := List.perm_cons_erase hu
      have hlen := hper.length_eq
      have hsum := sum_perm'' hper
      have bound (l : List Nat) (h : ∀ x ∈ l, x ≤ 2) : l.sum ≤ 2*l.length := by
        induction l with
        | nil => simp
        | cons a r ih =>
          have ha := h a (by simp)
          have hh := ih (fun x hx => h x (by simp [hx]))
          simp only [List.sum_cons,List.length_cons]
          omega
      have hr := bound (s.erase u) (fun x hx => hbound x (List.mem_of_mem_erase hx))
      have htot : 2*k ≤ k*n := by
        rw [Nat.mul_comm 2 k]
        exact Nat.mul_le_mul_left k hn
      have hS := hv.2.1
      have hL := hv.1
      simp only [List.length_cons,List.sum_cons] at hlen hsum
      omega
    obtain ⟨y,hy,hye,hy2⟩ := henough
    have hune : u ≠ y := by omega
    let a := min u y
    let b := max u y
    have huys : Positive s := hv.2.2
    have hp₁ : a ∈ s ∧ b ∈ s ∧ 0 < a ∧ a < b ∧ (b-a)%2 = 1 ∧ b-a ≠ u := by
      by_cases hl : u ≤ y
      · simp only [a,b,Nat.min_eq_left hl,Nat.max_eq_right hl]
        exact ⟨hu,hy,huys u hu,by omega,by omega,by omega⟩
      · have hl' : y ≤ u := by omega
        simp only [a,b,Nat.min_eq_right hl',Nat.max_eq_left hl']
        have hp := huys y hy
        exact ⟨hy,hu,hp,by omega,by omega,by omega⟩
    obtain ⟨ha,hb,ha0,hab,hod,hne⟩ := hp₁
    obtain ⟨r,hh⟩ := choose_two ha hb (by omega)
    let t := 2*a :: (b-a) :: r
    have hm : Move s t := ⟨a,b,r,ha0,hab,hh,.rfl⟩
    have hct : OddCount t = OddCount r + 1 := by
      simp [t,OddCount,hod]
    have hcs : OddCount s = OddCount r + 1 := by
      unfold OddCount
      rw [hh.countP_eq]
      by_cases hc : u ≤ y
      · simp [a,b,Nat.min_eq_left hc,Nat.max_eq_right hc,huo,hye]
      · have hc' : y ≤ u := by omega
        simp [a,b,Nat.min_eq_right hc',Nat.max_eq_left hc',huo,hye]
    have hEvenCount : OddCount s % 2 = 0 := by
      rw [← oddsum, hv.2.1, Nat.mul_mod, hnEven]
      simp
    have hr : 0 < OddCount r := by omega
    obtain ⟨v,hv',hvo⟩ : ∃ v ∈ r, v%2 = 1 := by
      simpa only [OddCount,List.countP_pos_iff,decide_eq_true_eq] using hr
    have hvu := honly v (hh.mem_iff.mpr (by simp [hv'])) hvo
    subst v
    have ht := move_valid hv hm
    obtain ⟨z,hz,hzo⟩ := odd_pair ht.2.2 (s := t) (x := b-a) (y := u)
      (by simp [t]) (by simp [t,hv']) hne hod huo
    exact ⟨z,2,.step hm (.step hz (.refl z)),by decide,by omega⟩

theorem ReachIn.append {a b : Nat} {s t u : List Nat} :
    ReachIn a s t → ReachIn b t u → ReachIn (a+b) s u := by
  intro ha hb
  induction ha with
  | refl => simpa using hb
  | step hm _ ih =>
    have h := ReachIn.step hm (ih hb)
    simpa only [Nat.succ_add] using h

private theorem reach_valid {m k n : Nat} {s t : List Nat} (h : ReachIn m s t) :
    Valid k n s → Valid k n t := by
  intro hv
  induction h with
  | refl => exact hv
  | step hm _ ih => exact ih (move_valid hv hm)

private theorem reach_primitive {m : Nat} {s t : List Nat} (h : ReachIn m s t) :
    PrimitiveOdd s → PrimitiveOdd t := by
  intro hv
  induction h with
  | refl => exact hv
  | step hm _ ih => exact ih (primitive_odd_move hm hv)

private theorem clear_odd_aux {k n : Nat} {s : List Nat}
    (hn : 2 ≤ n) (hne : n%2 = 0) (hv : Valid k n s) (hp : PrimitiveOdd s) :
    ∃ t m, ReachIn m s t ∧ m ≤ OddCount s ∧ OddCount t = 0 := by
  generalize hm : OddCount s = p
  induction p using Nat.strongRecOn generalizing s with
  | ind p ih =>
    by_cases he : p = 0
    · exact ⟨s,0,.refl _, by omega,by omega⟩
    · obtain ⟨t,m,hst,hm₂,ht⟩ := odd_break hv hp hn hne (by omega)
      obtain ⟨u,l,htu,hl,hu⟩ := ih (OddCount t) (by omega)
        (reach_valid hst hv) (reach_primitive hst hp) rfl
      exact ⟨u,m+l,hst.append htu,by omega,hu⟩

theorem clear_odd_round {k n : Nat} {s : List Nat}
    (hn : 2 ≤ n) (hne : n%2 = 0) (hv : Valid k n s) (hp : PrimitiveOdd s) :
    ∃ t m, ReachIn m s t ∧ m ≤ k-1 ∧ OddCount t = 0 := by
  classical
  have hle : OddCount s ≤ k := by rw [← hv.1]; exact List.countP_le_length
  by_cases hAll : OddCount s = k
  · by_cases hzero : k = 0
    · exact ⟨s,0,.refl _,by omega,by omega⟩
    have hall : ∀ x ∈ s, x%2 = 1 := by
      have h := List.countP_eq_length.mp (hAll.trans hv.1.symm)
      simpa only [decide_eq_true_eq] using h
    have hneq : ∃ x ∈ s, ∃ y ∈ s, x ≠ y := by
      apply Classical.byContradiction
      intro hh
      cases hs : s with
      | nil => simp [hs,OddCount] at hAll; omega
      | cons a r =>
        have ha : a ∈ s := by simp [hs]
        have haodd := hall a ha
        have hall' : ∀ x ∈ s, x = a := by
          intro x hx
          apply Classical.byContradiction
          intro hne
          exact hh ⟨x,hx,a,ha,hne⟩
        have hsum := all_equal hall'
        rw [hv.1,hv.2.1] at hsum
        have he : n = a := Nat.eq_of_mul_eq_mul_left (by omega) hsum
        omega
    obtain ⟨a,ha,b,hb,hab⟩ := hneq
    obtain ⟨t,hst,ht⟩ := odd_pair hv.2.2 ha hb hab (hall a ha) (hall b hb)
    obtain ⟨u,m,htu,hm,hu⟩ := clear_odd_aux hn hne (move_valid hv hst)
      (primitive_odd_move hst hp)
    exact ⟨u,m+1,.step hst htu,by omega,hu⟩
  · obtain ⟨t,m,hm,hle',ht⟩ := clear_odd_aux hn hne hv hp
    exact ⟨t,m,hm,by omega,ht⟩

private theorem sum_double (s : List Nat) : (s.map (2*·)).sum = 2*s.sum := by
  induction s with
  | nil => simp
  | cons a r ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem Move.double {s t : List Nat} (h : Move s t) :
    Move (s.map (2*·)) (t.map (2*·)) := by
  obtain ⟨a,b,r,ha,hab,hp,hq⟩ := h
  refine ⟨2*a,2*b,r.map (2*·),by omega,by omega,hp.map (2*·),?_⟩
  have hm := hq.map (2*·)
  simpa only [List.map_cons,show 2*(b-a) = 2*b-2*a by omega] using hm

theorem ReachIn.double {m : Nat} {s t : List Nat} :
    ReachIn m s t → ReachIn m (s.map (2*·)) (t.map (2*·)) := by
  intro h
  induction h with
  | refl => exact .refl _
  | step hm _ ih => exact .step hm.double ih

private theorem divide_even {s : List Nat} (h : OddCount s = 0) :
    (s.map (·/2)).map (2*·) = s := by
  rw [List.map_map]
  have hh : ∀ x ∈ s, (fun x => 2*(x/2)) x = id x := by
    intro x hx
    have ht := List.countP_eq_zero.mp h x hx
    simp only [decide_eq_true_eq] at ht
    simp only [id_eq]
    omega
  have e := List.map_congr_left hh
  simpa only [Function.comp_def,List.map_id] using e

private theorem halve_valid {s : List Nat} {k n : Nat}
    (hv : Valid k (2*n) s) (he : OddCount s = 0) :
    Valid k n (s.map (·/2)) := by
  have eq := divide_even he
  refine ⟨by simpa using hv.1, ?_, ?_⟩
  · have hh := sum_double (s.map (·/2))
    rw [eq,hv.2.1,Nat.mul_left_comm] at hh
    omega
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    have hxpos := hv.2.2 x hx
    have hxEven := List.countP_eq_zero.mp he x hx
    simp only [decide_eq_true_eq] at hxEven
    omega

private theorem halve_primitive {s : List Nat}
    (hp : PrimitiveOdd s) (he : OddCount s = 0) : PrimitiveOdd (s.map (·/2)) := by
  intro d hd hl
  apply hp d hd
  intro x hx
  have hdiv := hl (x/2) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hxEven := List.countP_eq_zero.mp he x hx
  simp only [decide_eq_true_eq] at hxEven
  have heq : 2*(x/2) = x := by omega
  rw [← heq]
  exact Nat.dvd_mul_left_of_dvd hdiv 2

theorem power_two_upper {k : Nat} (e : Nat) {s : List Nat}
    (hv : Valid k (2^e) s) (hp : PrimitiveOdd s) :
    ∃ m, ReachIn m s (List.replicate k (2^e)) ∧ m ≤ (k-1)*e := by
  induction e generalizing s with
  | zero =>
    have allones : ∀ x ∈ s, x = 1 := by
      intro x hx
      have p := List.perm_cons_erase hx
      have hlen := p.length_eq
      have hsum := sum_perm'' p
      have hs : s.sum = k := by simpa using hv.2.1
      have hl := hv.1
      have hmin (l : List Nat) (h : Positive l) : l.length ≤ l.sum := by
        induction l with
        | nil => simp
        | cons a r ih =>
          have ha := h a (by simp)
          have hh := ih (fun y hy => h y (by simp [hy]))
          simp only [List.length_cons,List.sum_cons]
          omega
      have hr := hmin (s.erase x) (fun y hy => hv.2.2 y (List.mem_of_mem_erase hy))
      have hxp := hv.2.2 x hx
      simp only [List.length_cons,List.sum_cons] at hsum hlen
      omega
    have hrep : s = List.replicate k (2^0) :=
      List.eq_replicate_iff.mpr ⟨hv.1,allones⟩
    exact ⟨0,by rw [← hrep]; exact .refl _,by simp⟩
  | succ e ih =>
    have hpow : 2^(e+1) = 2*2^e := by rw [Nat.pow_succ, Nat.mul_comm]
    have hv' : Valid k (2*2^e) s := hpow ▸ hv
    have hp0 : 0 < 2^e := Nat.pow_pos (by decide)
    obtain ⟨t,m,hst,hm,ht⟩ := clear_odd_round (n := 2*2^e) (by omega) (by omega) hv' hp
    have htv := reach_valid hst hv'
    have htp := reach_primitive hst hp
    obtain ⟨l,hpath,hl⟩ := ih (halve_valid htv ht) (halve_primitive htp ht)
    have hlift := hpath.double
    rw [divide_even ht,List.map_replicate,← hpow] at hlift
    exact ⟨m+l,hst.append hlift,by rw [Nat.mul_succ]; omega⟩

def Deficit (e : Nat) (s : List Nat) : Nat :=
  (s.map fun x => e - x.log2).sum

private theorem log2_mono {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    a.log2 ≤ b.log2 :=
  (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) hab)

private theorem move_deficit {s t : List Nat} {e : Nat} (h : Move s t) :
    Deficit e s ≤ Deficit e t + 1 := by
  obtain ⟨a,b,r,ha,hab,hp,hq⟩ := h
  unfold Deficit
  rw [sum_perm'' (hp.map _), sum_perm'' (hq.map _)]
  simp only [List.map_cons,List.sum_cons]
  have hda := Nat.log2_two_mul (n := a) (by omega)
  have hdb := log2_mono (a := b-a) (b := b) (by omega) (by omega)
  omega

private theorem reach_deficit {e m : Nat} {s t : List Nat} (h : ReachIn m s t) :
    Deficit e s ≤ Deficit e t + m := by
  induction h with
  | refl => simp
  | step hm _ ih =>
    have h := move_deficit (e := e) hm
    omega

theorem power_two_sharp {k : Nat} (hk : 0 < k) (e : Nat) :
    ∃ s, Valid k (2^e) s ∧
      ∀ m, ReachIn m s (List.replicate k (2^e)) → (k-1)*e ≤ m := by
  let a := k*2^e - (k-1)
  let s := a :: List.replicate (k-1) 1
  have hkn : k ≤ k*2^e := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k Nat.one_le_two_pow
  have ha : 0 < a := by dsimp [a]; omega
  have hlen : s.length = k := by simp [s]; omega
  have hsum : s.sum = k*2^e := by simp [s,a,List.sum_replicate_nat]; omega
  have hpos : Positive s := by
    intro x hx
    simp only [s,List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · have he := (List.mem_replicate.mp hx).2; omega
  refine ⟨s,⟨hlen,hsum,hpos⟩,?_⟩
  intro m hm
  have hlo := reach_deficit (e := e) hm
  have he : Deficit e (List.replicate k (2^e)) = 0 := by
    simp [Deficit,List.sum_replicate_nat,Nat.log2_two_pow]
  have hs : (k-1)*e ≤ Deficit e s := by
    simp only [s,Deficit,List.map_cons,List.sum_cons,List.map_replicate,
      List.sum_replicate_nat,show Nat.log2 1 = 0 from rfl,Nat.sub_zero]
    omega
  omega

private theorem move_preserves_divisor {s t : List Nat} {d : Nat}
    (hm : Move s t) (h : ∀ x ∈ s, d ∣ x) : ∀ y ∈ t, d ∣ y := by
  obtain ⟨a,b,r,_,_,hp,hq⟩ := hm
  have ha := h a (hp.mem_iff.mpr (by simp))
  have hb := h b (hp.mem_iff.mpr (by simp))
  intro x hx
  have ht := hq.mem_iff.mp hx
  simp only [List.mem_cons] at ht
  rcases ht with rfl | rfl | hx
  · exact Nat.dvd_mul_left_of_dvd ha 2
  · exact Nat.dvd_sub hb ha
  · exact h x (hp.mem_iff.mpr (by simp [hx]))

private theorem reach_preserves_divisor {s t : List Nat} {m d : Nat}
    (hm : ReachIn m s t) (h : ∀ x ∈ s, d ∣ x) : ∀ y ∈ t, d ∣ y := by
  induction hm with
  | refl => exact h
  | step hm _ ih => exact ih (move_preserves_divisor hm h)

theorem fairable_primitive {k e : Nat} (hk : 0 < k) {s : List Nat}
    (h : ∃ m, ReachIn m s (List.replicate k (2^e))) : PrimitiveOdd s := by
  intro d hd hh
  obtain ⟨m,hm⟩ := h
  have hdvd := reach_preserves_divisor hm hh (2^e) (List.mem_replicate.mpr ⟨by omega,rfl⟩)
  have hc := (odd_coprime_two hd).pow_right e
  exact Nat.dvd_one.mp (hc.dvd_of_dvd_mul_right (m := 1) (by simpa using hdvd))

/-- Exact worst-case finite move count for the original paper's good
    equal-target pairs. The hypothesis is the paper's definition of
    goodness, not an assumed length bound. -/
theorem power_two_good_pair_exact {k : Nat} (hk : 0 < k) (e : Nat)
    (good : ∀ s, Valid k (2^e) s → ∃ m, ReachIn m s (List.replicate k (2^e))) :
    (∀ s, Valid k (2^e) s → ∃ m, ReachIn m s (List.replicate k (2^e)) ∧ m ≤ (k-1)*e) ∧
      ∃ s, Valid k (2^e) s ∧
        ∀ m, ReachIn m s (List.replicate k (2^e)) → (k-1)*e ≤ m :=
  ⟨fun s hv => power_two_upper e hv (fairable_primitive hk (good s hv)),
    power_two_sharp hk e⟩

#print axioms power_two_upper
#print axioms power_two_sharp
#print axioms power_two_good_pair_exact

end DoublingRule
