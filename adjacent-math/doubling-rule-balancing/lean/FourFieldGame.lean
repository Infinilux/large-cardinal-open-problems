import PowerOfTwoShortest
import FourFieldArithmetic

namespace DoublingRule

def Paired (n : Nat) (s : List Nat) : Prop :=
  ∃ a b, 0 < a ∧ 0 < b ∧ a+b = 2*n ∧ s.Perm [a,a,b,b]

def FourWin (n : Nat) (s : List Nat) : Prop :=
  ¬ Paired n s ∧ ∃ t, Move s t ∧ Paired n t

def FourDraw (n : Nat) (s : List Nat) : Prop :=
  Valid 4 n s ∧ ¬ Paired n s ∧ ¬ FourWin n s

def Compatible (n x y : Nat) : Prop := x = y ∨ x+y = 2*n

private theorem fsum {s t : List Nat} (h : s.Perm t) : s.sum = t.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap a b r => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem mem_paired {n : Nat} {s : List Nat} (hp : Paired n s) {x y : Nat}
    (hx : x ∈ s) (hy : y ∈ s) : Compatible n x y := by
  obtain ⟨a,b,_,_,hs,hr⟩ := hp
  have hx' := hr.mem_iff.mp hx
  have hy' := hr.mem_iff.mp hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx' hy'
  unfold Compatible
  omega

private theorem oddcount_paired {n : Nat} {s : List Nat} (hp : Paired n s) :
    OddCount s = 0 ∨ OddCount s = 4 := by
  obtain ⟨a,b,_,_,hs,hr⟩ := hp
  unfold OddCount
  rw [hr.countP_eq]
  by_cases he : a%2 = 1 <;> by_cases hf : b%2 = 1
  · simp [he,hf]
  · omega
  · omega
  · simp [he,hf]

private theorem oddcount_two_cons (a b : Nat) (r : List Nat) :
    OddCount (a::b::r) = OddCount r + a%2 + b%2 := by
  unfold OddCount
  simp only [List.countP_cons,decide_eq_true_eq]
  split <;> split <;> omega

private theorem oddcount_perm {s t : List Nat} (h : s.Perm t) :
    OddCount s = OddCount t := h.countP_eq _

private theorem move_to_paired_edits_odds {n : Nat} {s : List Nat}
    {a b : Nat} {r : List Nat} (hn : OddCount s = 2) (_hab : a < b)
    (h : s.Perm (a :: b :: r)) (hp : Paired n (2*a :: (b-a) :: r)) :
    a%2 = 1 ∧ b%2 = 1 := by
  have hs := oddcount_perm h
  have hout := oddcount_paired hp
  rw [oddcount_two_cons] at hs hout
  omega

private theorem win_compatibility_even {n : Nat} {s : List Nat}
    (hn : OddCount s = 2) (hw : FourWin n s) {x y : Nat}
    (hx : x ∈ s) (hy : y ∈ s) (hxe : x%2 = 0) (hye : y%2 = 0) :
    Compatible n x y := by
  obtain ⟨_,t,⟨a,b,r,_,hab,hσ,hτ⟩,hc⟩ := hw
  have hh : Paired n (2*a :: (b-a) :: r) := by
    obtain ⟨u,v,hu,hv,hs,hp⟩ := hc
    exact ⟨u,v,hu,hv,hs,hτ.symm.trans hp⟩
  obtain ⟨ha,hb⟩ := move_to_paired_edits_odds hn hab hσ hh
  have hxr := hσ.mem_iff.mp hx
  have hyr := hσ.mem_iff.mp hy
  simp only [List.mem_cons] at hxr hyr
  have hx' : x ∈ r := by
    rcases hxr with h | h | h
    · omega
    · omega
    · exact h
  have hy' : y ∈ r := by
    rcases hyr with h | h | h
    · omega
    · omega
    · exact h
  exact mem_paired hh (by simp [hx']) (by simp [hy'])

private theorem choose_pair {s : List Nat} {a b : Nat} (ha : a ∈ s) (hb : b ∈ s)
    (hn : a ≠ b) : ∃ r, s.Perm (a :: b :: r) := by
  have hb' : b ∈ s.erase a := (List.mem_erase_of_ne (Ne.symm hn)).mpr hb
  exact ⟨_, (List.perm_cons_erase ha).trans (.cons _ (List.perm_cons_erase hb'))⟩

private theorem no_move_paired {n : Nat} {s : List Nat} (hh : FourDraw n s) :
    ∀ t, Move s t → ¬ Paired n t := by
  intro t hm ht
  exact hh.2.2 ⟨hh.2.1,t,hm,ht⟩

private theorem assume_all_win {n : Nat} {s : List Nat} (hh : FourDraw n s)
    (hd : ¬∃ t, Move s t ∧ FourDraw n t) : ∀ t, Move s t → FourWin n t := by
  classical
  intro t ht
  apply Classical.byContradiction
  intro hn
  exact hd ⟨t,ht,move_valid hh.1 ht,no_move_paired hh t ht,hn⟩

private theorem cross_compat {n x y w z : Nat} {s : List Nat}
    (hv : Positive s) (hperm : s.Perm [x,y,w,z])
    (hxo : x%2 = 1) (hwo : w%2 = 1) (hye : y%2 = 0) (hze : z%2 = 0)
    (hwin : ∀ t, Move s t → FourWin n t) :
    Compatible n (2 * min x y) z := by
  have he : x ≠ y := by omega
  have helper (a b : Nat) (hs : s.Perm [a,b,w,z]) (hab : a < b)
      (hab' : (b-a)%2 = 1) :
      Compatible n (2*a) z := by
    have ha : 0 < a := hv a (hs.mem_iff.mpr (by simp))
    let t := [2*a,b-a,w,z]
    have hm : Move s t := ⟨a,b,[w,z],ha,hab,hs,.rfl⟩
    have hOdd : OddCount t = 2 := by simp [t,OddCount,hab',hwo,hze]
    exact win_compatibility_even hOdd (hwin t hm) (by simp [t]) (by simp [t]) (by omega) hze
  by_cases hxy : x ≤ y
  · rw [Nat.min_eq_left hxy]
    exact helper x y hperm (by omega) (by omega)
  · rw [Nat.min_eq_right (by omega)]
    exact helper y x (hperm.trans (.swap y x [w,z])) (by omega) (by omega)

private theorem oddlist_compat {n : Nat} {s : List Nat} (hv : Valid 4 n s)
    (hOdd : ∀ a ∈ s, a%2 = 1)
    (hwin : ∀ t, Move s t → FourWin n t) :
    ∀ x ∈ s, ∀ y ∈ s, x < y → Compatible n (2*x) (y-x) := by
  intro x hx y hy hxy
  obtain ⟨r,hσ⟩ := choose_pair hx hy (by omega)
  have hlen := hσ.length_eq
  rw [hv.1] at hlen
  simp only [List.length_cons] at hlen
  have hr : OddCount r = 2 := by
    unfold OddCount
    -- Obtain the count through the length iff.
    have h : r.countP (fun x => decide (x%2 = 1)) = r.length :=
      List.countP_eq_length.mpr (fun a ha => by
        simp only [decide_eq_true_eq]
        exact hOdd a (hσ.mem_iff.mpr (by simp [ha])))
    omega
  let t := 2*x :: (y-x) :: r
  have ht : Move s t := ⟨x,y,r,hv.2.2 x hx,hxy,hσ,.rfl⟩
  have hxo := hOdd x hx
  have hyo := hOdd y hy
  have hd : (y-x)%2 = 0 := by omega
  have hct : OddCount t = 2 := by
    unfold t
    rw [oddcount_two_cons]
    omega
  exact win_compatibility_even hct (hwin t ht) (by simp [t]) (by simp [t]) (by omega) hd

private theorem sum_par (s : List Nat) : s.sum % 2 = OddCount s % 2 := by
  induction s with
  | nil => rfl
  | cons a r ih =>
    unfold OddCount at *
    simp only [List.sum_cons,List.countP_cons,decide_eq_true_eq]
    split <;> omega

private theorem sort_pair {s : List Nat} (h : s.length = 2) :
    ∃ x y, s.Perm [x,y] ∧ x ≤ y := by
  cases s with
  | nil => simp at h
  | cons x r =>
    cases r with
    | nil => simp at h
    | cons y r =>
      have he : r = [] := by
        have hz : r.length = 0 := by simp only [List.length_cons] at h; omega
        exact List.length_eq_zero_iff.mp hz
      subst r
      by_cases hl : x ≤ y
      · exact ⟨x,y,.rfl,hl⟩
      · exact ⟨y,x,.swap y x [],by omega⟩

private theorem sort_four {s : List Nat} (h : s.length = 4) :
    ∃ a b c d, s.Perm [a,b,c,d] ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d := by
  let r := s.mergeSort (fun a b => decide (a ≤ b))
  have hp : r.Perm s := List.mergeSort_perm _ _
  have hl : r.length = 4 := hp.length_eq.trans h
  have hsorted : r.Pairwise (· ≤ ·) := by
    simpa only [r,decide_eq_true_eq] using
      List.pairwise_mergeSort
        (le := fun a b : Nat => decide (a ≤ b))
        (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) s
  cases hr : r with
  | nil => simp [hr] at hl
  | cons a r₁ =>
    cases r₁ with
    | nil => simp [hr] at hl
    | cons b r₂ =>
      cases r₂ with
      | nil => simp [hr] at hl
      | cons c r₃ =>
        cases r₃ with
        | nil => simp [hr] at hl
        | cons d r₄ =>
          have hz : r₄.length = 0 := by simp only [hr,List.length_cons] at hl; omega
          have he : r₄ = [] := List.length_eq_zero_iff.mp hz
          subst r₄
          rw [hr] at hp hsorted
          have hget := List.pairwise_iff_getElem.mp hsorted
          exact ⟨a,b,c,d,hp.symm,hget 0 1 (by simp) (by simp) (by simp),
            hget 1 2 (by simp) (by simp) (by simp),
            hget 2 3 (by simp) (by simp) (by simp)⟩

private theorem all_odd_draw_step {n e : Nat} {s : List Nat} (hn : n = 2^e)
    (hh : FourDraw n s) (hOdd : OddCount s = 4) :
    ∃ t, Move s t ∧ FourDraw n t := by
  classical
  apply Classical.byContradiction
  intro hnot
  have hwin := assume_all_win hh hnot
  have hall : ∀ x ∈ s, x%2 = 1 := by
    have h := List.countP_eq_length.mp (hOdd.trans hh.1.1.symm)
    simpa only [decide_eq_true_eq] using h
  obtain ⟨a,b,c,d,hp,hab,hbc,hcd⟩ := sort_four hh.1.1
  have hsum := fsum hp
  rw [hh.1.2.1] at hsum
  simp only [List.sum_cons,List.sum_nil] at hsum
  have ha := hh.1.2.2 a (hp.mem_iff.mpr (by simp))
  obtain ⟨h1,h2⟩ := four_odds_paired hn ha hab hbc hcd (by omega)
    (fun x hx y hy hxy => oddlist_compat hh.1 hall hwin x (hp.mem_iff.mpr hx)
      y (hp.mem_iff.mpr hy) hxy)
  have hcc := hh.1.2.2 c (hp.mem_iff.mpr (by simp))
  exact hh.2.1 ⟨a,c,ha,hcc,by omega,by simpa only [← h1,← h2] using hp⟩

private theorem two_odd_draw_step {n e : Nat} {s : List Nat} (hn : n = 2^e)
    (hEven : n%2 = 0) (hh : FourDraw n s) (hOdd : OddCount s = 2) :
    ∃ t, Move s t ∧ FourDraw n t := by
  classical
  apply Classical.byContradiction
  intro hnot
  have hwin := assume_all_win hh hnot
  let p := fun x : Nat => decide (x%2 = 1)
  let o := s.filter p
  let v := s.filter (fun x => !p x)
  have hlen : o.length = 2 := (List.countP_eq_length_filter.trans rfl).symm.trans hOdd
  have hlen' : v.length = 2 := by
    have hz := hh.1.1
    have hh := (List.filter_append_perm p s).length_eq
    change (o ++ v).length = s.length at hh
    rw [List.length_append, hlen] at hh
    omega
  obtain ⟨x,y,ho,hxy⟩ := sort_pair hlen
  obtain ⟨a,b,he,hab⟩ := sort_pair hlen'
  have hp : s.Perm [x,y,a,b] :=
    (List.filter_append_perm p s).symm.trans (ho.append he)
  have hx : x%2 = 1 := by
    have ht := (List.mem_filter.mp (ho.mem_iff.mpr (by simp : x ∈ [x,y]))).2
    simpa only [p, decide_eq_true_eq] using ht
  have hy : y%2 = 1 := by
    have ht := (List.mem_filter.mp (ho.mem_iff.mpr (by simp : y ∈ [x,y]))).2
    simpa only [p, decide_eq_true_eq] using ht
  have ha : a%2 = 0 := by
    have ht := (List.mem_filter.mp (he.mem_iff.mpr (by simp : a ∈ [a,b]))).2
    simp [p] at ht
    omega
  have hb : b%2 = 0 := by
    have ht := (List.mem_filter.mp (he.mem_iff.mpr (by simp : b ∈ [a,b]))).2
    simp [p] at ht
    omega
  have hsum := fsum hp
  rw [hh.1.2.1] at hsum
  simp only [List.sum_cons,List.sum_nil] at hsum
  have hpos := hh.1.2.2
  have hxa := cross_compat hpos (hp.trans (.cons x (.swap a y [b]))) hx hy ha hb hwin
  have hya := cross_compat hpos (hp.trans ((List.Perm.swap y x [a,b]).trans
    (.cons y (.swap a x [b])))) hy hx ha hb hwin
  have hp' := hp.trans (.cons x (.cons y (.swap b a [])))
  have hxb := cross_compat hpos (hp'.trans (.cons x (.swap b y [a]))) hx hy hb ha hwin
  have hyb := cross_compat hpos (hp'.trans ((List.Perm.swap y x [b,a]).trans
    (.cons y (.swap b x [a])))) hy hx hb ha hwin
  have hapos := hpos a (hp.mem_iff.mpr (by simp))
  have hxpos := hpos x (hp.mem_iff.mpr (by simp))
  obtain ⟨hn4,hx1,hy3,ha6,hb6⟩ := two_odds_exception hn hEven hapos hxpos hab hxy ha hb
    hx hy (by omega) (by simpa only [Nat.min_comm,Compatible] using hxa)
    (by simpa only [Nat.min_comm,Compatible] using hya) (by simpa only [Nat.min_comm,Compatible] using hxb)
    (by simpa only [Nat.min_comm,Compatible] using hyb)
  have hwin' : FourWin n s := by
    have hm : Move s [2,2,6,6] :=
      ⟨1,3,[6,6],by decide,by decide,by simpa [hx1,hy3,ha6,hb6] using hp,.rfl⟩
    exact ⟨hh.2.1,_,hm,2,6,by decide,by decide,by omega,.rfl⟩
  exact hh.2.2 hwin'

private abbrev doubled (s : List Nat) := s.map (2*·)
private abbrev halved (s : List Nat) := s.map (·/2)

private theorem halve_double (s : List Nat) : halved (doubled s) = s := by
  unfold halved doubled
  rw [List.map_map]
  have hh : ∀ x ∈ s, ((fun x : Nat => x/2) ∘ (2*·)) x = id x := by
    intro x _
    simp only [Function.comp_apply,id_eq]
    omega
  rw [List.map_congr_left hh,List.map_id]

private theorem double_halve {s : List Nat} (he : ∀ x ∈ s, x%2 = 0) :
    doubled (halved s) = s := by
  unfold halved doubled
  rw [List.map_map]
  have hh : ∀ x ∈ s, ((2*·) ∘ (fun x : Nat => x/2)) x = id x := by
    intro x hx
    have h := he x hx
    simp only [Function.comp_apply,id_eq]
    omega
  rw [List.map_congr_left hh,List.map_id]

private theorem doubled_even (s : List Nat) : ∀ x ∈ doubled s, x%2 = 0 := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  omega

private theorem even_move {s t : List Nat} (he : ∀ x ∈ s, x%2 = 0) (hm : Move s t) :
    ∀ x ∈ t, x%2 = 0 := by
  obtain ⟨a,b,r,_,_,hp,hq⟩ := hm
  have ha := he a (hp.mem_iff.mpr (by simp))
  have hb := he b (hp.mem_iff.mpr (by simp))
  intro x hx
  have ht := hq.mem_iff.mp hx
  simp only [List.mem_cons] at ht
  rcases ht with rfl | rfl | hx
  · omega
  · omega
  · exact he x (hp.mem_iff.mpr (by simp [hx]))

private theorem move_halve {s t : List Nat} (he : ∀ x ∈ s, x%2 = 0) (hm : Move s t) :
    Move (halved s) (halved t) := by
  obtain ⟨a,b,r,ha,hab,hp,hq⟩ := hm
  have hae := he a (hp.mem_iff.mpr (by simp))
  have hbe := he b (hp.mem_iff.mpr (by simp))
  refine ⟨a/2,b/2,halved r,by omega,by omega,hp.map _,?_⟩
  have h := hq.map (· / 2)
  simpa only [List.map_cons,show (2*a)/2 = 2*(a/2) by omega,
    show (b-a)/2 = b/2-a/2 by omega] using h

private theorem paired_halve {s : List Nat} {n : Nat}
    (he : ∀ x ∈ s, x%2 = 0) (h : Paired (2*n) s) : Paired n (halved s) := by
  obtain ⟨a,b,ha,hb,hs,hp⟩ := h
  have hae := he a (hp.mem_iff.mpr (by simp))
  have hbe := he b (hp.mem_iff.mpr (by simp))
  exact ⟨a/2,b/2,by omega,by omega,by omega,hp.map _⟩

private theorem paired_double {s : List Nat} {n : Nat} (h : Paired n s) :
    Paired (2*n) (doubled s) := by
  obtain ⟨a,b,ha,hb,hs,hp⟩ := h
  exact ⟨2*a,2*b,by omega,by omega,by omega,hp.map _⟩

private theorem four_win_double_iff {n : Nat} {s : List Nat} :
    FourWin (2*n) (doubled s) ↔ FourWin n s := by
  constructor
  · rintro ⟨hn,t,hm,hp⟩
    have hd := doubled_even s
    have hm' := move_halve hd hm
    rw [halve_double] at hm'
    exact ⟨fun hh => hn (paired_double hh),halved t,hm',paired_halve (even_move hd hm) hp⟩
  · rintro ⟨hn,t,hm,hp⟩
    exact ⟨fun hh => hn (by simpa only [halve_double] using paired_halve (doubled_even s) hh),
      doubled t,hm.double,paired_double hp⟩

private theorem sum_doubled (s : List Nat) : (doubled s).sum = 2*s.sum := by
  induction s with
  | nil => rfl
  | cons a r ih => simp only [doubled,List.map_cons,List.sum_cons,ih]; omega

private theorem valid_half {s : List Nat} {n : Nat}
    (he : ∀ x ∈ s, x%2 = 0) (hv : Valid 4 (2*n) s) : Valid 4 n (halved s) := by
  refine ⟨by simpa using hv.1, ?_, ?_⟩
  · have hh := sum_doubled (halved s)
    rw [double_halve he,hv.2.1] at hh
    omega
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    have hxpos := hv.2.2 x hx
    have hxe := he x hx
    omega

private theorem valid_double {s : List Nat} {n : Nat}
    (hv : Valid 4 n s) : Valid 4 (2*n) (doubled s) := by
  refine ⟨by simpa using hv.1, ?_, ?_⟩
  · rw [sum_doubled,hv.2.1]
    omega
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    have hxpos := hv.2.2 x hx
    omega

theorem four_draw_step {e : Nat} {s : List Nat} (hh : FourDraw (2^e) s) :
    ∃ t, Move s t ∧ FourDraw (2^e) t := by
  induction e generalizing s with
  | zero =>
    have hsum : s.sum = s.length := hh.1.2.1.trans (by simpa using hh.1.1.symm)
    have hones : ∀ x ∈ s, x = 1 := by
      have basic (l : List Nat) :
          Positive l → l.length ≤ l.sum ∧ (l.sum = l.length → ∀ x ∈ l, x = 1) := by
        induction l with
        | nil => simp
        | cons a r ih =>
          intro hp
          have ha := hp a (by simp)
          obtain ⟨h1,h2⟩ := ih (fun x hx => hp x (by simp [hx]))
          simp only [List.sum_cons,List.length_cons,List.mem_cons]
          refine ⟨by omega, ?_⟩
          intro hEq x hx
          rcases hx with rfl | hx
          · omega
          · exact h2 (by omega) x hx
      exact (basic s hh.1.2.2).2 hsum
    have hhit : s = [1,1,1,1] :=
      List.eq_replicate_iff.mpr ⟨hh.1.1,hones⟩
    exact False.elim (hh.2.1 ⟨1,1,by decide,by decide,rfl,hhit ▸ .rfl⟩)
  | succ e ih =>
    have hpow : 2^(e+1) = 2*2^e := by rw [Nat.pow_succ,Nat.mul_comm]
    have hEven : 2^(e+1)%2 = 0 := by rw [hpow]; omega
    have hcount : OddCount s % 2 = 0 := by
      rw [← sum_par, hh.1.2.1]
      rw [Nat.mul_mod]
      simp
    have hlim : OddCount s ≤ 4 := by rw [← hh.1.1]; exact List.countP_le_length
    by_cases h4 : OddCount s = 4
    · exact all_odd_draw_step rfl hh h4
    by_cases h2 : OddCount s = 2
    · exact two_odd_draw_step rfl hEven hh h2
    have hz : OddCount s = 0 := by omega
    have he : ∀ x ∈ s, x%2 = 0 := by
      intro x hx
      have ht := List.countP_eq_zero.mp hz x hx
      simp only [decide_eq_true_eq] at ht
      omega
    rw [hpow] at hh ⊢
    have hh' : FourDraw (2^e) (halved s) := by
      refine ⟨valid_half he hh.1, ?_, ?_⟩
      · intro h
        exact hh.2.1 (by simpa only [double_halve he] using paired_double h)
      · intro h
        have h' := four_win_double_iff.mpr h
        rw [double_halve he] at h'
        exact hh.2.2 h'
    obtain ⟨t,hm,ht⟩ := ih hh'
    refine ⟨doubled t, ?_, valid_double ht.1, ?_, ?_⟩
    · simpa only [double_halve he] using hm.double
    · intro h
      exact ht.2.1 (by simpa only [halve_double] using paired_halve (doubled_even t) h)
    · exact fun h => ht.2.2 (four_win_double_iff.mp h)

private theorem terminal_paired {s : List Nat} {n : Nat} (hn : 0 < n)
    (h : Terminal 4 n s) : Paired n s := by
  have e : s = [n,n,n,n] := h
  exact ⟨n,n,hn,hn,by omega,e ▸ .rfl⟩

private theorem terminal_double {s : List Nat} {n : Nat} :
    Terminal 4 (2*n) (doubled s) ↔ Terminal 4 n s := by
  constructor
  · intro h
    unfold Terminal at *
    have he := congrArg halved h
    rw [halve_double] at he
    unfold halved at he
    simpa only [List.map_replicate, show (2*n)/2 = n by omega] using he
  · intro h
    unfold Terminal at *
    rw [h]
    exact List.map_replicate

private theorem force_double {n m : Nat} {ours : Bool} {s : List Nat}
    (h : ForcesWithin 4 n m ours s) : ForcesWithin 4 (2*n) m ours (doubled s) := by
  classical
  induction m generalizing s ours with
  | zero => exact ⟨terminal_double.mpr h.1,h.2⟩
  | succ m ih =>
    by_cases ht : Terminal 4 n s
    · have ht' := terminal_double.mpr ht
      simp only [ForcesWithin,ite_eq_left ht,ite_eq_left ht'] at *
      exact h
    · have ht' : ¬ Terminal 4 (2*n) (doubled s) := fun hh => ht (terminal_double.mp hh)
      cases ours with
      | true =>
        simp only [ForcesWithin,ite_eq_right ht,ite_eq_right ht',ite_true] at *
        obtain ⟨t,hm,hw⟩ := h
        exact ⟨doubled t,hm.double,ih hw⟩
      | false =>
        simp only [ForcesWithin,ite_eq_right ht,ite_eq_right ht',Bool.false_eq_true,ite_false] at *
        intro t hm
        have he : ∀ x ∈ t, x%2 = 0 := even_move (doubled_even s) hm
        have hm' := move_halve (doubled_even s) hm
        rw [halve_double] at hm'
        have hh := ih (h (halved t) hm')
        rwa [double_halve he] at hh

private theorem paired_mirror {n : Nat} {s t : List Nat} (hP : Paired n s)
    (hm : Move s t) :
    ∃ u, Move t u ∧ ¬ Terminal 4 n t ∧ Paired n u ∧ (∀ x ∈ u, x%2 = 0) := by
  obtain ⟨a,b,_,_,hs,hPa⟩ := hP
  obtain ⟨x,y,r,hx,hxy,hσ,hτ⟩ := hm
  have hx' := hPa.mem_iff.mp (hσ.mem_iff.mpr (by simp : x ∈ x::y::r))
  have hy' := hPa.mem_iff.mp (hσ.mem_iff.mpr (by simp : y ∈ x::y::r))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx' hy'
  have hc : x = a ∧ y = b ∨ x = b ∧ y = a := by omega
  have hsz : x+y = 2*n := by omega
  have hP' : s.Perm [x,y,x,y] := by
    rcases hc with ⟨hx',hy'⟩ | ⟨hx',hy'⟩
    · rw [hx',hy']
      exact hPa.trans (.cons a (.swap b a [b]))
    · rw [hx',hy']
      have hrev : ([a,a,b,b] : List Nat).Perm [b,b,a,a] :=
        List.perm_append_comm (l₁ := [a,a]) (l₂ := [b,b])
      exact hPa.trans (hrev.trans (.cons b (.swap a b [a])))
  have hr : r.Perm [x,y] := by
    have h' := hσ.symm.trans hP'
    simpa using h'
  let u := [2*x,2*x,y-x,y-x]
  have ht : t.Perm [2*x,y-x,x,y] := hτ.trans (.cons _ (.cons _ hr))
  refine ⟨u, ?_, ?_, ⟨2*x,y-x,by omega,by omega,by omega,.rfl⟩, ?_⟩
  · have hα : ([2*x,y-x,x,y] : List Nat).Perm [x,y,2*x,y-x] :=
      List.perm_append_comm (l₁ := [2*x,y-x]) (l₂ := [x,y])
    exact ⟨x,y,[2*x,y-x],hx,hxy,ht.trans hα,.cons _ (.swap _ _ [_])⟩
  · intro h
    have hxmem : x ∈ t := ht.mem_iff.mpr (by simp)
    have hymem : y ∈ t := ht.mem_iff.mpr (by simp)
    unfold Terminal at h
    rw [h] at hxmem hymem
    have h1 := (List.mem_replicate.mp hxmem).2
    have h2 := (List.mem_replicate.mp hymem).2
    omega
  · intro z hz
    simp only [u,List.mem_cons,List.not_mem_nil,or_false] at hz
    omega

theorem paired_is_losing {e : Nat} {s : List Nat} (hP : Paired (2^e) s) :
    ForcesWithin 4 (2^e) (2*e) false s := by
  induction e generalizing s with
  | zero =>
    obtain ⟨a,b,ha,hb,hs,hp⟩ := hP
    have ea : a = 1 := by omega
    have eb : b = 1 := by omega
    simp only [ea,eb] at hp
    have he : s = [1,1,1,1] := (List.perm_replicate (n := 4) (a := 1)).mp hp
    exact ⟨he,rfl⟩
  | succ e ih =>
    have hpow : 2^(e+1) = 2*2^e := by rw [Nat.pow_succ,Nat.mul_comm]
    have hlen : 2*(e+1) = (2*e+1)+1 := by omega
    rw [hlen]
    by_cases ht : Terminal 4 (2^(e+1)) s
    · simp [ForcesWithin,ht]
    · simp only [ForcesWithin,ite_eq_right ht,Bool.false_eq_true,ite_false]
      intro t hm
      obtain ⟨u,hmu,ht',hPu,he⟩ := paired_mirror hP hm
      simp only [ite_eq_right ht',ite_true]
      refine ⟨u,hmu,?_⟩
      rw [hpow] at hPu ⊢
      have hh := force_double (ih (paired_halve he hPu))
      rwa [double_halve he] at hh

theorem four_win_forces {e : Nat} {s : List Nat} (hw : FourWin (2^e) s) :
    ForcesWithin 4 (2^e) (2*e+1) true s := by
  classical
  obtain ⟨hn,t,hm,ht⟩ := hw
  have hp : 0 < 2^e := Nat.pow_pos (by decide)
  have hnt : ¬ Terminal 4 (2^e) s := fun h => hn (terminal_paired hp h)
  simp only [ForcesWithin,ite_eq_right hnt,ite_true]
  exact ⟨t,hm,paired_is_losing ht⟩

theorem force_exclusive {k n a b : Nat} {ours : Bool} {s : List Nat}
    (ha : ForcesWithin k n a ours s) (hb : ForcesWithin k n b (!ours) s) : False := by
  classical
  induction a generalizing b ours s with
  | zero =>
    have ht := ha.1
    have h := ha.2
    subst ours
    cases b with
    | zero => exact Bool.noConfusion hb.2
    | succ b => simp [ForcesWithin,ht] at hb
  | succ a ih =>
    cases b with
    | zero =>
      have ht := hb.1
      cases ours
      · exact Bool.noConfusion hb.2
      · simp [ForcesWithin,ht] at ha
    | succ b =>
      by_cases ht : Terminal k n s
      · cases ours <;> simp_all [ForcesWithin]
      · cases ours with
        | true =>
          simp only [ForcesWithin,ite_eq_right ht,ite_true] at ha
          simp only [ForcesWithin,ite_eq_right ht,Bool.not_true,
            Bool.false_eq_true,ite_false] at hb
          obtain ⟨t,hm,hf⟩ := ha
          exact ih hf (hb t hm)
        | false =>
          simp only [ForcesWithin,ite_eq_right ht,Bool.false_eq_true,ite_false] at ha
          simp only [ForcesWithin,ite_eq_right ht,Bool.not_false,ite_true] at hb
          obtain ⟨t,hm,hf⟩ := hb
          exact ih (ha t hm) hf

theorem four_draw_safe_reply {e : Nat} {s : List Nat} (h : FourDraw (2^e) s) :
    ∀ t, Move s t → FourDraw (2^e) t ∨ FourWin (2^e) t := by
  classical
  intro t hm
  by_cases hwin : FourWin (2^e) t
  · exact Or.inr hwin
  · exact Or.inl ⟨move_valid h.1 hm,no_move_paired h t hm,hwin⟩

theorem four_draw_not_forced {e fuel : Nat} {s : List Nat} {ours : Bool}
    (h : FourDraw (2^e) s) : ¬ ForcesWithin 4 (2^e) fuel ours s := by
  classical
  have hn : 0 < 2^e := Nat.pow_pos (by decide)
  have ht : ¬ Terminal 4 (2^e) s := fun hterminal => h.2.1 (terminal_paired hn hterminal)
  induction fuel generalizing s ours with
  | zero => exact fun h => ht h.1
  | succ fuel ih =>
    cases ours with
    | true =>
      simp only [ForcesWithin,ite_eq_right ht,ite_true]
      rintro ⟨t,hm,hw⟩
      rcases four_draw_safe_reply h t hm with hd | hW
      · exact ih hd (fun hterminal => hd.2.1 (terminal_paired hn hterminal)) hw
      · exact force_exclusive hw (four_win_forces hW)
    | false =>
      simp only [ForcesWithin,ite_eq_right ht,Bool.false_eq_true,ite_false]
      intro hw
      obtain ⟨t,hm,hd⟩ := four_draw_step h
      exact ih hd (fun hterminal => hd.2.1 (terminal_paired hn hterminal)) (hw t hm)

noncomputable def four_forever {e : Nat} (s : {s : List Nat // FourDraw (2^e) s}) :
    Nat → {s : List Nat // FourDraw (2^e) s}
  | 0 => s
  | m+1 =>
    let h := four_draw_step (four_forever s m).property
    ⟨Classical.choose h,(Classical.choose_spec h).2⟩

theorem four_draw_forever {e : Nat} {s : List Nat} (h : FourDraw (2^e) s) :
    ∃ f : Nat → List Nat, f 0 = s ∧
      ∀ m, Move (f m) (f (m+1)) ∧ FourDraw (2^e) (f m) := by
  refine ⟨fun m => (four_forever ⟨s,h⟩ m).val,rfl,?_⟩
  intro m
  exact ⟨(Classical.choose_spec (four_draw_step (four_forever ⟨s,h⟩ m).property)).1,
    (four_forever ⟨s,h⟩ m).property⟩

theorem four_field_classification {s : List Nat} {e : Nat}
    (hv : Valid 4 (2^e) s) :
    (Paired (2^e) s ∧ ForcesWithin 4 (2^e) (2*e) false s) ∨
    (FourWin (2^e) s ∧ ForcesWithin 4 (2^e) (2*e+1) true s) ∨
    (FourDraw (2^e) s ∧ (∀ fuel ours, ¬ ForcesWithin 4 (2^e) fuel ours s) ∧
      ∃ f : Nat → List Nat, f 0 = s ∧
        ∀ m, Move (f m) (f (m+1)) ∧ FourDraw (2^e) (f m)) := by
  classical
  by_cases hp : Paired (2^e) s
  · exact Or.inl ⟨hp,paired_is_losing hp⟩
  by_cases hw : FourWin (2^e) s
  · exact Or.inr (Or.inl ⟨hw,four_win_forces hw⟩)
  have hd : FourDraw (2^e) s := ⟨hv,hp,hw⟩
  exact Or.inr (Or.inr ⟨hd,fun _ _ => four_draw_not_forced hd,four_draw_forever hd⟩)

private theorem paired_drop_two {n x y : Nat} {r : List Nat}
    (h : Paired n (x::y::r)) :
    (x = y ∧ ∃ v, x+v = 2*n ∧ 0 < v ∧ r.Perm [v,v]) ∨
      (x ≠ y ∧ x+y = 2*n ∧ r.Perm [x,y]) := by
  obtain ⟨a,b,ha,hb,hs,hp⟩ := h
  have hx := hp.mem_iff.mp (show x ∈ x::y::r by simp)
  have hy := hp.mem_iff.mp (show y ∈ x::y::r by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  by_cases hxy : x = y
  · apply Or.inl
    refine ⟨hxy,?_⟩
    by_cases hxa : x = a
    · refine ⟨b,by omega,hb,?_⟩
      rw [← hxy,hxa] at hp
      simpa using hp
    · have hxb : x = b := by omega
      refine ⟨a,by omega,ha,?_⟩
      rw [← hxy,hxb] at hp
      have hrev : ([a,a,b,b] : List Nat).Perm [b,b,a,a] :=
        List.perm_append_comm (l₁ := [a,a]) (l₂ := [b,b])
      simpa using hp.trans hrev
  · refine Or.inr ⟨hxy,by omega,?_⟩
    by_cases hxa : x = a
    · have hyb : y = b := by omega
      have hh := hp.trans (.cons a (.swap b a [b]))
      rw [hxa,hyb]
      rw [hxa,hyb] at hh
      simpa using hh
    · have hxb : x = b := by omega
      have hya : y = a := by omega
      have hrev : ([a,a,b,b] : List Nat).Perm [b,b,a,a] :=
        List.perm_append_comm (l₁ := [a,a]) (l₂ := [b,b])
      have hh := hp.trans (hrev.trans (.cons b (.swap a b [a])))
      rw [hxb,hya]
      rw [hxb,hya] at hh
      simpa using hh

theorem four_win_templates {n : Nat} {s : List Nat} :
    FourWin n s ↔ ¬ Paired n s ∧ ∃ a, 0 < a ∧ a < n ∧
      (s.Perm [a,3*a,2*n-2*a,2*n-2*a] ∨ s.Perm [a,2*a,2*n-2*a,2*n-a]) := by
  constructor
  · rintro ⟨hn,t,⟨a,b,r,ha,hab,hσ,hτ⟩,hp⟩
    have hp' : Paired n (2*a :: (b-a) :: r) := by
      obtain ⟨x,y,hx,hy,hs,ht⟩ := hp
      exact ⟨x,y,hx,hy,hs,hτ.symm.trans ht⟩
    rcases paired_drop_two hp' with ⟨he,v,hv,hv0,hr⟩ | ⟨he,hpair,hr⟩
    · have hb : b = 3*a := by omega
      have hv' : v = 2*n-2*a := by omega
      exact ⟨hn,a,ha,by omega,Or.inl (by
        simpa only [hb,hv'] using hσ.trans (.cons _ (.cons _ hr)))⟩
    · have hb : b = 2*n-a := by omega
      have hlt : a < n := by omega
      have ht : s.Perm [a,b,2*a,b-a] := hσ.trans (.cons _ (.cons _ hr))
      have hh : ([b,2*a,b-a] : List Nat).Perm [2*a,b-a,b] :=
        (List.perm_append_singleton b [2*a,b-a]).symm
      have hy' : 2*n-a-a = 2*n-2*a := by omega
      exact ⟨hn,a,ha,hlt,Or.inr (by simpa only [hb,hy'] using ht.trans (.cons _ hh))⟩
  · rintro ⟨hn,a,ha,han,hp | hp⟩
    · let t := [2*a,2*a,2*n-2*a,2*n-2*a]
      have he : 3*a-a = 2*a := by omega
      have hm : Move s t :=
        ⟨a,3*a,[2*n-2*a,2*n-2*a],ha,by omega,hp,by rw [he]⟩
      exact ⟨hn,t,hm,2*a,2*n-2*a,by omega,by omega,by omega,.rfl⟩
    · let t := [2*a,2*n-2*a,2*a,2*n-2*a]
      have he : (2*n-a)-a = 2*n-2*a := by omega
      have hh : ([2*a,2*n-2*a,2*n-a] : List Nat).Perm [2*n-a,2*a,2*n-2*a] :=
        List.perm_append_singleton (2*n-a) [2*a,2*n-2*a]
      have hm : Move s t :=
        ⟨a,2*n-a,[2*a,2*n-2*a],ha,by omega,hp.trans (.cons _ hh),by rw [he]⟩
      exact ⟨hn,t,hm,2*a,2*n-2*a,by omega,by omega,by omega,.cons _ (.swap _ _ [_])⟩

#print axioms four_win_templates
#print axioms four_field_classification
#print axioms four_draw_safe_reply

end DoublingRule
