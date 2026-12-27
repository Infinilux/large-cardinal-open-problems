import FourFieldGame

namespace DoublingRule

private abbrev scale (g : Nat) (s : List Nat) := s.map (· * g)
private abbrev descale (g : Nat) (s : List Nat) := s.map (· / g)

private theorem descale_scale {g : Nat} (hg : 0 < g) (s : List Nat) :
    descale g (scale g s) = s := by
  unfold scale descale
  rw [List.map_map]
  have hh : ∀ x ∈ s, ((·/g) ∘ (·*g)) x = id x := by
    intro x _
    exact Nat.mul_div_cancel x hg
  rw [List.map_congr_left hh,List.map_id]

private theorem scale_descale {g : Nat} {s : List Nat} (hd : ∀ x ∈ s, g ∣ x) :
    scale g (descale g s) = s := by
  unfold scale descale
  rw [List.map_map]
  have hh : ∀ x ∈ s, ((·*g) ∘ (·/g)) x = id x := by
    intro x hx
    exact Nat.div_mul_cancel (hd x hx)
  rw [List.map_congr_left hh,List.map_id]

private theorem scale_dvd (g : Nat) (s : List Nat) :
    ∀ x ∈ scale g s, g ∣ x := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact Nat.dvd_mul_left g y

private theorem move_all_div {g : Nat} {s t : List Nat} (hm : Move s t)
    (hd : ∀ x ∈ s, g ∣ x) : ∀ x ∈ t, g ∣ x := by
  obtain ⟨a,b,r,_,_,hp,hq⟩ := hm
  have ha := hd a (hp.mem_iff.mpr (by simp))
  have hb := hd b (hp.mem_iff.mpr (by simp))
  intro x hx
  have h := hq.mem_iff.mp hx
  simp only [List.mem_cons] at h
  rcases h with rfl | rfl | hx
  · exact Nat.dvd_mul_left_of_dvd ha 2
  · exact Nat.dvd_sub hb ha
  · exact hd x (hp.mem_iff.mpr (by simp [hx]))

private theorem scaled_move {g : Nat} {s t : List Nat} (hg : 0 < g) (hm : Move s t) :
    Move (scale g s) (scale g t) := by
  obtain ⟨a,b,r,ha,hab,hp,hq⟩ := hm
  refine ⟨a*g,b*g,scale g r,Nat.mul_pos ha hg,(Nat.mul_lt_mul_right hg).mpr hab,
    hp.map _,?_⟩
  simpa only [List.map_cons,Nat.mul_assoc,Nat.sub_mul] using hq.map (·*g)

private theorem descaled_move {g : Nat} {s t : List Nat} (hg : 0 < g)
    (hd : ∀ x ∈ s, g ∣ x) (hm : Move s t) :
    Move (descale g s) (descale g t) := by
  obtain ⟨a,b,r,ha,hab,hp,hq⟩ := hm
  have hda := hd a (hp.mem_iff.mpr (by simp))
  have hdb := hd b (hp.mem_iff.mpr (by simp))
  have ea := Nat.div_mul_cancel hda
  have eb := Nat.div_mul_cancel hdb
  have h1 : (2*a)/g = 2*(a/g) := by
    rw [← Nat.mul_div_cancel (2*(a/g)) hg,Nat.mul_assoc,ea]
  have h2 : (b-a)/g = b/g-a/g := by
    rw [← Nat.mul_div_cancel (b/g-a/g) hg,Nat.sub_mul,ea,eb]
  refine ⟨a/g,b/g,descale g r,Nat.div_pos (Nat.le_of_dvd ha hda) hg,?_,hp.map _,?_⟩
  · apply (Nat.mul_lt_mul_right hg).mp
    rwa [ea,eb]
  · simpa only [List.map_cons,h1,h2] using hq.map (·/g)

private theorem terminal_scaled_iff {g k n : Nat} {s : List Nat} (hg : 0 < g) :
    Terminal k (n*g) (scale g s) ↔ Terminal k n s := by
  unfold Terminal
  have hs : scale g (List.replicate k n) = List.replicate k (n*g) := List.map_replicate
  rw [← hs]
  constructor
  · intro h
    have hh := congrArg (descale g) h
    simpa only [descale_scale hg] using hh
  · exact congrArg (scale g)

private theorem paired_scale {g n : Nat} {s : List Nat} (hg : 0 < g) (hp : Paired n s) :
    Paired (n*g) (scale g s) := by
  obtain ⟨a,b,ha,hb,hs,hh⟩ := hp
  exact ⟨a*g,b*g,Nat.mul_pos ha hg,Nat.mul_pos hb hg,
    by rw [← Nat.add_mul,hs,Nat.mul_assoc],hh.map _⟩

private theorem paired_descale {g n : Nat} {s : List Nat} (hg : 0 < g)
    (hd : ∀ x ∈ s, g ∣ x) (hp : Paired (n*g) s) : Paired n (descale g s) := by
  obtain ⟨a,b,ha,hb,hs,hh⟩ := hp
  have hda := hd a (hh.mem_iff.mpr (by simp))
  have hdb := hd b (hh.mem_iff.mpr (by simp))
  refine ⟨a/g,b/g,Nat.div_pos (Nat.le_of_dvd ha hda) hg,
    Nat.div_pos (Nat.le_of_dvd hb hdb) hg,?_,hh.map _⟩
  apply Nat.eq_of_mul_eq_mul_right hg
  rw [Nat.add_mul,Nat.div_mul_cancel hda,Nat.div_mul_cancel hdb,hs,Nat.mul_assoc]

theorem paired_scaled_iff {g n : Nat} {s : List Nat} (hg : 0 < g) :
    Paired (n*g) (scale g s) ↔ Paired n s :=
  ⟨fun h => by simpa only [descale_scale hg] using paired_descale hg (scale_dvd g s) h,
    paired_scale hg⟩

theorem win_scaled_iff {g n : Nat} {s : List Nat} (hg : 0 < g) :
    FourWin (n*g) (scale g s) ↔ FourWin n s := by
  constructor
  · rintro ⟨h,t,hm,hp⟩
    refine ⟨fun h' => h (paired_scale hg h'),descale g t,?_,?_⟩
    · simpa only [descale_scale hg] using descaled_move hg (scale_dvd g s) hm
    · exact paired_descale hg (move_all_div hm (scale_dvd g s)) hp
  · rintro ⟨h,t,hm,hp⟩
    exact ⟨fun h' => h ((paired_scaled_iff hg).mp h'),scale g t,scaled_move hg hm,paired_scale hg hp⟩

private theorem force_scaled_iff {g n k m : Nat} {s : List Nat} {ours : Bool} (hg : 0 < g) :
    ForcesWithin k (n*g) m ours (scale g s) ↔ ForcesWithin k n m ours s := by
  classical
  induction m generalizing s ours with
  | zero => simp only [ForcesWithin,terminal_scaled_iff hg]
  | succ m ih =>
    simp only [ForcesWithin,terminal_scaled_iff hg]
    by_cases hs : Terminal k n s
    · rw [ite_eq_left hs,ite_eq_left hs]
    · rw [ite_eq_right hs,ite_eq_right hs]
      cases ours with
      | true =>
        simp only [ite_true]
        constructor
        · rintro ⟨t,hm,hW⟩
          have hd := move_all_div hm (scale_dvd g s)
          have hh := descaled_move hg (scale_dvd g s) hm
          rw [descale_scale hg] at hh
          refine ⟨descale g t,hh,ih.mp ?_⟩
          rwa [scale_descale hd]
        · rintro ⟨t,hm,hW⟩
          exact ⟨scale g t,scaled_move hg hm,ih.mpr hW⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        constructor
        · intro h t hm
          exact ih.mp (h (scale g t) (scaled_move hg hm))
        · intro h t hm
          have hd := move_all_div hm (scale_dvd g s)
          have hh := descaled_move hg (scale_dvd g s) hm
          rw [descale_scale hg] at hh
          have hw := ih.mpr (h (descale g t) hh)
          rwa [scale_descale hd] at hw

private theorem sum_scaled (g : Nat) (s : List Nat) : (scale g s).sum = s.sum*g := by
  induction s with
  | nil => simp
  | cons a r ih => simp [scale,List.sum_cons,ih,Nat.add_mul]

private theorem valid_scaled_iff {g n k : Nat} {s : List Nat} (hg : 0 < g) :
    Valid k (n*g) (scale g s) ↔ Valid k n s := by
  unfold Valid
  rw [show (scale g s).length = s.length by exact List.length_map _, sum_scaled,← Nat.mul_assoc]
  constructor
  · rintro ⟨hl,hs,hp⟩
    refine ⟨hl,Nat.eq_of_mul_eq_mul_right hg hs,?_⟩
    intro x hx
    have hh := hp (x*g) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    by_cases hz : x = 0
    · simp [hz] at hh
    · omega
  · rintro ⟨hl,hs,hp⟩
    refine ⟨hl,by rw [hs],?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact Nat.mul_pos (hp y hy) hg

theorem draw_scaled_iff {g n : Nat} {s : List Nat} (hg : 0 < g) :
    FourDraw (n*g) (scale g s) ↔ FourDraw n s := by
  unfold FourDraw
  rw [valid_scaled_iff hg,paired_scaled_iff hg,win_scaled_iff hg]

/-- Rescaling applies the normalized classification whenever all counts
    are multiples of a positive scale factor and the target divided by that
    factor is a power of two. -/
theorem scaled_four_field_classification {s : List Nat} {e g : Nat}
    (hg : 0 < g) (hd : ∀ x ∈ s, g ∣ x) (hv : Valid 4 (2^e*g) s) :
    (Paired (2^e*g) s ∧ ForcesWithin 4 (2^e*g) (2*e) false s) ∨
    (FourWin (2^e*g) s ∧ ForcesWithin 4 (2^e*g) (2*e+1) true s) ∨
    (FourDraw (2^e*g) s ∧ (∀ fuel ours, ¬ ForcesWithin 4 (2^e*g) fuel ours s) ∧
      ∃ f : Nat → List Nat, f 0 = s ∧
        ∀ m, Move (f m) (f (m+1)) ∧ FourDraw (2^e*g) (f m)) := by
  rw [← scale_descale hd] at hv ⊢
  have hv' := (valid_scaled_iff hg).mp hv
  rcases four_field_classification hv' with ⟨hp,hf⟩ | ⟨hw,hf⟩ | ⟨hr,hf,f,hf0,hfmove⟩
  · exact Or.inl ⟨(paired_scaled_iff hg).mpr hp,(force_scaled_iff hg).mpr hf⟩
  · exact Or.inr (Or.inl ⟨(win_scaled_iff hg).mpr hw,(force_scaled_iff hg).mpr hf⟩)
  · refine Or.inr (Or.inr ⟨(draw_scaled_iff hg).mpr hr, ?_, ?_⟩)
    · intro fuel ours h
      exact hf fuel ours ((force_scaled_iff hg).mp h)
    · refine ⟨fun m => scale g (f m),congrArg (scale g) hf0,?_⟩
      intro m
      exact ⟨scaled_move hg (hfmove m).1,(draw_scaled_iff hg).mpr (hfmove m).2⟩

def CommonGcd : List Nat → Nat
  | [] => 0
  | x::s => Nat.gcd x (CommonGcd s)

theorem dvd_common_gcd {d : Nat} {s : List Nat} :
    d ∣ CommonGcd s ↔ ∀ x ∈ s, d ∣ x := by
  induction s with
  | nil => simp [CommonGcd]
  | cons x r ih => simp [CommonGcd,Nat.dvd_gcd_iff,ih]

private theorem common_gcd_scale (g : Nat) (s : List Nat) :
    CommonGcd (scale g s) = CommonGcd s * g := by
  induction s with
  | nil => simp [CommonGcd]
  | cons a r ih =>
    change Nat.gcd (a*g) (CommonGcd (scale g r)) = Nat.gcd a (CommonGcd r) * g
    rw [ih,Nat.gcd_mul_right]

private theorem common_gcd_replicate {k n : Nat} (hk : 0 < k) :
    CommonGcd (List.replicate k n) = n := by
  apply Nat.dvd_antisymm
  · exact dvd_common_gcd.mp (Nat.dvd_refl _) n (List.mem_replicate.mpr ⟨by omega,rfl⟩)
  · exact dvd_common_gcd.mpr (fun x hx => by
      rw [(List.mem_replicate.mp hx).2]
      exact Nat.dvd_refl _)

private theorem gcd_move {s t : List Nat} (hm : Move s t) :
    CommonGcd t = CommonGcd s ∨ CommonGcd t = 2*CommonGcd s := by
  have hs : CommonGcd s ∣ CommonGcd t :=
    dvd_common_gcd.mpr (move_all_div hm (dvd_common_gcd.mp (Nat.dvd_refl _)))
  have ht : CommonGcd t ∣ CommonGcd s * 2 := by
    rw [← common_gcd_scale]
    apply dvd_common_gcd.mpr
    obtain ⟨a,b,r,_,hab,hp,hq⟩ := hm
    have hd : ∀ x ∈ t, CommonGcd t ∣ x := dvd_common_gcd.mp (Nat.dvd_refl _)
    have ha := hd (2*a) (hq.mem_iff.mpr (by simp))
    have hb := hd (b-a) (hq.mem_iff.mpr (by simp))
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hh := hp.mem_iff.mp hy
    simp only [List.mem_cons] at hh
    rcases hh with h | h | hy
    · rwa [h,Nat.mul_comm]
    · have he := Nat.dvd_add (Nat.dvd_mul_left_of_dvd hb 2) ha
      have he' : 2*(b-a)+2*a = b*2 := by omega
      rwa [h,← he']
    · exact Nat.dvd_mul_right_of_dvd (hd y (hq.mem_iff.mpr (by simp [hy]))) 2
  obtain ⟨z,hz⟩ := hs
  by_cases hg : CommonGcd s = 0
  · exact Or.inl (by simp [hg] at hz; omega)
  rw [hz,Nat.mul_comm (CommonGcd s) z,Nat.mul_comm (CommonGcd s) 2] at ht
  have hd := Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hg) ht
  obtain ⟨v,hv⟩ := hd
  have hzz : z = 1 ∨ z = 2 := by
    by_cases h0 : z = 0
    · simp [h0] at hv
    · have hle : z ≤ 2 := Nat.le_of_dvd (by decide) ⟨v,hv⟩
      omega
  rcases hzz with hz1 | hz2
  · left; simpa [hz1] using hz
  · right; simpa [hz2,Nat.mul_comm] using hz

private theorem gcd_reach_power {m : Nat} {s t : List Nat} (hm : ReachIn m s t) :
    ∃ e, CommonGcd t = 2^e * CommonGcd s := by
  induction hm with
  | refl => exact ⟨0,by simp⟩
  | step h _ ih =>
    obtain ⟨e,he⟩ := ih
    rcases gcd_move h with hh | hh
    · exact ⟨e,he.trans (by rw [hh])⟩
    · exact ⟨e+1,he.trans (by rw [hh,Nat.pow_succ,Nat.mul_assoc])⟩

/-- Independent verification of the paper's gcd normalization on all fairable
    four-field states: the target is the positive gcd times a power of two. -/
theorem four_field_fairable_factor {s : List Nat} {n : Nat}
    (hv : Valid 4 n s) (h : ∃ m, ReachIn m s (List.replicate 4 n)) :
    ∃ e, 0 < CommonGcd s ∧ n = 2^e * CommonGcd s ∧
      ∀ x ∈ s, CommonGcd s ∣ x := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨e,he⟩ := gcd_reach_power hm
  rw [common_gcd_replicate (by decide : 0 < 4)] at he
  refine ⟨e, ?_, he,dvd_common_gcd.mp (Nat.dvd_refl _)⟩
  cases s with
  | nil => simp [Valid] at hv
  | cons a r =>
    exact Nat.gcd_pos_of_pos_left _ (hv.2.2 a (by simp))

theorem four_field_fairable_classification {s : List Nat} {n : Nat}
    (hv : Valid 4 n s) (h : ∃ m, ReachIn m s (List.replicate 4 n)) :
    ∃ e, n = 2^e * CommonGcd s ∧
      ((Paired n s ∧ ForcesWithin 4 n (2*e) false s) ∨
      (FourWin n s ∧ ForcesWithin 4 n (2*e+1) true s) ∨
      (FourDraw n s ∧ (∀ fuel ours, ¬ ForcesWithin 4 n fuel ours s) ∧
        ∃ f : Nat → List Nat, f 0 = s ∧
          ∀ m, Move (f m) (f (m+1)) ∧ FourDraw n (f m))) := by
  obtain ⟨e,hg,hn,hd⟩ := four_field_fairable_factor hv h
  exact ⟨e,hn,hn ▸ scaled_four_field_classification hg hd (hn ▸ hv)⟩

#print axioms four_field_fairable_factor
#print axioms four_field_fairable_classification
#print axioms scaled_four_field_classification

end DoublingRule
