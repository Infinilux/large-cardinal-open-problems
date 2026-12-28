import KiharaNgStopTree

/-! The reverse separation uses one point witnessing failure against every
cofinite-branching response, obtained by the measure lower bound on a
single actual well-founded stopping tree. -/
namespace KiharaNg
open Set MeasureTheory
open scoped ENNReal
open Classical

noncomputable def Mark (C : PrefixCode ℕ Omega) (T : BranchTree finiteIdeal)
    (wf : WellFounded (Down C T)) : List ℕ → Set Cantor :=
  wf.fix fun s rec =>
    if s∈C.stop then ((C.out s).val : Set Cantor)
    else ⋂ m : ℕ, ⋃ n : ℕ,
      if h : m≤n ∧ Down C T (s++[n]) s then rec (s++[n]) h.2 else ∅

noncomputable def TailMark (C : PrefixCode ℕ Omega) (T : BranchTree finiteIdeal)
    (wf : WellFounded (Down C T)) (s : List ℕ) (m : ℕ) : Set Cantor :=
  ⋃ n : ℕ, if m≤n ∧ Down C T (s++[n]) s then Mark C T wf (s++[n]) else ∅

theorem mark_stop {C : PrefixCode ℕ Omega} {T : BranchTree finiteIdeal}
    {wf : WellFounded (Down C T)} {s : List ℕ} (hs : s∈C.stop) :
    Mark C T wf s = ((C.out s).val : Set Cantor) := by
  unfold Mark
  rw [WellFounded.fix_eq,ite_eq_left hs]

theorem mark_nonstop {C : PrefixCode ℕ Omega} {T : BranchTree finiteIdeal}
    {wf : WellFounded (Down C T)} {s : List ℕ} (hs : s∉C.stop) :
    Mark C T wf s = ⋂ m, TailMark C T wf s m := by
  unfold Mark
  rw [WellFounded.fix_eq,ite_eq_right hs]
  simp only [TailMark,Mark,dite_eq_ite]

theorem tail_antitone (C : PrefixCode ℕ Omega) (T : BranchTree finiteIdeal)
    (wf : WellFounded (Down C T)) (s : List ℕ) :
    Antitone (TailMark C T wf s) := by
  intro m m' hm x hx
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  by_cases h : m'≤n ∧ Down C T (s++[n]) s
  · have h' : m≤n ∧ Down C T (s++[n]) s := ⟨hm.trans h.1,h.2⟩
    exact Set.mem_iUnion.mpr ⟨n,by simpa [h'] using (show x∈Mark C T wf (s++[n]) from by simpa [h] using hn)⟩
  · simp [h] at hn

theorem cofinite_child_tail {T : BranchTree finiteIdeal} {s : List ℕ}
    (hs : s∈T.nodes) (m : ℕ) : ∃ n≥m, s++[n]∈T.nodes := by
  have hfin : {n | s++[n]∉T.nodes}.Finite := T.branching s hs
  obtain ⟨k,hk⟩ := hfin.bddAbove
  let n := max m (k+1)
  refine ⟨n,le_max_left _ _,?_⟩
  by_contra hn
  have hle := hk hn
  change n≤k at hle
  have hk' : k+1≤n := le_max_right _ _
  omega

/-- Every node in the pruned tree has a Borel marking of measure at
least one half; induction is over the actual well-founded tree. -/
theorem mark_meas_half (C : PrefixCode ℕ Omega) (T : BranchTree finiteIdeal)
    (wf : WellFounded (Down C T)) (s : List ℕ) (hs : Pruned C T s) :
    MeasurableSet (Mark C T wf s) ∧ (1/2 : ℝ≥0∞) ≤ cantorMeasure (Mark C T wf s) := by
  induction s using wf.induction with
  | h s ih =>
    by_cases hstop : s∈C.stop
    · rw [mark_stop hstop]
      exact ⟨omega_meas _,(omega_half _).ge⟩
    · have hmeas m : MeasurableSet (TailMark C T wf s m) := by
        apply MeasurableSet.iUnion
        intro n
        by_cases h : m≤n ∧ Down C T (s++[n]) s
        · simpa [h] using (ih _ h.2 h.2.2.1).1
        · simp [h]
      have hhalf m : (1/2 : ℝ≥0∞) ≤ cantorMeasure (TailMark C T wf s m) := by
        obtain ⟨n,hn,hc⟩ := cofinite_child_tail hs.1 m
        have hdown := (down_iff hs hstop n).mpr hc
        have h : m≤n ∧ Down C T (s++[n]) s := ⟨hn,hdown⟩
        refine (ih _ hdown hdown.2.1).2.trans (measure_mono ?_)
        intro x hx
        exact Set.mem_iUnion.mpr ⟨n,by simpa [h] using hx⟩
      rw [mark_nonstop hstop]
      refine ⟨MeasurableSet.iInter hmeas,?_⟩
      rw [Directed.measure_iInter (fun m => (hmeas m).nullMeasurableSet) (tail_antitone C T wf s).directed_ge
        ⟨0,measure_ne_top cantorMeasure _⟩]
      exact le_iInf hhalf

theorem tail_point {C : PrefixCode ℕ Omega} {T : BranchTree finiteIdeal}
    {wf : WellFounded (Down C T)} {s : List ℕ} {x : Cantor}
    (hstop : s∉C.stop) (hx : x∈Mark C T wf s) (m : ℕ) :
    ∃ n≥m, Down C T (s++[n]) s ∧ x∈Mark C T wf (s++[n]) := by
  rw [mark_nonstop hstop] at hx
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx m)
  by_cases h : m≤n ∧ Down C T (s++[n]) s
  · exact ⟨n,h.1,h.2,by simpa [h] using hn⟩
  · simp [h] at hn

/-- Every other cofinite response containing a marked node reaches a
genuine stopping prefix whose output contains the same fixed point. -/
theorem mark_hits_stop (C : PrefixCode ℕ Omega) (T T' : BranchTree finiteIdeal)
    (wf : WellFounded (Down C T)) (s : List ℕ) (hs : Pruned C T s)
    (hs' : s∈T'.nodes) {x : Cantor} (hx : x∈Mark C T wf s) :
    ∃ d, d∈T'.nodes ∧ d∈C.stop ∧ x∈C.out d := by
  induction s using wf.induction with
  | h s ih =>
    by_cases hstop : s∈C.stop
    · exact ⟨s,hs',hstop,by rwa [mark_stop hstop] at hx⟩
    · have hfin : {n | s++[n]∉T'.nodes}.Finite := T'.branching s hs'
      obtain ⟨k,hk⟩ := hfin.bddAbove
      obtain ⟨n,hn,hd,hxn⟩ := tail_point hstop hx (k+1)
      have hchild : s++[n]∈T'.nodes := by
        by_contra hc
        have hh := hk hc
        change n≤k at hh
        omega
      exact ih _ hd hd.2.1 hchild hxn

/-- No actual cofinite-branching reduction can realize the Solecki
ideal, even with arbitrary well-founded stopping heights. -/
theorem solecki_not_game_below_finite : ¬ GameReduce soleckiIdeal finiteIdeal := by
  rintro ⟨C,hC⟩
  obtain ⟨T,hT⟩ := hC univ (big_univ soleckiIdeal)
  have wf := pruned_wf (fun x hx => (hT x hx).imp fun _ h => h.1)
  have hs := pruned_root C T
  have half := (mark_meas_half C T wf [] hs).2
  have hnon : (Mark C T wf []).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty] at half
    exact (not_le_of_gt (show (0 : ℝ≥0∞) < 1/2 from by simp)) half
  obtain ⟨x,hx⟩ := hnon
  let A : Set Omega := {U | x∈U}
  have hA : soleckiIdeal.small A := ⟨{x},fun U hU => ⟨x,Finset.mem_singleton_self _,hU⟩⟩
  obtain ⟨T',hT'⟩ := hC Aᶜ (by simpa [Big] using hA)
  obtain ⟨d,hd',hdstop,hxd⟩ := mark_hits_stop C T T' wf [] hs T'.root hx
  obtain ⟨y,hy,hpref⟩ := tree_extend T' hd'
  obtain ⟨n,hn,hout⟩ := hT' y hy
  have eq : pref y n=d := by
    rcases le_total n d.length with h|h
    · have hp := prefix_mono y h
      rw [hpref] at hp
      exact C.antichain _ hn _ hdstop hp
    · have hp := prefix_mono y h
      rw [hpref] at hp
      exact (C.antichain _ hdstop _ hn hp).symm
  rw [eq] at hout
  exact hout hxd

end KiharaNg

#print axioms KiharaNg.mark_meas_half
#print axioms KiharaNg.solecki_not_game_below_finite
