import KiharaNgMass

namespace KiharaNg
open Set Classical
open scoped ENNReal BigOperators

structure MassBlock (w : ℕ→ℝ≥0∞) (k L : ℕ) where
  F : Finset ℕ
  R : ℕ
  r : ℕ
  start_lt : L < R
  spec : ∀ x∈F, L≤x ∧ x<R ∧ x%k=r
  mass_ge : (1 : ℝ≥0∞) ≤ ∑ x∈F, w x

noncomputable def chooseBlock (w : ℕ→ℝ≥0∞) (hw : ∀ n, w n < ⊤) (hdiv : ∑' n,w n=⊤)
    (k L : ℕ) (hk : 0<k) : MassBlock w k L := by
  let h := exists_mass_block hw hdiv k L hk
  exact Classical.choice (show Nonempty (MassBlock w k L) by
    obtain ⟨F,R,r,hR,hF,hM⟩ := h
    exact ⟨⟨F,R,r,hR,hF,hM⟩⟩)

theorem residue_count_le (F : Finset ℕ) (k r N : ℕ) (_hk : 0<k)
    (hf : ∀ x∈F, x%k=r) : countBelow (F : Set ℕ) N ≤ N/k+1 := by
  unfold countBelow
  have hg : ∀ x∈below (F : Set ℕ) N, x/k ∈ Finset.range (N/k+1) := by
    intro x hx
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact Nat.div_le_div_right (mem_below.mp hx).1.le
  have hinj : Set.InjOn (fun x : ℕ => x/k) (below (F : Set ℕ) N : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := hf x (mem_below.mp hx).2
    have hy' := hf y (mem_below.mp hy).2
    have hmodx := Nat.mod_add_div x k
    have hmody := Nat.mod_add_div y k
    change x/k = y/k at hxy
    rw [hx',hxy] at hmodx
    rw [hy'] at hmody
    omega
  simpa using Finset.card_le_card_of_injOn (fun x => x/k) hg hinj

section Recursion
variable (w : ℕ→ℝ≥0∞) (hw : ∀ n, w n < ⊤) (hdiv : ∑' n,w n=⊤)

noncomputable def bound : ℕ→ℕ
  | 0 => 0
  | n+1 => (chooseBlock w hw hdiv (n+1) ((n+1)*(bound n + 1)) (by omega)).R

noncomputable def start (n : ℕ) : ℕ := (n+1)*(bound w hw hdiv n+1)

noncomputable def block (n : ℕ) : MassBlock w (n+1) (start w hw hdiv n) :=
  chooseBlock w hw hdiv (n+1) (start w hw hdiv n) (by omega)

theorem bound_succ (n : ℕ) : bound w hw hdiv (n+1) = (block w hw hdiv n).R := rfl

theorem bound_lt_start (n : ℕ) : bound w hw hdiv n < start w hw hdiv n := by
  have h : bound w hw hdiv n + 1 ≤ (n+1)*(bound w hw hdiv n+1) := by
    exact Nat.le_mul_of_pos_left _ (by omega)
  exact lt_of_lt_of_le (by omega) h

theorem start_gt_index (n : ℕ) : n < start w hw hdiv n := by
  have h : n+1 ≤ (n+1)*(bound w hw hdiv n+1) := Nat.le_mul_of_pos_right _ (by omega)
  exact lt_of_lt_of_le (by omega) h

theorem bound_step (n : ℕ) : bound w hw hdiv n < bound w hw hdiv (n+1) := by
  rw [bound_succ]
  exact (bound_lt_start w hw hdiv n).trans (block w hw hdiv n).start_lt

theorem bound_mono : Monotone (bound w hw hdiv) :=
  monotone_nat_of_le_succ (fun n => (bound_step w hw hdiv n).le)

noncomputable def sparseSet : Set ℕ := ⋃ n, ((block w hw hdiv n).F : Set ℕ)

theorem blocks_disjoint : Pairwise (fun i j => Disjoint ((block w hw hdiv i).F : Set ℕ) ((block w hw hdiv j).F : Set ℕ)) := by
  have hlt : ∀ i j, i<j → Disjoint ((block w hw hdiv i).F : Set ℕ) ((block w hw hdiv j).F : Set ℕ) := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi := (block w hw hdiv i).spec x hxi
    have hj := (block w hw hdiv j).spec x hxj
    have hb := bound_mono w hw hdiv (show i+1≤j by omega)
    rw [bound_succ] at hb
    exact (not_lt_of_ge hj.1) (hi.2.1.trans_le (hb.trans (bound_lt_start w hw hdiv j).le))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact hlt i j h
  · exact (hlt j i h).symm

theorem sparse_mass_top : Mass w (sparseSet w hw hdiv) = ⊤ := by
  unfold sparseSet Mass
  rw [tsum_iUnion_eq_tsum w _ (blocks_disjoint w hw hdiv)]
  have h : ∀ n, (1 : ℝ≥0∞) ≤ ∑' x : ((block w hw hdiv n).F:Set ℕ), w x := by
    intro n
    change 1 ≤ Mass w ((block w hw hdiv n).F : Set ℕ)
    rw [mass_finset]
    exact (block w hw hdiv n).mass_ge
  exact top_unique ((show ∑' _ : ℕ, (1:ℝ≥0∞)=⊤ by simp) ▸ tsum_le_tsum h)

theorem sparse_zero_density : ZeroDensity (sparseSet w hw hdiv) := by
  classical
  intro t
  refine ⟨start w hw hdiv (3*t),fun N hN => ?_⟩
  let m := Nat.findGreatest (fun n => start w hw hdiv n ≤ N) N
  have htN : 3*t≤N := (start_gt_index w hw hdiv _).le.trans hN
  have hm : 3*t≤m := Nat.le_findGreatest htN hN
  have hmN : start w hw hdiv m≤N := Nat.findGreatest_spec (P:=fun n => start w hw hdiv n≤N) htN hN
  let B : Set ℕ := {x | x<bound w hw hdiv m}
  let F : Set ℕ := ((block w hw hdiv m).F : Set ℕ)
  have hsub : below (sparseSet w hw hdiv) N ⊆ below (B∪F) N := by
    intro x hx
    obtain ⟨hxN,hxS⟩ := mem_below.mp hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxS
    have his := (block w hw hdiv i).spec x hi
    have hiN : start w hw hdiv i≤N := his.1.trans hxN.le
    have hi' : i≤N := (start_gt_index w hw hdiv _).le.trans hiN
    have him : i≤m := Nat.le_findGreatest hi' hiN
    apply mem_below.mpr
    refine ⟨hxN,?_⟩
    by_cases he : i=m
    · right
      subst i
      exact hi
    · left
      have hb := bound_mono w hw hdiv (show i+1≤m by omega)
      rw [bound_succ] at hb
      exact his.2.1.trans_le hb
  have hcount1 : countBelow (sparseSet w hw hdiv) N ≤ countBelow (B∪F) N := Finset.card_le_card hsub
  have hcount2 := count_union_le B F N
  have hB : countBelow B N ≤ bound w hw hdiv m := by
    unfold countBelow
    simpa using Finset.card_le_card (show below B N ⊆ Finset.range (bound w hw hdiv m) from fun x hx => Finset.mem_range.mpr (mem_below.mp hx).2)
  have hF : countBelow F N ≤ N/(m+1)+1 := residue_count_le _ _ _ _ (by omega) (fun x hx => ((block w hw hdiv m).spec x hx).2.2)
  have hcount : countBelow (sparseSet w hw hdiv) N ≤ bound w hw hdiv m + (N/(m+1)+1) := by omega
  have hb : (m+1)*bound w hw hdiv m ≤ N := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hmN
  have hmul := Nat.mul_le_mul_left (m+1) hcount
  have hdivide : (m+1)*(N/(m+1)) ≤ N := Nat.mul_div_le N (m+1)
  have hm1 : m+1 ≤ N := (start_gt_index w hw hdiv m).trans_le hmN
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  have hmul' : (m+1)*countBelow (sparseSet w hw hdiv) N ≤ 3*N := by omega
  have hgoal := (Nat.mul_le_mul_right (countBelow (sparseSet w hw hdiv) N) (show 3*t≤m+1 by omega)).trans hmul'
  rw [Nat.mul_assoc,Nat.mul_le_mul_left_iff (by decide : 0<3)] at hgoal
  exact hgoal

end Recursion

/-- Every divergent sequence of nonnegative weights has a divergent
    subseries on a set of asymptotic density zero. -/
theorem sparse_divergent {w : ℕ→ℝ≥0∞} (hdiv : ∑' n,w n=⊤) :
    ∃ A, ZeroDensity A ∧ Mass w A=⊤ := by
  by_cases hex : ∃ n, w n=⊤
  · obtain ⟨n,hn⟩ := hex
    refine ⟨{n},zero_finite (by simp),?_⟩
    unfold Mass
    exact tsum_eq_top_of_eq_top ⟨⟨n,rfl⟩,hn⟩
  · push Not at hex
    have hw : ∀ n, w n < ⊤ := fun n => lt_top_iff_ne_top.mpr (hex n)
    exact ⟨sparseSet w hw hdiv,sparse_zero_density w hw hdiv,sparse_mass_top w hw hdiv⟩

theorem density_not_katetov_summable (w : ℕ→ℝ≥0∞) (hw : ∀ n,w n<⊤) (hdiv : ∑' n,w n=⊤) :
    ¬ Katetov densityIdeal (summableIdeal w hw hdiv) := by
  rintro ⟨g,hg⟩
  obtain ⟨A,hA,hMass⟩ := sparse_divergent (mass_preimages_top w g hdiv)
  rw [mass_pushforward] at hMass
  have h := hg A hA
  change Mass w (g ⁻¹' A) < ⊤ at h
  exact (lt_irrefl _) (hMass ▸ h)

end KiharaNg

#print axioms KiharaNg.density_not_katetov_summable
