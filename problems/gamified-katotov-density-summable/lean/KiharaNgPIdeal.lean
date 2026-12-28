import KiharaNgStopTree

namespace KiharaNg
open Set Classical

/-- Usual P-ideal condition on the countable base. -/
def IsPIdeal (I : IdealOn ℕ) : Prop :=
  ∀ H : ℕ → Set ℕ, (∀ n, I.small (H n)) → ∃ A, I.small A ∧ ∀ n, (H n \ A).Finite

theorem positive_meets_big {J : IdealOn ℕ} {A B : Set ℕ}
    (ha : ¬ J.small A) (hb : Big J B) : (A ∩ B).Nonempty := by
  by_contra h
  apply ha
  apply J.mono _ hb
  intro a hA hB
  exact h ⟨a,hA,hB⟩

/-- A positive preimage in the iterated leaf ideal on the actual stopping
    tree: the recursion is along arbitrary well-founded height. -/
noncomputable def Hit {J : IdealOn ℕ} (C : PrefixCode ℕ ℕ) (T : BranchTree J)
    (wf : WellFounded (Down C T)) (A : Set ℕ) : List ℕ → Prop :=
  wf.fix fun s rec => if s∈C.stop then C.out s∈A
    else ¬ J.small {n | ∃ h : Down C T (s++[n]) s, rec (s++[n]) h}

theorem hit_stop {J : IdealOn ℕ} {C : PrefixCode ℕ ℕ} {T : BranchTree J}
    {wf : WellFounded (Down C T)} {A : Set ℕ} {s : List ℕ} (hs : s∈C.stop) :
    Hit C T wf A s ↔ C.out s∈A := by
  unfold Hit
  rw [WellFounded.fix_eq,ite_eq_left hs]

theorem hit_nonstop {J : IdealOn ℕ} {C : PrefixCode ℕ ℕ} {T : BranchTree J}
    {wf : WellFounded (Down C T)} {A : Set ℕ} {s : List ℕ} (hs : s∉C.stop) :
    Hit C T wf A s ↔ ¬ J.small {n | Down C T (s++[n]) s ∧ Hit C T wf A (s++[n])} := by
  unfold Hit
  rw [WellFounded.fix_eq,ite_eq_right hs]
  simp only [exists_prop]

theorem hit_mono {J : IdealOn ℕ} {C : PrefixCode ℕ ℕ} {T : BranchTree J}
    {wf : WellFounded (Down C T)} {A B : Set ℕ} (hAB : A⊆B) (s : List ℕ) :
    Hit C T wf A s → Hit C T wf B s := by
  induction s using wf.induction with
  | h s ih =>
    by_cases hs : s∈C.stop
    · rw [hit_stop hs,hit_stop hs]
      exact fun h => hAB h
    · rw [hit_nonstop hs,hit_nonstop hs]
      intro h hB
      apply h (J.mono ?_ hB)
      intro n hn
      exact ⟨hn.1,ih _ hn.1 hn.2⟩

theorem hit_union {J : IdealOn ℕ} {C : PrefixCode ℕ ℕ} {T : BranchTree J}
    {wf : WellFounded (Down C T)} {A B : Set ℕ} (s : List ℕ) :
    Hit C T wf (A∪B) s ↔ Hit C T wf A s ∨ Hit C T wf B s := by
  induction s using wf.induction with
  | h s ih =>
    by_cases hs : s∈C.stop
    · rw [hit_stop hs,hit_stop hs,hit_stop hs]
      rfl
    · rw [hit_nonstop hs,hit_nonstop hs,hit_nonstop hs]
      have eq : {n | Down C T (s++[n]) s ∧ Hit C T wf (A∪B) (s++[n])} =
          {n | Down C T (s++[n]) s ∧ Hit C T wf A (s++[n])} ∪
          {n | Down C T (s++[n]) s ∧ Hit C T wf B (s++[n])} := by
        ext n
        simp only [mem_ofPred_eq,mem_union]
        constructor
        · rintro ⟨hd,h⟩
          rcases (ih _ hd).mp h with h|h
          · exact Or.inl ⟨hd,h⟩
          · exact Or.inr ⟨hd,h⟩
        · rintro (⟨hd,h⟩|⟨hd,h⟩)
          · exact ⟨hd,(ih _ hd).mpr (Or.inl h)⟩
          · exact ⟨hd,(ih _ hd).mpr (Or.inr h)⟩
      rw [eq]
      by_cases ha : J.small {n | Down C T (s++[n]) s ∧ Hit C T wf A (s++[n])}
      · by_cases hb : J.small {n | Down C T (s++[n]) s ∧ Hit C T wf B (s++[n])}
        · simp [ha,hb,J.union ha hb]
        · simp [ha,hb,show ¬ J.small (_ ∪ _) from fun h => hb (J.mono subset_union_right h)]
      · simp [ha,show ¬ J.small (_ ∪ _) from fun h => ha (J.mono subset_union_left h)]

theorem hit_empty {J : IdealOn ℕ} {C : PrefixCode ℕ ℕ} {T : BranchTree J}
    {wf : WellFounded (Down C T)} (s : List ℕ) : ¬ Hit C T wf ∅ s := by
  induction s using wf.induction with
  | h s ih =>
    by_cases hs : s∈C.stop
    · simp [hit_stop hs]
    · rw [hit_nonstop hs,not_not]
      apply J.mono _ (J.finite (Set.finite_empty : (∅ : Set ℕ).Finite))
      rintro n ⟨hd,h⟩
      exact (ih _ hd h).elim

theorem finite_not_hit {J : IdealOn ℕ} {C : PrefixCode ℕ ℕ} {T : BranchTree J}
    {wf : WellFounded (Down C T)} (s : List ℕ) (hn : ∀ m : ℕ, ¬ Hit C T wf {m} s)
    {A : Set ℕ} (hA : A.Finite) : ¬ Hit C T wf A s := by
  induction A,hA using Set.Finite.induction_on with
  | empty => exact hit_empty s
  | @insert a A ha hA ih =>
    rw [← singleton_union,hit_union]
    exact not_or.mpr ⟨hn a,ih⟩

theorem hit_diff_finite {J : IdealOn ℕ} {C : PrefixCode ℕ ℕ} {T : BranchTree J}
    {wf : WellFounded (Down C T)} (s : List ℕ) (hn : ∀ m : ℕ, ¬ Hit C T wf {m} s)
    {A B : Set ℕ} (hA : Hit C T wf A s) (hf : (A\B).Finite) : Hit C T wf B s := by
  by_contra hB
  have hbig := hit_mono (B:=B∪(A\B)) (A:=A) (by intro a ha; by_cases hh : a∈B <;> simp_all) s hA
  exact (hit_union s).mp hbig |>.elim hB (finite_not_hit s hn hf)

theorem hit_all {I J : IdealOn ℕ} (hP : IsPIdeal I) (hk : ¬ Katetov I J)
    (C : PrefixCode ℕ ℕ) (T : BranchTree J) (wf : WellFounded (Down C T))
    (s : List ℕ) (hs : Pruned C T s) : ∃ A, I.small A ∧ Hit C T wf A s := by
  classical
  induction s using wf.induction with
  | h s ih =>
    by_cases hstop : s∈C.stop
    · exact ⟨{C.out s},I.finite (by simp), (hit_stop hstop).mpr (by simp)⟩
    · let At : Set ℕ := {n | Down C T (s++[n]) s ∧ ∃ m, Hit C T wf {m} (s++[n])}
      by_cases hat : Big J At
      · let g : ℕ→ℕ := fun n => if h : n∈At then h.2.choose else 0
        have hfail : ∃ A, I.small A ∧ ¬ J.small (g ⁻¹' A) := by
          by_contra h
          apply hk
          refine ⟨g,fun A hA => ?_⟩
          by_contra hh
          exact h ⟨A,hA,hh⟩
        obtain ⟨A,hA,hpre⟩ := hfail
        refine ⟨A,hA,(hit_nonstop hstop).mpr ?_⟩
        intro hh
        apply hpre (J.mono ?_ (J.union hh hat))
        intro n hn
        by_cases ha : n∈At
        · left
          refine ⟨ha.1,hit_mono (A:={g n}) ?_ _ ?_⟩
          · simpa [Set.singleton_subset_iff] using hn
          · simpa [g,ha] using ha.2.choose_spec
        · exact Or.inr ha
      · let D : Set ℕ := {n | Down C T (s++[n]) s ∧ n∉At}
        have hbig : Big J {n | Down C T (s++[n]) s} := by
          convert T.branching s hs.1 using 1
          ext n
          exact down_iff hs hstop n
        have hD : ¬ J.small D := by
          intro hd
          apply hat (J.mono ?_ (J.union hd hbig))
          intro n hn
          by_cases hd : Down C T (s++[n]) s
          · exact Or.inl ⟨hd,hn⟩
          · exact Or.inr hd
        have hchoose : ∀ n, ∃ A, I.small A ∧ (n∈D → Hit C T wf A (s++[n])) := by
          intro n
          by_cases hd : n∈D
          · obtain ⟨A,hA,hHit⟩ := ih _ hd.1 hd.1.2.1
            exact ⟨A,hA,fun _ => hHit⟩
          · exact ⟨∅,I.finite (by simp),fun h => (hd h).elim⟩
        choose H hH hHit using hchoose
        obtain ⟨A,hA,hfin⟩ := hP H hH
        refine ⟨A,hA,(hit_nonstop hstop).mpr ?_⟩
        intro hh
        apply hD (J.mono ?_ hh)
        intro n hn
        refine ⟨hn.1,hit_diff_finite _ ?_ (hHit n hn) (hfin n)⟩
        intro m hm
        exact hn.2 ⟨hn.1,m,hm⟩

theorem hit_meets_any_tree {J : IdealOn ℕ} (C : PrefixCode ℕ ℕ) (T T' : BranchTree J)
    (wf : WellFounded (Down C T)) (s : List ℕ) (hs' : s∈T'.nodes)
    {A : Set ℕ} (hHit : Hit C T wf A s) :
    ∃ d, d∈T'.nodes ∧ d∈C.stop ∧ C.out d∈A := by
  induction s using wf.induction with
  | h s ih =>
    by_cases hstop : s∈C.stop
    · exact ⟨s,hs',hstop,(hit_stop hstop).mp hHit⟩
    · obtain ⟨n,hn,hn'⟩ := positive_meets_big ((hit_nonstop hstop).mp hHit) (T'.branching s hs')
      exact ih _ hn.1 hn' hn.2

/-- P-ideal collapse: the genuine arbitrary-height gamified reduction neither
    assumes a finite stopping bound nor changes the target ideal. -/
theorem pIdeal_collapse {I J : IdealOn ℕ} (hP : IsPIdeal I) : GameReduce I J ↔ Katetov I J := by
  refine ⟨?_,katetov_game⟩
  intro hg
  by_contra hk
  obtain ⟨C,hC⟩ := hg
  obtain ⟨T,hT⟩ := hC univ (big_univ I)
  have wf := pruned_wf (fun x hx => (hT x hx).imp fun _ h => h.1)
  obtain ⟨A,hA,hHit⟩ := hit_all hP hk C T wf [] (pruned_root C T)
  obtain ⟨T',hT'⟩ := hC Aᶜ (by simpa [Big] using hA)
  obtain ⟨d,hd',hdstop,hdA⟩ := hit_meets_any_tree C T T' wf [] T'.root hHit
  obtain ⟨x,hx,hpref⟩ := tree_extend T' hd'
  obtain ⟨n,hn,hout⟩ := hT' x hx
  have eq : pref x n=d := by
    rcases le_total n d.length with h|h
    · have hp := prefix_mono x h
      rw [hpref] at hp
      exact C.antichain _ hn _ hdstop hp
    · have hp := prefix_mono x h
      rw [hpref] at hp
      exact (C.antichain _ hdstop _ hn hp).symm
  rw [eq] at hout
  exact hout hdA

end KiharaNg

#print axioms KiharaNg.pIdeal_collapse
