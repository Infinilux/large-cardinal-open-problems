import CanonicalInduction

namespace Chromatic

def TupleLattice {d : Nat} (s : Nat → Nat → (Fin d → Nat)) (r t : Fin d) : Prop :=
  (∀ i k j l, i ≠ k → FinFirstDiff (s i j) (s k l) r) ∧
  (∀ i j l, j ≠ l → FinFirstDiff (s i j) (s i l) t)

-- Every two-level lattice in the original source grid has positive image
-- in its source ideal, so a reduction cannot map it to a homogeneous set.
def NoMonoAll {C : Type} (u : Nat → C) {d : Nat} (F : Branch → Branch)
    (T : MarkedTree Branch d) : Prop :=
  ∀ r t, r < t → ∀ s : Nat → Nat → (Fin d → Nat), TupleLattice s r t →
    ∀ c, ¬ MonoColor u (fun z => ∃ i j, F (T.erase.eval (s i j)) = z) c

theorem noMonoAll_prune {C : Type} {u : Nat → C} {d : Nat}
    {F : Branch → Branch} {T U : MarkedTree Branch d}
    (h : NoMonoAll u F T) (hp : MarkedPrunes T U) :
    NoMonoAll u F U := by
  obtain ⟨E,hE,hsep⟩ := hp.erase_prunes.embed
  intro r t hrt s hs c hc
  apply h r t hrt (fun i j => E (s i j))
    ⟨fun i k j l hne => hsep _ _ _ (hs.1 i k j l hne),
      fun i j l hne => hsep _ _ _ (hs.2 i j l hne)⟩ c
  intro x y hx hy n hn
  exact hc x y (by obtain ⟨i,j,h⟩ := hx; exact ⟨i,j,by rw [← hE]; exact h⟩)
    (by obtain ⟨i,j,h⟩ := hy; exact ⟨i,j,by rw [← hE]; exact h⟩) n hn

theorem noMonoAll_child {C : Type} {u : Nat → C} {d : Nat}
    {F : Branch → Branch} {T : MarkedTree Branch (d+1)}
    (h : NoMonoAll u F T) (a : Nat) :
    NoMonoAll u F (T.child a) := by
  intro r t hrt s hs c hc
  apply h r.succ t.succ (Fin.succ_lt_succ_iff.mpr hrt)
    (fun i j => Fin.cases a (s i j))
    ⟨fun i k j l hne => firstDiff_cons (hs.1 i k j l hne),
      fun i j l hne => firstDiff_cons (hs.2 i j l hne)⟩ c
  intro x y hx hy n hn
  exact hc x y (by obtain ⟨i,j,h⟩ := hx; exact ⟨i,j,by rw [← eval_child]; exact h⟩)
    (by obtain ⟨i,j,h⟩ := hy; exact ⟨i,j,by rw [← eval_child]; exact h⟩) n hn

theorem noMonoAll_top {C : Type} {u : Nat → C} {d : Nat} {F : Branch → Branch}
    {p : Marker} {T : Nat → MarkedTree Branch (d+1)}
    (h : NoMonoAll u F (.node p T)) : NoMonoLattice u F T := by
  intro a ha b hb x c hc
  apply h 0 1 (by rw [Fin.lt_def,Fin.val_zero]; change 0 < 1; decide) (fun i j => tupleAt (a i) (b i j) (x i j))
    ⟨fun i k j l hh => tupleAt_outer (fun he => hh (ha he)),
      fun i j l hh => tupleAt_inner (fun he => hh (hb i he))⟩ c
  intro z w hz hw n hn
  have ev : ∀ i j, (MarkedTree.node p T).erase.eval (tupleAt (a i) (b i j) (x i j)) =
      ((T (a i)).child (b i j)).erase.eval (x i j) := by
    intro i j
    change (T (a i)).erase.eval (Fin.cases (b i j) (x i j)) = _
    exact eval_child _ _ _
  exact hc z w (by obtain ⟨i,j,h⟩ := hz; exact ⟨i,j,by rw [← ev]; exact h⟩)
    (by obtain ⟨i,j,h⟩ := hw; exact ⟨i,j,by rw [← ev]; exact h⟩) n hn

theorem all_split_canonize {k : Nat} {u : Nat → Fin k}
    {F : Branch → Branch} (d : Nat) (T : MarkedTree Branch (d+1)) (hT : T.Good F)
    (hobs : NoMonoAll u F T) (hbase : d = 0 → ∀ b, ¬ ConstantSamples F T b) :
    ∃ U : MarkedTree Branch (d+1), MarkedPrunes T U ∧
      ∃ colors : Fin (d+1) → Fin k, Canonized u F U.erase.eval colors := by
  induction d with
  | zero =>
    obtain ⟨U,hU,t,_,hc,_⟩ := height_one_canonized (u := u) T hT (hbase rfl)
    exact ⟨U,hU,fun i => u (t i),hc⟩
  | succ d ih =>
    cases T with
    | node p T =>
      obtain ⟨a,ha,U,hU,hcross⟩ := cross_separation hT (noMonoAll_top hobs)
      let W : MarkedTree Branch (d+2) := .node p U
      have hW : MarkedPrunes (.node p T) W := .node a ha hU
      have hobsW := noMonoAll_prune hobs hW
      obtain ⟨N,hN⟩ := not_unbounded_bound
        (no_constant_samples_after_cross (noMonoAll_top hobsW) hcross)
      let A := fun i => N+i
      have hA : Increasing A := fun i j h => Nat.add_lt_add_left h N
      have hchild : ∀ i, ∃ V : MarkedTree Branch (d+1), MarkedPrunes (U (A i)) V ∧
          ∃ colors : Fin (d+1) → Fin k, Canonized u F V.erase.eval colors := by
        intro i
        exact ih (U (A i)) ((hU (A i)).good (hT.1 _)) (noMonoAll_child hobsW (A i))
          (fun _ b h => hN (A i) (Nat.le_add_right N i) ⟨b,h⟩)
      let V := fun i => Classical.choose (hchild i)
      have hV := fun i => Classical.choose_spec (hchild i)
      let col := fun i => Classical.choose (hV i).2
      have hc := fun i => Classical.choose_spec (hV i).2
      obtain ⟨colors,hcols⟩ := unbounded_list_color (functionList k (d+1)) col
        (fun i => mem_functionList k (d+1) (col i))
      obtain ⟨f,hf,hfm⟩ := unbounded_enumeration hcols
      let Z := fun i => V (f i)
      let Ztree : MarkedTree Branch (d+2) := .node p Z
      have hZ : MarkedPrunes W Ztree :=
        .node (fun i => A (f i)) (fun i j h => hA _ _ (hf i j h)) (fun i => (hV (f i)).1)
      obtain ⟨c,depth,hcross'⟩ := uniform_cross_prune hcross
        (fun i j h => hA _ _ (hf i j h)) (fun i => (hV (f i)).1)
      have hcanon : ∀ i, Canonized u F (Z i).erase.eval colors := by
        intro i
        have h := hc (f i)
        change Canonized u F (Z i).erase.eval (col (f i)) at h
        rw [hfm i] at h
        exact h
      exact ⟨Ztree,hW.trans hZ,Fin.cases c colors,join_canonized hcross' hcanon⟩

theorem all_split_colors_injective {C : Type} {u : Nat → C} {d : Nat}
    {F : Branch → Branch} {T : MarkedTree Branch d} (hobs : NoMonoAll u F T)
    {colors : Fin d → C} (hc : Canonized u F T.erase.eval colors) :
    Injective colors := by
  have bad : ∀ i j, i < j → colors i = colors j → False := by
    intro i j hij he
    apply hobs i j hij (fun a b => twoCoords i j a b)
      ⟨fun _a _c _b _e h => twoCoords_outer hij h,
        fun _a _b _e h => twoCoords_inner hij h⟩ (colors i)
    intro x y hx hy n hd
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,e,rfl⟩ := hy
    by_cases hac : a = c
    · subst c
      by_cases hbe : b = e
      · subst e; exact False.elim (hd.1 rfl)
      · obtain ⟨m,hm,hmc⟩ := hc _ _ j (twoCoords_inner hij hbe)
        rw [firstDiff_unique hd hm,hmc,he]
    · obtain ⟨m,hm,hmc⟩ := hc _ _ i (twoCoords_outer hij hac)
      rw [firstDiff_unique hd hm,hmc]
  intro i j h
  rcases Nat.lt_trichotomy i.val j.val with hh | hh | hh
  · exact False.elim (bad i j hh h)
  · exact Fin.ext hh
  · exact False.elim (bad j i hh h.symm)

#print axioms all_split_canonize
#print axioms all_split_colors_injective
end Chromatic
