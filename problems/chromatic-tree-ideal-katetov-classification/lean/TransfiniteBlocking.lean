import IdealDerivative

namespace IdealHierarchy

-- The derivative need not preserve prefix closure, but it preserves
-- this weaker property: a positive immediate-successor set forces the
-- parent to be present. This is enough for blocking at all iterates.
def Regular {X : Type} (J : Ideal X) (T : Tree X) : Prop :=
  ∀ s, ¬ J.small (Succ T s) → T s

theorem prefix_regular {X : Type} {J : Ideal X} {T : Tree X} (hT : PrefixClosed T) :
    Regular J T := by
  intro s hs
  obtain ⟨a,ha⟩ := positive_nonempty J hs
  exact hT s [a] ha

theorem derivative_regular {X : Type} {J : Ideal X} {T : Tree X} (hT : Regular J T) :
    Regular J (Derivative J T) := by
  intro s hs
  have h : ¬ J.small (Succ T s) := fun hh =>
    hs (J.down hh (fun a ha => ha.1))
  exact ⟨hT s h,h⟩

theorem iterate_regular {X I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    {J : Ideal X} {S : Tree X} (hS : Regular J S) :
    ∀ i, Regular J (Iterate wf J S i) := by
  intro i
  induction i using wf.induction with
  | h i ih =>
    intro s hs
    have hb : ¬ J.small (Succ S s) := fun hh => hs (J.down hh
      (fun a ha => (iterate_eq wf J S i _).mp ha |>.1))
    refine (iterate_eq wf J S i s).mpr ⟨hS s hb,fun j hj => ?_⟩
    apply derivative_regular (ih j hj)
    intro hh
    exact hs (J.down hh (fun a ha => ((iterate_eq wf J S i _).mp ha).2 j hj))

theorem block_derivative_double {X : Type} {J : Ideal X} {T : Tree X}
    (hT : Regular J T) :
    Derivative (Fubini J J) (Block T) = Block (Derivative J (Derivative J T)) := by
  classical
  funext p
  apply propext
  let s := Flatten p
  have he : ∀ a b, Flatten (p ++ [(a,b)]) = s ++ [a] ++ [b] := by
    intro a b
    simp [flatten_append,Flatten,s,List.append_assoc]
  have hsucc : ∀ a, ¬ J.small (fun b => Block T (p ++ [(a,b)])) ↔
    Derivative J T (s ++ [a]) := by
    intro a
    have h : (fun b => Block T (p ++ [(a,b)])) = Succ T (s ++ [a]) := by
      funext b
      exact congrArg T (he a b)
    rw [h]
    exact ⟨fun h => ⟨hT _ h,h⟩,fun h => h.2⟩
  have hpred : (fun a => ¬ J.small (fun b => Block T (p ++ [(a,b)]))) =
      Succ (Derivative J T) s := by
    funext a; exact propext (hsucc a)
  have hblock : Derivative (Fubini J J) (Block T) p ↔
      T s ∧ ¬ J.small (Succ (Derivative J T) s) := by
    change (T s ∧ ¬ J.small (fun a => ¬ J.small (fun b => Block T (p ++ [(a,b)])))) ↔ _
    rw [hpred]
  rw [hblock]
  exact ⟨fun h => ⟨derivative_regular hT s h.2,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

def DoubleOrder {I : Type} (lt : I → I → Prop) :=
  Prod.Lex lt (fun a b : Fin 2 => a < b)

theorem double_wf {I : Type} {lt : I → I → Prop} (wf : WellFounded lt) :
    WellFounded (DoubleOrder lt) :=
  ⟨fun p => Prod.lexAccessible (wf.apply p.1)
    (fun b : Fin 2 => (InvImage.wf Fin.val Nat.lt_wfRel.wf).apply b) p.2⟩

theorem double_pred_zero {I : Type} {lt : I → I → Prop} {a b : I} {j : Fin 2} :
    DoubleOrder lt (b,j) (a,0) → lt b a := by
  intro h
  cases h with
  | left _ _ h => exact h
  | right _ h => exact False.elim (Fin.not_lt_zero _ h)

theorem double_pred_one {I : Type} {lt : I → I → Prop} {a b : I} {j : Fin 2} :
    DoubleOrder lt (b,j) (a,1) → lt b a ∨ (b = a ∧ j = 0) := by
  intro h
  cases h with
  | left _ _ h => exact Or.inl h
  | right _ h =>
    have hh : j.val < 1 := h
    exact Or.inr ⟨rfl,Fin.ext (by rw [Fin.val_zero]; omega)⟩

theorem double_one {X I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    (J : Ideal X) (S : Tree X) (a : I) :
    Iterate (double_wf wf) J S (a,1) =
      Derivative J (Iterate (double_wf wf) J S (a,0)) := by
  funext s
  apply propext
  constructor
  · intro h
    exact ((iterate_eq (double_wf wf) J S (a,1) s).mp h).2 (a,0)
      (Prod.Lex.right a (by decide))
  · intro h
    have hzero := (iterate_eq (double_wf wf) J S (a,0) s).mp h.1
    refine (iterate_eq (double_wf wf) J S (a,1) s).mpr ⟨hzero.1,fun q hq => ?_⟩
    rcases double_pred_one hq with he | ⟨ha,hb⟩
    · exact hzero.2 q (Prod.Lex.left q.2 0 he)
    · obtain ⟨b,j⟩ := q
      change b = a at ha
      change j = 0 at hb
      subst b; subst j
      exact h

theorem double_zero_eq {X I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    (J : Ideal X) (S : Tree X) (a : I) (s : List X) :
    Iterate (double_wf wf) J S (a,0) s ↔ S s ∧
      ∀ b, lt b a → Derivative J (Derivative J (Iterate (double_wf wf) J S (b,0))) s := by
  constructor
  · intro h
    have hh := (iterate_eq (double_wf wf) J S (a,0) s).mp h
    refine ⟨hh.1,fun b hb => ?_⟩
    rw [← double_one wf J S b]
    exact hh.2 (b,1) (Prod.Lex.left 1 0 hb)
  · rintro ⟨hs,h⟩
    refine (iterate_eq (double_wf wf) J S (a,0) s).mpr ⟨hs,fun q hq => ?_⟩
    obtain ⟨b,j⟩ := q
    have hb := double_pred_zero hq
    have hh := h b hb
    have hj : j = 0 ∨ j = 1 := by
      by_cases h0 : j.val = 0
      · exact Or.inl (Fin.ext h0)
      · have h1 : j.val = 1 := by have := j.isLt; omega
        exact Or.inr (Fin.ext h1)
    rcases hj with rfl | rfl
    · exact hh.1
    · rw [double_one wf J S b]
      exact hh

-- The actual ordinal multiplication rule, expressed on the well-founded
-- lexicographic order I × 2 (order type 2 * alpha at stage (alpha,0)).
theorem transfinite_blocking {X I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    {J : Ideal X} {S : Tree X} (hS : Regular J S) :
    ∀ a, Iterate wf (Fubini J J) (Block S) a =
      Block (Iterate (double_wf wf) J S (a,0)) := by
  intro a
  induction a using wf.induction with
  | h a ih =>
    funext p
    apply propext
    rw [iterate_eq]
    change (S (Flatten p) ∧ ∀ b, lt b a → Derivative (Fubini J J)
      (Iterate wf (Fubini J J) (Block S) b) p) ↔
      Iterate (double_wf wf) J S (a,0) (Flatten p)
    rw [double_zero_eq wf J S a (Flatten p)]
    have he : ∀ b, lt b a →
        Derivative (Fubini J J) (Iterate wf (Fubini J J) (Block S) b) =
          Block (Derivative J (Derivative J (Iterate (double_wf wf) J S (b,0)))) := by
      intro b hb
      rw [ih b hb]
      exact block_derivative_double (iterate_regular (double_wf wf) hS _)
    exact ⟨fun h => ⟨h.1,fun b hb => by have hh := h.2 b hb; rw [he b hb] at hh; exact hh⟩,
      fun h => ⟨h.1,fun b hb => by rw [he b hb]; exact h.2 b hb⟩⟩

theorem core_survives {X I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    (J : Ideal X) (S : Tree X) : ∀ i, Sub (Core J S) (Iterate wf J S i) := by
  intro i
  induction i using wf.induction with
  | h i ih =>
    intro s hs
    refine (iterate_eq wf J S i s).mpr ⟨core_subset J S s hs,fun j hj => ?_⟩
    exact derivative_mono J (ih j hj) s (core_postfixed J S s hs)

-- Hartogs stabilization: if the stage order cannot inject into the node
-- set, some stage is stationary.  This is the only cardinal input needed.
theorem core_stationary {X I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    (hlinear : ∀ a b : I, lt a b ∨ a = b ∨ lt b a)
    (hcard : ¬ ∃ f : I → List X, Chromatic.Injective f)
    (J : Ideal X) (S : Tree X) :
    ∃ i, Iterate wf J S i = Core J S := by
  classical
  have hex : ∃ i, Iterate wf J S i = Derivative J (Iterate wf J S i) := by
    apply Classical.byContradiction
    intro hn
    have hnode : ∀ i, ∃ s, Iterate wf J S i s ∧ ¬ Derivative J (Iterate wf J S i) s := by
      intro i
      apply Classical.byContradiction
      intro hh
      apply hn
      refine ⟨i,funext fun s => propext ⟨fun hs => ?_,fun h => h.1⟩⟩
      exact Classical.byContradiction (fun h => hh ⟨s,hs,h⟩)
    let f := fun i => Classical.choose (hnode i)
    have hf : ∀ i, Iterate wf J S i (f i) ∧ ¬ Derivative J (Iterate wf J S i) (f i) := fun i => Classical.choose_spec (hnode i)
    apply hcard
    refine ⟨f,fun {i j} he => ?_⟩
    rcases hlinear i j with h | h | h
    · exact False.elim ((hf i).2 (by rw [he]; exact ((iterate_eq wf J S j _).mp (hf j).1).2 i h))
    · exact h
    · exact False.elim ((hf j).2 (by rw [← he]; exact ((iterate_eq wf J S i _).mp (hf i).1).2 j h))
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,funext fun s => propext ⟨fun hs => ?_,core_survives wf J S i s⟩⟩
  exact ⟨Iterate wf J S i,hs,fun t ht => ((iterate_eq wf J S i t).mp ht).1,
    fun t ht => hi ▸ ht⟩

theorem core_iff_all_stages {X I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    (hlinear : ∀ a b : I, lt a b ∨ a = b ∨ lt b a)
    (hcard : ¬ ∃ f : I → List X, Chromatic.Injective f)
    (J : Ideal X) (S : Tree X) (s : List X) :
    Core J S s ↔ ∀ i, Iterate wf J S i s := by
  obtain ⟨i,hi⟩ := core_stationary wf hlinear hcard J S
  exact ⟨fun h i => core_survives wf J S i s h,fun h => hi ▸ h i⟩


theorem iterate_initial {X I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    (J : Ideal X) (S : Tree X) (a : I) (ha : ∀ j, ¬ lt j a) :
    Iterate wf J S a = S := by
  funext s
  exact propext ⟨fun h => ((iterate_eq wf J S a s).mp h).1,
    fun h => (iterate_eq wf J S a s).mpr ⟨h,fun j hj => False.elim (ha j hj)⟩⟩

theorem iterate_successor {X I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    (J : Ideal X) (S : Tree X) {a b : I} (hab : lt a b)
    (hpred : ∀ j, lt j b → j = a ∨ lt j a) :
    Iterate wf J S b = Derivative J (Iterate wf J S a) := by
  funext s
  apply propext
  constructor
  · intro h
    exact ((iterate_eq wf J S b s).mp h).2 a hab
  · intro h
    have ha := (iterate_eq wf J S a s).mp h.1
    refine (iterate_eq wf J S b s).mpr ⟨ha.1,fun j hj => ?_⟩
    rcases hpred j hj with rfl | hj
    · exact h
    · exact ha.2 j hj

theorem iterate_limit {X I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    (J : Ideal X) (S : Tree X) {a : I} (hne : ∃ j, lt j a)
    (hcof : ∀ j, lt j a → ∃ k, lt j k ∧ lt k a) :
    Iterate wf J S a = (fun s => ∀ j, lt j a → Iterate wf J S j s) := by
  funext s
  apply propext
  constructor
  · intro h j hj
    exact (((iterate_eq wf J S a s).mp h).2 j hj).1
  · intro h
    obtain ⟨j,hj⟩ := hne
    refine (iterate_eq wf J S a s).mpr ⟨((iterate_eq wf J S j s).mp (h j hj)).1,fun l hl => ?_⟩
    obtain ⟨k,hlk,hka⟩ := hcof l hl
    exact ((iterate_eq wf J S k s).mp (h k hka)).2 l hlk

#print axioms transfinite_blocking
#print axioms core_iff_all_stages
#print axioms iterate_limit
end IdealHierarchy
