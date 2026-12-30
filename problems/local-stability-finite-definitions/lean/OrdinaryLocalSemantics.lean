import OrdinalStableFiniteDefinitions

/-!
Marker-free ordinary-point reduct and elementarity, reusing the actual
finite rank games. Problem (1) uses the transposed local predicate;
the first variable is a named clopen, the second an ordinary point.
-/
namespace LocalStability
open Set Function Filter
open scoped Topology
noncomputable section

abbrev Points (full : Bool) := {p : K // Legal full (ordinary p)}

def nthPoint (n : ℕ) : K := child topPoint 0 n (by simp)

lemma nthPoint_ne (n : ℕ) : nthPoint n ≠ topPoint := by
  intro h
  have he := congrArg rk h
  simp only [nthPoint,rk_top] at he
  exact WithTop.coe_ne_top he

def point0 (full : Bool) : Points full := ⟨nthPoint 0,Or.inr (fun h => nthPoint_ne 0 (Sum.inl.inj h))⟩
instance (full : Bool) : Nonempty (Points full) := ⟨point0 full⟩

@[reducible] def pureModel (full : Bool) : RVModel where
  X := Points full
  Y := Column
  xNonempty := inferInstance
  yNonempty := inferInstance
  P a c := sign (bit (ordinary a.val) c)
  I c d := sign (by classical exact decide (c=d))
  B c a := sign (bit (ordinary a.val) c)
  pBound _ _ := sign_bounds _
  iBound _ _ := sign_bounds _
  bBound _ _ := sign_bounds _

abbrev Base := pureModel false
abbrev Extension := pureModel true

@[simp] lemma pure_U (full : Bool) (b : Column) : Uval (pureModel full) b=1 :=
  U_model full b

@[simp] lemma pure_W (full : Bool) (a : Points full) : Wval (pureModel full) a=1 := by
  change Wval (model full) ⟨ordinary a.val,a.property⟩=1
  exact W_model full _

lemma point_step {I J : Type} [Fintype I] [Fintype J] {l r : Bool} {s : ℕ}
    {p : Position I J} (h : Good (s+1) p) (hleg : PosLegal l r p)
    (a : K) (ha : Legal l (ordinary a)) :
    ∃ (b : K) (m : Move l r s p), Legal r (ordinary b) ∧
      RowMatch m.q (ordinary a) (ordinary b) := by
  obtain ⟨b,m,hb,hm⟩ := row_step h hleg (ordinary a) ha
  cases b with
  | inl b => exact ⟨b,m,hb,hm⟩
  | inr b => cases hm

lemma point_step_back {I J : Type} [Fintype I] [Fintype J] {l r : Bool} {s : ℕ}
    {p : Position I J} (h : Good (s+1) p) (hleg : PosLegal l r p)
    (b : K) (hb : Legal r (ordinary b)) :
    ∃ (a : K) (m : Move l r s p), Legal l (ordinary a) ∧
      RowMatch m.q (ordinary a) (ordinary b) := by
  obtain ⟨a,m,ha,hm⟩ := row_step_back h hleg (ordinary b) hb
  cases a with
  | inl a => exact ⟨a,m,ha,hm⟩
  | inr a => cases hm

theorem pure_eval_game (f : Form) :
    ∀ {I J : Type} [Fintype I] [Fintype J] {l r : Bool} (p : Position I J),
    Good f.depth p → PosLegal l r p →
    ∀ (u : ℕ→Points l) (u' : ℕ→Points r) (v v' : ℕ→Column),
      (∀ i∈f.xVars, RowMatch p (ordinary (u i).val) (ordinary (u' i).val)) →
      (∀ j∈f.yVars, ColMatch p (v j) (v' j)) →
      (∀ c∈f.names, ColMatch p c c) →
      eval (pureModel l) u v f=eval (pureModel r) u' v' f := by
  classical
  induction f with
  | one => intros; rfl
  | P i j =>
    intro I J _ _ l r p hg hl u u' v v' hx hy hn
    exact congrArg sign (bit_match hg (hx i (by simp [Form.xVars])) (hy j (by simp [Form.yVars])))
  | I c j =>
    intro I J _ _ l r p hg hl u u' v v' hx hy hn
    exact congrArg sign (decide_eq_decide.mpr (I_match hg (hn c (by simp [Form.names]))
      (hy j (by simp [Form.yVars]))))
  | B c i =>
    intro I J _ _ l r p hg hl u u' v v' hx hy hn
    exact congrArg sign (bit_match hg (hx i (by simp [Form.xVars])) (hn c (by simp [Form.names])))
  | U j => intros; simp [eval]
  | W i => intros; simp [eval]
  | scale q f ih =>
    intro I J _ _ l r p hg hl u u' v v' hx hy hn
    simp only [eval,ih p hg hl u u' v v' hx hy hn]
  | add f g ihf ihg
  | max f g ihf ihg
  | min f g ihf ihg =>
    intro I J _ _ l r p hg hl u u' v v' hx hy hn
    have hf := ihf p (hg.mono (Nat.le_max_left _ _)) hl u u' v v'
      (fun i hi => hx i (Finset.mem_union_left _ hi))
      (fun i hi => hy i (Finset.mem_union_left _ hi))
      (fun i hi => hn i (Finset.mem_union_left _ hi))
    have hg' := ihg p (hg.mono (Nat.le_max_right _ _)) hl u u' v v'
      (fun i hi => hx i (Finset.mem_union_right _ hi))
      (fun i hi => hy i (Finset.mem_union_right _ hi))
      (fun i hi => hn i (Finset.mem_union_right _ hi))
    simp only [eval,hf,hg']
  | supX i f ih =>
    intro I J _ _ l r p hg hl u u' v v' hx hy hn
    simp only [eval]
    congr 1
    ext t
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨b,m,hb,hm⟩ := point_step hg hl a.val a.property
      refine ⟨⟨b,hb⟩,?_⟩
      symm
      apply ih m.q m.good m.legal _ _ _ _ ?_ ?_ ?_
      · intro j hj
        by_cases he : j=i
        · subst j; simpa only [Function.update_self] using hm
        · rw [Function.update_of_ne he,Function.update_of_ne he]; exact m.rowPreserve _ _ (hx j hj)
      · exact fun j hj => m.colPreserve _ _ (hy j hj)
      · exact fun c hc => m.colPreserve _ _ (hn c hc)
    · rintro ⟨b,rfl⟩
      obtain ⟨a,m,ha,hm⟩ := point_step_back hg hl b.val b.property
      refine ⟨⟨a,ha⟩,?_⟩
      apply ih m.q m.good m.legal _ _ _ _ ?_ ?_ ?_
      · intro j hj
        by_cases he : j=i
        · subst j; simpa only [Function.update_self] using hm
        · rw [Function.update_of_ne he,Function.update_of_ne he]; exact m.rowPreserve _ _ (hx j hj)
      · exact fun j hj => m.colPreserve _ _ (hy j hj)
      · exact fun c hc => m.colPreserve _ _ (hn c hc)
  | supY i f ih =>
    intro I J _ _ l r p hg hl u u' v v' hx hy hn
    simp only [eval]
    congr 1
    ext t
    constructor
    · rintro ⟨c,rfl⟩
      obtain ⟨d,m,hm⟩ := column_step hg hl c
      refine ⟨d,?_⟩
      symm
      apply ih m.q m.good m.legal _ _ _ _ ?_ ?_ ?_
      · exact fun j hj => m.rowPreserve _ _ (hx j hj)
      · intro j hj
        by_cases he : j=i
        · subst j; simpa only [Function.update_self] using hm
        · rw [Function.update_of_ne he,Function.update_of_ne he]; exact m.colPreserve _ _ (hy j hj)
      · exact fun c hc => m.colPreserve _ _ (hn c hc)
    · rintro ⟨d,rfl⟩
      obtain ⟨c,m,hm⟩ := column_step_back hg hl d
      refine ⟨c,?_⟩
      apply ih m.q m.good m.legal _ _ _ _ ?_ ?_ ?_
      · exact fun j hj => m.rowPreserve _ _ (hx j hj)
      · intro j hj
        by_cases he : j=i
        · subst j; simpa only [Function.update_self] using hm
        · rw [Function.update_of_ne he,Function.update_of_ne he]; exact m.colPreserve _ _ (hy j hj)
      · exact fun c hc => m.colPreserve _ _ (hn c hc)


def inclPoint (a : Points false) : Points true := ⟨a.val,Or.inl rfl⟩

theorem pure_elementary (u : ℕ→Points false) (v : ℕ→Column) (f : Form) :
    eval Base u v f = eval Extension (inclPoint ∘ u) v f := by
  classical
  let O := f.xVars.image (fun i => (u i).val)
  let C := f.names ∪ f.yVars.image v
  let p : Position C O := ⟨Subtype.val,Subtype.val,Subtype.val,Subtype.val⟩
  have hp : Good f.depth p := ⟨Subtype.val_injective,Subtype.val_injective,
    Subtype.val_injective,Subtype.val_injective,fun _ _ => Iff.rfl,
    fun _ => Or.inl rfl,fun _ => cellMatch_refl _ _⟩
  have hleg : PosLegal false true p := by
    intro j
    obtain ⟨i,_hi,he⟩ := Finset.mem_image.1 j.property
    change Legal false (ordinary j.val) ∧ Legal true (ordinary j.val)
    exact ⟨he ▸ (u i).property,Or.inl rfl⟩
  apply pure_eval_game f p hp hleg _ _ _ _ ?_ ?_ ?_
  · intro i hi
    exact RowMatch.ord (p := p) (show (↑O : Type) from ⟨(u i).val,Finset.mem_image_of_mem _ hi⟩)
  · exact fun i hi => ⟨⟨v i,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)⟩,rfl,rfl⟩
  · exact fun c hc => ⟨⟨c,Finset.mem_union_left _ hc⟩,rfl,rfl⟩

def pureEmbedding : Embedding Base Extension := ⟨inclPoint,id,
  fun _ _ h => Subtype.ext (congrArg (fun z : Points true => z.val) h),injective_id⟩

theorem pureElementary : Elementary pureEmbedding := pure_elementary

#print axioms pureElementary
end
end LocalStability
