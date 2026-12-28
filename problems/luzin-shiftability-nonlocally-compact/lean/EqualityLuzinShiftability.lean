import LuzinShiftability
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Cieślak Question 5.9: the two equality ideals

A simultaneous counterexample under the continuum hypothesis, with the
Khomskii--Laguzzi (2017) Definitions 1.2 and 1.3 transported coordinatewise
to the Baer--Specker group. The eventual and infinitely-often conditions
are on actual sequences. Finite-prefix fusion gives the required
countable avoidances directly.
-/
namespace LuzinShiftability

open Set Function Cardinal Ordinal
open scoped Pointwise
noncomputable section

abbrev Prefix := Σ n : ℕ, Fin n → ℤ
abbrev Predictor := Prefix → ℤ

def pref (x : BS) (n : ℕ) : Prefix := ⟨n,fun i => x i⟩

def Agrees (n : ℕ) (x t : BS) : Prop := ∀ k < n, x k = t k

private theorem prefix_eq_iff (x : BS) (s : Prefix) :
    pref x s.1 = s ↔ ∀ i : Fin s.1, x i = s.2 i := by
  cases s
  simp [pref,funext_iff]

private theorem pref_eq_of_agrees {x t : BS} {n : ℕ}
    (h : Agrees n x t) : pref x n = pref t n := by
  exact (prefix_eq_iff x (pref t n)).2 fun i => h i i.isLt

def ED (y : BS) : Set BS := {x | ∃ N, ∀ n ≥ N, x n ≠ y n}
def D (f : Predictor) : Set BS := {x | ∃ N, ∀ n ≥ N, x n ≠ f (pref x n)}

def Iioe (A : Set BS) : Prop :=
  ∃ ys : ℕ → BS, A ⊆ ⋃ n, ED (ys n)

def Domega (A : Set BS) : Prop := ∃ f : Predictor, A ⊆ D f

def BadAt (f : Predictor) (s : Prefix) (y : BS) : Prop :=
  ∀ m ≥ s.1, ∀ t : BS, pref t s.1 = s →
    (∀ k, s.1 ≤ k → k < m → t k ≠ y k) → f (pref t m) = y m

def Bad (f : Predictor) : Set BS := {y | ∃ s : Prefix, BadAt f s y}

private theorem bad_same_tail {f : Predictor} {s : Prefix} {y y' : BS}
    (hy : BadAt f s y) (hy' : BadAt f s y') : ∀ m ≥ s.1, y m = y' m := by
  intro m hm
  let t : BS := fun k => if h : k < s.1 then s.2 ⟨k,h⟩
    else max (y k) (y' k) + 1
  have ht : pref t s.1 = s := (prefix_eq_iff _ _).2 (by intro i; simp [t,i.isLt])
  have ht1 : ∀ k, s.1 ≤ k → k < m → t k ≠ y k := by
    intro k hk _
    simp [t,not_lt_of_ge hk]
    omega
  have ht2 : ∀ k, s.1 ≤ k → k < m → t k ≠ y' k := by
    intro k hk _
    simp [t,not_lt_of_ge hk]
    omega
  exact (hy m hm t ht ht1).symm.trans (hy' m hm t ht ht2)

theorem bad_countable (f : Predictor) : (Bad f).Countable := by
  rw [show Bad f = ⋃ s : Prefix, {y | BadAt f s y} by
    ext y; simp [Bad]]
  apply countable_iUnion
  intro s
  apply (mapsTo_univ (fun y : BS => fun i : Fin s.1 => y i) _).countable_of_injOn _ countable_univ
  intro x hx y hy h
  funext n
  by_cases hn : n < s.1
  · exact congrFun h ⟨n,hn⟩
  · exact bad_same_tail hx hy n (le_of_not_gt hn)

private theorem good_extend {y x e : BS} (hx : ∀ n, x n ≠ y n)
    (f : Predictor) (hf : y ∉ Bad f) (l : ℕ) :
    ∃ m ≥ l, ∃ t : BS, Agrees l t x ∧ (∀ n, t n ≠ y n) ∧
      t m = f (pref t m) ∧ t (m+1) ≠ e (m+1) := by
  have hn : ¬ BadAt f (pref x l) y := fun h => hf ⟨pref x l,h⟩
  unfold BadAt at hn
  push Not at hn
  obtain ⟨m,hm,u,hu,huavoid,hneq⟩ := hn
  let t : BS := fun k => if k < m then u k else if k=m then f (pref u m)
    else max (y k) (e k) + 1
  have htm : Agrees m t u := by
    intro k hk
    simp [t,hk]
  refine ⟨m,hm,t,?_,?_,?_,?_⟩
  · intro k hk
    exact (htm k (lt_of_lt_of_le hk hm)).trans ((prefix_eq_iff u (pref x l)).1 hu ⟨k,hk⟩)
  · intro k
    by_cases hk : k < m
    · rw [htm k hk]
      by_cases hk' : k < l
      · exact ((prefix_eq_iff u (pref x l)).1 hu ⟨k,hk'⟩) ▸ hx k
      · exact huavoid k (le_of_not_gt hk') hk
    · by_cases he : k=m
      · subst k; simpa [t] using hneq
      · simp [t,hk,he]
        omega
  · rw [pref_eq_of_agrees htm]
    simp [t]
  · simp [t]
    omega

abbrev Avoider (y : BS) := {x : BS // ∀ n, x n ≠ y n}
abbrev State (y : BS) := ℕ × Avoider y

private theorem next_exists {y : BS} (f : Predictor) (hf : y ∉ Bad f)
    (e : BS) (s : State y) :
    ∃ t : State y, s.1+2 ≤ t.1 ∧ Agrees s.1 t.2.val s.2.val ∧
      t.2.val (t.1-2) = f (pref t.2.val (t.1-2)) ∧
      t.2.val (t.1-1) ≠ e (t.1-1) := by
  obtain ⟨m,hm,t,hta,ht,hh,he⟩ := good_extend s.2.property f hf s.1 (e := e)
  exact ⟨(m+2,⟨t,ht⟩),by omega,hta,by simpa using hh,by simpa using he⟩

private def next {y : BS} (f : Predictor) (hf : y ∉ Bad f) (e : BS) (s : State y) : State y :=
  Classical.choose (next_exists f hf e s)

private lemma next_spec {y : BS} (f : Predictor) (hf : y ∉ Bad f) (e : BS) (s : State y) :
    let t := next f hf e s
    s.1+2 ≤ t.1 ∧ Agrees s.1 t.2.val s.2.val ∧
      t.2.val (t.1-2) = f (pref t.2.val (t.1-2)) ∧
      t.2.val (t.1-1) ≠ e (t.1-1) :=
  Classical.choose_spec (next_exists f hf e s)

/-- For a point outside the countable exceptional sets, the space of
sequences everywhere different from it supplies a point hitting each
of countably many predictors infinitely often and distinct from every
member of an independently specified countable set. -/
private theorem avoid_sequences {y : BS} (fs : ℕ → Predictor)
    (hfs : ∀ j, y ∉ Bad (fs j)) (es : ℕ → BS) :
    ∃ x : BS, (∀ n, x n ≠ y n) ∧ (∀ j, x ∉ D (fs j)) ∧ (∀ j, x ≠ es j) := by
  let r : ℕ → State y := fun n => Nat.rec
    (0,⟨fun k => y k+1,by intro k; change y k+1 ≠ y k; omega⟩)
    (fun k s => next (fs (Nat.unpair k).1) (hfs _) (es k) s) n
  have hr : ∀ k, (r k).1+2 ≤ (r (k+1)).1 ∧
      Agrees (r k).1 (r (k+1)).2.val (r k).2.val ∧
      (r (k+1)).2.val ((r (k+1)).1-2) =
        fs (Nat.unpair k).1 (pref (r (k+1)).2.val ((r (k+1)).1-2)) ∧
      (r (k+1)).2.val ((r (k+1)).1-1) ≠ es k ((r (k+1)).1-1) := by
    intro k
    exact next_spec _ _ _ _
  have hl : ∀ k, k ≤ (r k).1 := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      have h := (hr k).1
      omega
  have hlen : Monotone (fun k => (r k).1) :=
    monotone_nat_of_le_succ fun k => by have h := (hr k).1; omega
  have hag : ∀ k j, k ≤ j → Agrees (r k).1 (r j).2.val (r k).2.val := by
    intro k j hkj
    induction hkj with
    | refl => intro n hn; rfl
    | @step j _ ih =>
      intro n hn
      exact ((hr j).2.1 n (lt_of_lt_of_le hn (hlen ‹k ≤ j›))).trans (ih n hn)
  let x : BS := fun n => (r (n+1)).2.val n
  have hx : ∀ k, Agrees (r k).1 x (r k).2.val := by
    intro k n hn
    let j := max k (n+1)
    have hnj : n < (r (n+1)).1 := by have h := hl (n+1); omega
    exact (hag (n+1) j (le_max_right _ _) n hnj).symm.trans
      (hag k j (le_max_left _ _) n hn)
  refine ⟨x,fun n => (r (n+1)).2.property n,?_,?_⟩
  · intro i ⟨N,hN⟩
    let k := Nat.pair i N
    let m := (r (k+1)).1-2
    have hk : N ≤ k := Nat.right_le_pair _ _
    have hm : N ≤ m := by
      have h := (hr k).1
      have h' := hl k
      dsimp [m]
      omega
    have hm' : m < (r (k+1)).1 := by
      have h := (hr k).1
      dsimp [m]
      omega
    have hh := (hr k).2.2.1
    have hh' : (r (k+1)).2.val m = fs i (pref (r (k+1)).2.val m) := by
      simpa [m,k,Nat.unpair_pair] using hh
    have hp : pref x m = pref (r (k+1)).2.val m :=
      pref_eq_of_agrees fun n hn => hx (k+1) n (lt_trans hn hm')
    apply hN m hm
    rw [hx (k+1) m hm',hp,hh']
  · intro k he
    let m := (r (k+1)).1-1
    have hm : m < (r (k+1)).1 := by
      have h := (hr k).1
      dsimp [m]
      omega
    exact (hr k).2.2.2 ((hx (k+1) m hm).symm.trans (congrFun he m))

private def goodPred (y : BS) : Predictor := fun s => y s.1 + 1

private lemma goodPred_good (y : BS) : y ∉ Bad (goodPred y) := by
  intro ⟨s,hs⟩
  let t : BS := fun k => if h : k<s.1 then s.2 ⟨k,h⟩ else 0
  have ht : pref t s.1 = s := (prefix_eq_iff _ _).2 (by intro i; simp [t,i.isLt])
  have hh := hs s.1 le_rfl t ht (by intro k h1 h2; omega)
  change y s.1+1 = y s.1 at hh
  omega

theorem avoid_countable {y : BS} {F : Set Predictor} {E : Set BS}
    (hF : F.Countable) (hE : E.Countable) (hy : ∀ f ∈ F, y ∉ Bad f) :
    ∃ x : BS, (∀ n, x n ≠ y n) ∧ (∀ f ∈ F, x ∉ D f) ∧ x ∉ E := by
  classical
  obtain ⟨fs,hfs⟩ := countable_iff_exists_subset_range.1 hF
  obtain ⟨es,hes⟩ := countable_iff_exists_subset_range.1 hE
  let gs : ℕ → Predictor := fun n => if fs n ∈ F then fs n else goodPred y
  have hgs : ∀ j, y ∉ Bad (gs j) := by
    intro j
    unfold gs
    split
    · exact hy _ ‹_›
    · exact goodPred_good _
  obtain ⟨x,hx,hxf,hxe⟩ := avoid_sequences gs hgs es
  refine ⟨x,hx,?_,?_⟩
  · intro f hf
    obtain ⟨j,hj⟩ := hfs hf
    have hj' : gs j = f := by simp [gs,hj,hf]
    exact hj' ▸ hxf j
  · intro he
    obtain ⟨j,hj⟩ := hes he
    exact hxe j hj.symm


def Covered (E : Set BS) (y : BS) : Prop := ∃ x ∈ E, x ∈ ED y

private lemma BS_uncountable : Uncountable BS := by
  rw [uncountable_iff_forall_not_surjective]
  intro e he
  let x : BS := fun n => e n n + 1
  obtain ⟨n,hn⟩ := he x
  have h : e n n = e n n+1 := congrFun hn n
  omega

private def StageValid (F : Set Predictor) (E T : Set BS) : Prop :=
  F.Countable ∧ E.Countable ∧ T.Countable ∧
    ∀ f ∈ F, ∀ y ∈ Bad f, Covered E y

private def StageResult (F : Set Predictor) (E T W : Set BS) : Prop :=
  W.Countable ∧ (∀ x ∈ W, ∀ f ∈ F, x ∉ D f) ∧
    (∀ y ∈ T, Covered (E ∪ W) y) ∧ ∃ x ∈ W, x ∉ E

private theorem stage_exists (F : Set Predictor) (E T : Set BS)
    (h : StageValid F E T) : ∃ W : Set BS, StageResult F E T W := by
  let U := {y ∈ T | ¬ Covered E y}
  have hu : U.Countable := h.2.2.1.mono (fun _ hy => hy.1)
  have hnew : ∀ y : U, ∃ x : BS, x ∈ ED y.val ∧
      (∀ f ∈ F, x ∉ D f) ∧ x ∉ E := by
    intro y
    have hy : ∀ f ∈ F, y.val ∉ Bad f := by
      intro f hf hbad
      exact y.property.2 (h.2.2.2 f hf _ hbad)
    obtain ⟨x,hx,hxf,hxe⟩ := avoid_countable h.1 h.2.1 hy
    exact ⟨x,⟨0,fun n _ => hx n⟩,hxf,hxe⟩
  choose w hw using hnew
  have hb : (⋃ f : F, Bad f.val).Countable := by
    have := h.1.to_subtype
    exact countable_iUnion fun f => bad_countable f.val
  have hy0 : ∃ y : BS, ∀ f ∈ F, y ∉ Bad f := by
    have := BS_uncountable
    by_contra hn
    push Not at hn
    apply not_countable_univ (α := BS)
    apply hb.mono
    intro y _
    obtain ⟨f,hf,hy⟩ := hn y
    exact mem_iUnion.2 ⟨⟨f,hf⟩,hy⟩
  obtain ⟨y0,hy0⟩ := hy0
  obtain ⟨x0,_,h0F,h0E⟩ := avoid_countable h.1 h.2.1 hy0
  have := hu.to_subtype
  refine ⟨range w ∪ {x0},(countable_range w).union (countable_singleton x0),?_,?_,?_⟩
  · intro x hx f hf
    rcases hx with ⟨y,rfl⟩ | hx
    · exact (hw y).2.1 f hf
    · have he : x=x0 := hx
      subst x
      exact h0F f hf
  · intro y hy
    by_cases he : Covered E y
    · obtain ⟨x,hx,hxy⟩ := he
      exact ⟨x,Or.inl hx,hxy⟩
    · let u : U := ⟨y,hy,he⟩
      exact ⟨w u,Or.inr (Or.inl (mem_range_self u)),(hw u).1⟩
  · exact ⟨x0,Or.inr rfl,h0E⟩

private def stage (F : Set Predictor) (E T : Set BS) : Set BS := by
  classical
  exact if h : StageValid F E T then Classical.choose (stage_exists F E T h) else ∅

private lemma stage_spec {F : Set Predictor} {E T : Set BS}
    (h : StageValid F E T) : StageResult F E T (stage F E T) := by
  unfold stage
  rw [dite_eq_left h]
  exact Classical.choose_spec (stage_exists F E T h)

section Recursion

variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι]

private def priorPredictors (fs : ι → Predictor) (i : ι) : Set Predictor :=
  fs '' Set.Iio i

private def targets (fs : ι → Predictor) (ys : ι → BS) (i : ι) : Set BS :=
  {ys i} ∪ Bad (fs i)

private def stages (fs : ι → Predictor) (ys : ι → BS) : ι → Set BS :=
  wellFounded_lt.fix fun i rec =>
    stage (priorPredictors fs i) (⋃ j : Set.Iio i, rec j.val j.property) (targets fs ys i)

private def priorPoints (fs : ι → Predictor) (ys : ι → BS) (i : ι) : Set BS :=
  ⋃ j : Set.Iio i, stages fs ys j.val

private lemma stages_eq (fs : ι → Predictor) (ys : ι → BS) (i : ι) :
    stages fs ys i = stage (priorPredictors fs i) (priorPoints fs ys i) (targets fs ys i) := by
  unfold stages
  rw [WellFounded.fix_eq]
  rfl

private lemma prior_mono {fs : ι → Predictor} {ys : ι → BS} {i j : ι} (hij : i < j) :
    priorPoints fs ys i ⊆ priorPoints fs ys j := by
  intro x hx
  obtain ⟨k,hk⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨⟨k.val,lt_trans k.property hij⟩,hk⟩

private lemma stages_subset_prior {fs : ι → Predictor} {ys : ι → BS} {i j : ι} (hij : i < j) :
    stages fs ys i ⊆ priorPoints fs ys j :=
  subset_iUnion (fun k : Set.Iio j => stages fs ys k.val) ⟨i,hij⟩

private theorem all_stage_specs (fs : ι → Predictor) (ys : ι → BS)
    (hsmall : ∀ i : ι, (Set.Iio i).Countable) :
    ∀ i, StageResult (priorPredictors fs i) (priorPoints fs ys i)
      (targets fs ys i) (stages fs ys i) := by
  intro i
  refine wellFounded_lt.induction (C := fun i => StageResult (priorPredictors fs i)
    (priorPoints fs ys i) (targets fs ys i) (stages fs ys i)) i ?_
  intro i ih
  rw [stages_eq]
  apply stage_spec
  refine ⟨(hsmall i).image fs,?_,(countable_singleton _).union (bad_countable _),?_⟩
  · have := (hsmall i).to_subtype
    exact countable_iUnion fun j => (ih j.val (show j.val < i from j.property)).1
  · intro f hf y hy
    obtain ⟨j,hji,rfl⟩ := hf
    change j < i at hji
    obtain ⟨x,hx,hxy⟩ := (ih j hji).2.2.1 y (Or.inr hy)
    exact ⟨x,by
      rcases hx with hx | hx
      · exact prior_mono hji hx
      · exact stages_subset_prior hji hx,
      hxy⟩

/-- The exact transfinite construction, for a well-order with countable
proper initial segments enumerating all the predictors and points. -/
private theorem construct_simultaneous (fs : ι → Predictor) (ys : ι → BS)
    (hsmall : ∀ i : ι, (Set.Iio i).Countable) [Uncountable ι]
    (hf : Surjective fs) (hy : Surjective ys) :
    ∃ X : Set BS, ¬ X.Countable ∧ (∀ f, (X ∩ D f).Countable) ∧
      ∀ y, Covered X y := by
  let X := ⋃ i, stages fs ys i
  have hspec := all_stage_specs fs ys hsmall
  have hc : ∀ i, (priorPoints fs ys i).Countable := by
    intro i
    have := (hsmall i).to_subtype
    exact countable_iUnion fun j => (hspec j.val).1
  have hfresh : ∀ i, ∃ x ∈ stages fs ys i, x ∉ priorPoints fs ys i :=
    fun i => (hspec i).2.2.2
  choose v hv using hfresh
  have hvX : ∀ i, v i ∈ X := fun i => mem_iUnion.2 ⟨i,(hv i).1⟩
  have hvinj : Injective v := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hji
    · exact False.elim ((hv j).2 (h ▸ stages_subset_prior hij (hv i).1))
    · exact hij
    · exact False.elim ((hv i).2 (h.symm ▸ stages_subset_prior hji (hv j).1))
  refine ⟨X,?_,?_,?_⟩
  · intro hX
    have hcv : (univ : Set ι).Countable :=
      (show MapsTo v univ X from fun i _ => hvX i).countable_of_injOn hvinj.injOn hX
    exact not_countable_univ hcv
  · intro f
    obtain ⟨i,rfl⟩ := hf f
    apply ((hc i).union (hspec i).1).mono
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.1 hx.1
    rcases lt_trichotomy j i with hji | hji | hij
    · exact Or.inl (stages_subset_prior hji hj)
    · exact Or.inr (hji ▸ hj)
    · exact False.elim ((hspec j).2.1 x hj _ ⟨i,hij,rfl⟩ hx.2)
  · intro y
    obtain ⟨i,rfl⟩ := hy y
    obtain ⟨x,hx,hxy⟩ := (hspec i).2.2.1 _ (Or.inl rfl)
    refine ⟨x,?_,hxy⟩
    rcases hx with hx | hx
    · obtain ⟨j,hj⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨j.val,hj⟩
    · exact mem_iUnion.2 ⟨i,hx⟩

end Recursion

private abbrev Index := (ω₁ : Ordinal.{0}).ToType

private lemma index_card : Cardinal.mk Index = ℵ₁ := by
  rw [Cardinal.mk_toType,Ordinal.card_omega]

private lemma index_uncountable : Uncountable Index := by
  rw [← Cardinal.aleph0_lt_mk_iff,index_card]
  exact Cardinal.aleph0_lt_aleph_one

private lemma index_small (i : Index) : (Set.Iio i).Countable := by
  let o := (Ordinal.ToType.toOrd i).val
  have ho : o < ω₁ := (Ordinal.ToType.toOrd i).property
  have hc := Cardinal.countable_Iio_of_lt_omega_one ho
  let f : Index → Ordinal := fun j => (Ordinal.ToType.toOrd j).val
  have hf : Injective f := fun _ _ h =>
    Ordinal.ToType.mk.symm.injective (Subtype.ext h)
  exact (show MapsTo f (Set.Iio i) (Set.Iio o) from fun j hj =>
    Ordinal.ToType.mk.symm.strictMono hj).countable_of_injOn hf.injOn hc

private lemma predictors_card_le : Cardinal.mk Predictor ≤ 𝔠 := by
  rw [Cardinal.mk_arrow,Cardinal.mk_int]
  simp only [Cardinal.lift_id]
  calc
    ℵ₀ ^ Cardinal.mk Prefix ≤ ℵ₀ ^ ℵ₀ :=
      Cardinal.power_le_power_left (by simp) (Cardinal.mk_le_aleph0_iff.2 inferInstance)
    _ = 𝔠 := Cardinal.aleph0_power_aleph0

private lemma BS_card : Cardinal.mk BS = 𝔠 := by
  rw [Cardinal.mk_arrow,Cardinal.mk_int,Cardinal.mk_nat]
  simpa only [Cardinal.lift_id] using Cardinal.aleph0_power_aleph0

private theorem enumerate_CH (CH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ (fs : Index → Predictor) (ys : Index → BS), Surjective fs ∧ Surjective ys := by
  have hF : Cardinal.mk Predictor ≤ Cardinal.mk Index :=
    predictors_card_le.trans (by rw [CH,index_card])
  have hY : Cardinal.mk BS ≤ Cardinal.mk Index := by rw [BS_card,CH,index_card]
  obtain ⟨eF⟩ := (Cardinal.le_def _ _).1 hF
  obtain ⟨eY⟩ := (Cardinal.le_def _ _).1 hY
  exact ⟨invFun eF,invFun eY,invFun_surjective eF.injective,invFun_surjective eY.injective⟩

private def constPred (y : BS) : Predictor := fun s => y s.1

private lemma ed_eq_d (y : BS) : ED y = D (constPred y) := rfl

theorem equality_generators_CH (CH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ X : Set BS, ¬ X.Countable ∧ (∀ f, (X ∩ D f).Countable) ∧
      ∀ y, Covered X y := by
  obtain ⟨fs,ys,hf,hy⟩ := enumerate_CH CH
  have := index_uncountable
  exact construct_simultaneous fs ys index_small hf hy

/-- A finite test of the candidate (predictor index, starting point) for
eventual avoidance. The first successful *permanent* candidate eventually
becomes the first passing every finite test. -/
private def Eligible (fs : ℕ → Predictor) (s : Prefix) (j : ℕ) : Prop :=
  ∀ k, (Nat.unpair j).2 ≤ k → ∀ hk : k < s.1,
    s.2 ⟨k,hk⟩ ≠ fs (Nat.unpair j).1 ⟨k,fun a => s.2 ⟨a,lt_trans a.isLt hk⟩⟩

private def Permanent (fs : ℕ → Predictor) (x : BS) (j : ℕ) : Prop :=
  ∀ k ≥ (Nat.unpair j).2, x k ≠ fs (Nat.unpair j).1 (pref x k)

private lemma eligible_pref (fs : ℕ → Predictor) (x : BS) (n j : ℕ) :
    Eligible fs (pref x n) j ↔
      ∀ k ≥ (Nat.unpair j).2, k < n → x k ≠ fs (Nat.unpair j).1 (pref x k) := Iff.rfl

private lemma eligible_exists (fs : ℕ → Predictor) (s : Prefix) :
    ∃ j, Eligible fs s j := by
  refine ⟨Nat.pair 0 s.1,?_⟩
  intro k hk hlt
  simp only [Nat.unpair_pair] at hk
  omega

private def master (fs : ℕ → Predictor) : Predictor := by
  classical
  exact fun s => fs (Nat.unpair (Nat.find (eligible_exists fs s))).1 s

/-- The single-generator description in KL Definition 1.2 really is a
sigma-ideal: countably many predictor-avoidance sets are contained in
the avoidance set of one explicitly constructed priority predictor. -/
theorem D_countable_combine (fs : ℕ → Predictor) :
    (⋃ i, D (fs i)) ⊆ D (master fs) := by
  classical
  intro x hx
  obtain ⟨i,⟨N,hN⟩⟩ := mem_iUnion.1 hx
  have hp : ∃ j, Permanent fs x j := by
    refine ⟨Nat.pair i N,?_⟩
    simpa [Permanent,Nat.unpair_pair] using hN
  let m := Nat.find hp
  have hm : Permanent fs x m := Nat.find_spec hp
  have hfail : ∀ j : Fin m, ∃ k, (Nat.unpair j.val).2 ≤ k ∧
      x k = fs (Nat.unpair j.val).1 (pref x k) := by
    intro j
    have h := Nat.find_min hp j.isLt
    change ¬ Permanent fs x j.val at h
    unfold Permanent at h
    push Not at h
    exact h
  choose ks hks using hfail
  obtain ⟨b,hb⟩ := Finite.bddAbove_range ks
  have hbad : ∀ n > b, ∀ j < m, ¬ Eligible fs (pref x n) j := by
    intro n hn j hj h
    let jj : Fin m := ⟨j,hj⟩
    have hl : ks jj ≤ b := hb (mem_range_self jj)
    exact ((eligible_pref fs x n j).1 h (ks jj) (hks jj).1 (by omega)) (hks jj).2
  refine ⟨max (Nat.unpair m).2 (b+1),?_⟩
  intro n hn
  have hnb : b < n := by omega
  have hnm : (Nat.unpair m).2 ≤ n := le_trans (le_max_left _ _) hn
  have hel : Eligible fs (pref x n) m := (eligible_pref fs x n m).2 fun k hk _ => hm k hk
  have hfind : Nat.find (eligible_exists fs (pref x n)) = m := by
    apply le_antisymm (Nat.find_min' _ hel)
    by_contra hn'
    have hlt : Nat.find (eligible_exists fs (pref x n)) < m := by omega
    exact hbad n hnb _ hlt (Nat.find_spec _)
  unfold master
  rw [hfind]
  exact hm n hnm

theorem domega_ideal : IsSigmaIdeal Domega := by
  refine ⟨?_,?_,?_⟩
  · intro x
    refine ⟨goodPred x,?_⟩
    intro z hz
    rw [mem_singleton_iff] at hz
    subst z
    refine ⟨0,?_⟩
    intro n _
    change x n ≠ x n+1
    omega
  · intro A B h ⟨f,hf⟩
    exact ⟨f,h.trans hf⟩
  · intro A h
    choose fs hfs using h
    refine ⟨master fs,?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    exact D_countable_combine fs (mem_iUnion.2 ⟨i,hfs i hi⟩)

theorem iioe_ideal : IsSigmaIdeal Iioe := by
  refine ⟨?_,?_,?_⟩
  · intro x
    refine ⟨fun _ => fun n => x n+1,?_⟩
    intro z hz
    rw [mem_singleton_iff] at hz
    subst z
    exact mem_iUnion.2 ⟨0,⟨0,by intro n _; change x n ≠ x n+1; omega⟩⟩
  · intro A B h ⟨ys,hys⟩
    exact ⟨ys,h.trans hys⟩
  · intro A h
    choose ys hys using h
    refine ⟨fun k => ys (Nat.unpair k).1 (Nat.unpair k).2,?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    obtain ⟨j,hj⟩ := mem_iUnion.1 (hys i hi)
    exact mem_iUnion.2 ⟨Nat.pair i j,by simpa using hj⟩

theorem iioe_subset_domega {A : Set BS} (h : Iioe A) : Domega A := by
  obtain ⟨ys,hys⟩ := h
  refine ⟨master (fun i => constPred (ys i)),?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.1 (hys hx)
  exact D_countable_combine _ (mem_iUnion.2 ⟨i,ed_eq_d _ ▸ hi⟩)

theorem domega_proper : ¬ Domega (Set.univ : Set BS) := by
  intro ⟨f,hf⟩
  have := BS_uncountable
  have h : ∃ y : BS, y ∉ Bad f := by
    by_contra hn
    push Not at hn
    exact not_countable_univ ((bad_countable f).mono fun y _ => hn y)
  obtain ⟨y,hy⟩ := h
  obtain ⟨x,_,hxf,_⟩ := avoid_countable (countable_singleton f)
    (countable_empty : (∅ : Set BS).Countable)
    (fun g hg => by rw [mem_singleton_iff] at hg; exact hg ▸ hy)
  exact hxf f rfl (hf (mem_univ x))

theorem iioe_proper : ¬ Iioe (Set.univ : Set BS) :=
  fun h => domega_proper (iioe_subset_domega h)

private def shiftPred (a : BS) (f : Predictor) : Predictor :=
  fun s => a s.1 + f ⟨s.1, fun i => s.2 i - a i⟩

private lemma shifted_d (a x : BS) (f : Predictor) (h : x ∈ D f) :
    a+x ∈ D (shiftPred a f) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  intro n hn
  change a n + x n ≠ a n + f ⟨n,fun i => a i + x i - a i⟩
  have h : (⟨n,fun i : Fin n => a i + x i - a i⟩ : Prefix) = pref x n := by
    congr
    funext i
    abel
  rw [h]
  exact fun hc => hN n hn (add_left_cancel hc)

theorem domega_translation : TranslationInvariant Domega := by
  have aux : ∀ (a : BS) (A : Set BS), Domega A → Domega ((a+·) '' A) := by
    intro a A ⟨f,hf⟩
    refine ⟨shiftPred a f,?_⟩
    rintro z ⟨x,hx,rfl⟩
    exact shifted_d a x f (hf hx)
  intro a A
  refine ⟨fun h => ?_,aux a A⟩
  simpa only [image_image,neg_add_cancel_left,image_id'] using aux (-a) _ h

theorem iioe_translation : TranslationInvariant Iioe := by
  have aux : ∀ (a : BS) (A : Set BS), Iioe A → Iioe ((a+·) '' A) := by
    intro a A ⟨ys,hys⟩
    refine ⟨fun n => a + ys n,?_⟩
    rintro z ⟨x,hx,rfl⟩
    obtain ⟨i,⟨N,hN⟩⟩ := mem_iUnion.1 (hys hx)
    refine mem_iUnion.2 ⟨i,⟨N,?_⟩⟩
    intro k hk
    exact fun h => hN k hk (add_left_cancel h)
  intro a A
  refine ⟨fun h => ?_,aux a A⟩
  simpa only [image_image,neg_add_cancel_left,image_id'] using aux (-a) _ h

/-- The two equality-ideal clauses of Question 5.9, simultaneously.
The assumption is the actual cardinal equality CH, not a choice
principle standing in for CH or the desired counterexample. -/
theorem question59_equality_CH (CH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ X : Set BS, IsLuzin Domega X ∧ IsLuzin Iioe X ∧
      ¬ InStar Domega X ∧ ¬ InStar Iioe X := by
  obtain ⟨X,hXu,hXf,hXc⟩ := equality_generators_CH CH
  have hL1 : IsLuzin Domega X := by
    refine ⟨hXu,?_⟩
    intro A ⟨f,hAf⟩
    exact (hXf f).mono (inter_subset_inter_right _ hAf)
  have hL2 : IsLuzin Iioe X := by
    refine ⟨hXu,?_⟩
    intro A ⟨ys,hA⟩
    apply (countable_iUnion (t := fun n => X ∩ ED (ys n)) (fun n => by
      rw [ed_eq_d]
      exact hXf _)).mono
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.1 (hA hx.2)
    exact mem_iUnion.2 ⟨n,hx.1,hn⟩
  have hsum : X + ED (0 : BS) = Set.univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,hx,⟨N,hN⟩⟩ := hXc y
    refine Set.mem_add.2 ⟨x,hx,y-x,?_,by abel⟩
    refine ⟨N,?_⟩
    intro n hn
    have hh := hN n hn
    change y n - x n ≠ 0
    omega
  refine ⟨X,hL1,hL2,?_,?_⟩
  · intro hs
    exact hs (ED 0) ⟨constPred 0,(ed_eq_d _).le⟩ hsum
  · intro hs
    exact hs (ED 0) ⟨fun _ => 0,subset_iUnion (fun _ : ℕ => ED 0) 0⟩ hsum

/-- Under CH the constructed uncountable set necessarily has cardinality
continuum. -/
theorem question59_equality_CH_card (CH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ X : Set BS, Cardinal.mk X = 𝔠 ∧ IsLuzin Domega X ∧ IsLuzin Iioe X ∧
      ¬ InStar Domega X ∧ ¬ InStar Iioe X := by
  obtain ⟨X,hL1,hL2,hS1,hS2⟩ := question59_equality_CH CH
  refine ⟨X,?_,hL1,hL2,hS1,hS2⟩
  apply le_antisymm
  · rw [← BS_card]
    exact Cardinal.mk_le_of_injective Subtype.val_injective
  · rw [CH,Cardinal.aleph_one_le_iff]
    exact Cardinal.aleph0_lt_mk_iff.2 (not_countable_iff.1 hL1.1)

#print axioms D_countable_combine
#print axioms domega_ideal
#print axioms iioe_ideal
#print axioms bad_countable
#print axioms avoid_countable
#print axioms equality_generators_CH
#print axioms question59_equality_CH
#print axioms question59_equality_CH_card

end
end LuzinShiftability
