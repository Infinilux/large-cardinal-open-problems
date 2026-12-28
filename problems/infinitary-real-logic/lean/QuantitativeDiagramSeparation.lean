import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Tactic

/-!
# Quantitative analytic separation

The new separation argument in Aubone--Dueñez--Iovino Question 31.
Every leaf is a rational affine ramp in one bounded coordinate with
uniform syntactic bound, and all later nodes are countable maxima/minima.
The proof constructs a well-founded expression: if none existed for a
pair of cylinders, one of the child pairs would also fail; iterating the
failure would produce a branch on which a single coordinate strictly
separates the two limits, contrary to failure of local separation.
-/
namespace QuantitativeRepresentation

open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section

abbrev Diagram {ι : Type*} (r : ι→ℝ) := ∀ i, Set.Icc (-r i) (r i)

def coordinate {ι : Type*} {r : ι→ℝ} (y : Diagram r) (i : ι) : ℝ := (y i).val

lemma coordinate_abs {ι : Type*} {r : ι→ℝ} (y : Diagram r) (i : ι) :
    |coordinate y i|≤r i := abs_le.2 (y i).property

lemma coordinate_continuous {ι : Type*} {r : ι→ℝ} (i : ι) :
    Continuous (fun y : Diagram r => coordinate y i) :=
  continuous_subtype_val.comp (continuous_apply i)

def rho {ι : Type*} {r : ι→ℝ} (y z : Diagram r) : ℝ :=
  sSup (insert 0 (range fun i => |coordinate y i-coordinate z i| / r i))

lemma rho_nonneg {ι : Type*} {r : ι→ℝ}
    (hr : ∀ i, 0<r i) (y z : Diagram r) : 0≤rho y z := by
  apply le_csSup _ (mem_insert _ _)
  refine ⟨2,?_⟩
  rintro a (rfl|⟨i,rfl⟩)
  · norm_num
  · rw [div_le_iff₀ (hr i)]
    exact (abs_sub _ _).trans (by linarith [coordinate_abs y i,coordinate_abs z i])

lemma rho_le_two {ι : Type*} {r : ι→ℝ}
    (hr : ∀ i, 0<r i) (y z : Diagram r) : rho y z≤2 := by
  apply csSup_le ⟨0,mem_insert _ _⟩
  rintro a (rfl|⟨i,rfl⟩)
  · norm_num
  · rw [div_le_iff₀ (hr i)]
    exact (abs_sub _ _).trans (by linarith [coordinate_abs y i,coordinate_abs z i])

lemma rho_coordinate {ι : Type*} {r : ι→ℝ}
    (hr : ∀ i, 0<r i) (y z : Diagram r) (i : ι) :
    |coordinate y i-coordinate z i|/r i≤rho y z := by
  apply le_csSup _ (mem_insert_of_mem _ (mem_range_self i))
  refine ⟨2,?_⟩
  rintro a (rfl|⟨j,rfl⟩)
  · norm_num
  · rw [div_le_iff₀ (hr j)]
    exact (abs_sub _ _).trans (by linarith [coordinate_abs y j,coordinate_abs z j])

/-- The sign is a rational scalar, never a new semantic connective. -/
def sgn (s : Bool) : ℝ := if s then 1 else -1

lemma signed_abs (s : Bool) (x : ℝ) : |sgn s*x|=|x| := by cases s <;> simp [sgn]

/-- A countable, well-founded expression with a fixed uniform syntactic
bound. The ramp bound explicitly charges for its rational offset and
slope, so mere semantic boundedness is not being substituted for it. -/
inductive Expr {ι : Type*} (r : ι→ℝ) (B : ℝ) where
  | const (q : ℚ) (h : |(q:ℝ)|≤B)
  | ramp (i : ι) (s : Bool) (p q c a₀ : ℚ)
      (hp : |(p:ℝ)| + |(c:ℝ)| *(r i+|(a₀:ℝ)|)≤B)
      (hq : |(q:ℝ)|≤B)
  | sup (f : ℕ→Expr r B)
  | inf (f : ℕ→Expr r B)

def Expr.eval {ι : Type*} {r : ι→ℝ} {B : ℝ} (y : Diagram r) : Expr r B→ℝ
  | .const q _ => q
  | .ramp i s p q c a₀ _ _ =>
      min (q:ℝ) (max (p:ℝ) ((p:ℝ)+(c:ℝ)*(sgn s*coordinate y i-(a₀:ℝ))))
  | .sup f => ⨆ n, Expr.eval y (f n)
  | .inf f => ⨅ n, Expr.eval y (f n)

lemma abs_max_le {a b R : ℝ} (ha : |a|≤R) (hb : |b|≤R) : |max a b|≤R := by
  exact abs_le.2 ⟨(abs_le.1 ha).1.trans (le_max_left _ _),
    max_le (abs_le.1 ha).2 (abs_le.1 hb).2⟩

lemma abs_min_le {a b R : ℝ} (ha : |a|≤R) (hb : |b|≤R) : |min a b|≤R := by
  exact abs_le.2 ⟨le_min (abs_le.1 ha).1 (abs_le.1 hb).1,
    (min_le_left _ _).trans (abs_le.1 ha).2⟩

lemma bounded_iSup {α : Type*} [Nonempty α] (f : α→ℝ) {p q : ℝ}
    (h : ∀ i, p≤f i ∧ f i≤q) : p≤(⨆ i,f i) ∧ (⨆ i,f i)≤q := by
  have hb : BddAbove (range f) := ⟨q,by rintro _ ⟨i,rfl⟩; exact (h i).2⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty α)
  exact ⟨(h i).1.trans (le_ciSup hb i),ciSup_le fun i => (h i).2⟩

lemma bounded_iInf {α : Type*} [Nonempty α] (f : α→ℝ) {p q : ℝ}
    (h : ∀ i, p≤f i ∧ f i≤q) : p≤(⨅ i,f i) ∧ (⨅ i,f i)≤q := by
  have hb : BddBelow (range f) := ⟨p,by rintro _ ⟨i,rfl⟩; exact (h i).1⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty α)
  exact ⟨le_ciInf fun i => (h i).1,(ciInf_le hb i).trans (h i).2⟩

lemma Expr.bounded {ι : Type*} {r : ι→ℝ} {B : ℝ} (e : Expr r B) (y : Diagram r) :
    |e.eval y|≤B := by
  induction e with
  | const q h => exact h
  | ramp i s p q c a₀ hp hq =>
    have hr : 0≤r i := (abs_nonneg _).trans (coordinate_abs y i)
    have h : |(p:ℝ)|≤B := by
      have hh := mul_nonneg (abs_nonneg (c:ℝ)) (add_nonneg hr (abs_nonneg (a₀:ℝ)))
      linarith
    have hlin : |(p:ℝ)+(c:ℝ)*(sgn s*coordinate y i-(a₀:ℝ))|≤B := by
      calc
        _ ≤ |(p:ℝ)|+|(c:ℝ)*(sgn s*coordinate y i-(a₀:ℝ))| := abs_add_le _ _
        _ = |(p:ℝ)|+|(c:ℝ)| *|sgn s*coordinate y i-(a₀:ℝ)| := by rw [abs_mul]
        _ ≤ |(p:ℝ)|+|(c:ℝ)| *(r i+|(a₀:ℝ)|) := by
          apply add_le_add_right
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact (abs_sub _ _).trans (by rw [signed_abs]; linarith [coordinate_abs y i])
        _ ≤ B := hp
    exact abs_min_le hq (abs_max_le h hlin)
  | sup f ih => exact abs_le.2 (bounded_iSup _ (fun i => abs_le.1 (ih i)))
  | inf f ih => exact abs_le.2 (bounded_iInf _ (fun i => abs_le.1 (ih i)))

instance diagramMeasurable {ι : Type*} (r : ι→ℝ) : MeasurableSpace (Diagram r) :=
  borel _

instance diagramBorel {ι : Type*} (r : ι→ℝ) : BorelSpace (Diagram r) := ⟨rfl⟩

lemma Expr.measurable {ι : Type*} [Countable ι] {r : ι→ℝ} {B : ℝ}
    (e : Expr r B) : Measurable (fun y => e.eval y) := by
  induction e with
  | const q h => exact measurable_const
  | ramp i s p q c a₀ hp hq =>
    exact measurable_const.min (measurable_const.max
      (measurable_const.add (measurable_const.mul
        ((measurable_const.mul (coordinate_continuous i).measurable).sub measurable_const))))
  | sup f ih => exact Measurable.iSup ih
  | inf f ih => exact Measurable.iInf ih

abbrev Baire := ℕ→ℕ

abbrev prefWord (g : Baire) (n : ℕ) : List ℕ := List.ofFn (fun i : Fin n => g i)

def cylinder (s : List ℕ) : Set Baire :=
  {g | ∀ i : Fin s.length, g i = s.get i}

lemma prefWord_len (g : Baire) (n : ℕ) : (prefWord g n).length=n := by simp [prefWord]

lemma mem_cylinder_prefWord (g : Baire) (n : ℕ) : g∈cylinder (prefWord g n) := by
  intro i
  simp [prefWord]

lemma cylinder_append (s : List ℕ) (k : ℕ) :
    cylinder (s++[k]) = {g∈cylinder s | g s.length=k} := by
  ext g
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      have hi := h ⟨i.val,by simp⟩
      simpa [List.get_eq_getElem,List.getElem_append_left i.isLt] using hi
    · have hi := h ⟨s.length,by simp⟩
      simpa [List.get_eq_getElem,List.getElem_append_right (le_refl s.length)] using hi
  · rintro ⟨hs,hk⟩ i
    by_cases hi : i.val<s.length
    · simpa [List.get_eq_getElem,List.getElem_append_left hi] using hs ⟨i.val,hi⟩
    · have he : i.val=s.length := by have h := i.isLt; simp at h; omega
      simpa [List.get_eq_getElem,he,List.getElem_append_right (le_refl s.length)] using hk

lemma cylinder_iUnion_children (s : List ℕ) :
    (⋃ k : ℕ,cylinder (s++[k]))=cylinder s := by
  ext g
  constructor
  · intro hg
    obtain ⟨k,hk⟩ := mem_iUnion.1 hg
    rw [cylinder_append] at hk
    exact hk.1
  · intro hg
    exact mem_iUnion.2 ⟨g s.length,by rw [cylinder_append]; exact ⟨hg,rfl⟩⟩

lemma Baire_prefWord_neighborhood {U : Set Baire} (hU : IsOpen U) {g : Baire} (hg : g∈U) :
    ∃ n, cylinder (prefWord g n)⊆U := by
  obtain ⟨U',hU',hg',hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open hg hU
  obtain ⟨x,n,rfl⟩ := hU'
  refine ⟨n,?_⟩
  intro y hy
  apply hsub
  intro i hi
  have h1 := hy ⟨i,by simpa [prefWord] using hi⟩
  have h2 := hg' i hi
  have he : y i=g i := by simpa [prefWord,List.get_eq_getElem] using h1
  exact he.trans h2

def Separation {ι : Type*} {r : ι→ℝ} {B : ℝ}
    (e : Expr r B) (A Z : Set (Diagram r)) (p q : ℝ) : Prop :=
  (∀ y, p≤e.eval y ∧ e.eval y≤q) ∧
    (∀ y∈A, e.eval y=p) ∧ ∀ z∈Z, e.eval z=q

private theorem sep_merge {ι : Type*} {r : ι→ℝ} {B p q : ℝ}
    (As Zs : ℕ→Set (Diagram r)) (f : ℕ→ℕ→Expr r B)
    (h : ∀ j k, Separation (f j k) (As j) (Zs k) p q) :
    Separation (.inf (fun j => .sup (f j))) (⋃ j,As j) (⋃ k,Zs k) p q := by
  have hb : ∀ y j, p≤(⨆ k,(f j k).eval y) ∧ (⨆ k,(f j k).eval y)≤q :=
    fun y j => bounded_iSup _ (fun k => (h j k).1 y)
  have hc : ∀ y, p≤(⨅ j,⨆ k,(f j k).eval y) ∧ (⨅ j,⨆ k,(f j k).eval y)≤q :=
    fun y => bounded_iInf _ (hb y)
  refine ⟨hc,?_,?_⟩
  · intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.1 hy
    change (⨅ j,⨆ k,(f j k).eval y)=p
    apply le_antisymm _ (hc y).1
    apply (ciInf_le (⟨p,by rintro _ ⟨i,rfl⟩; exact (hb y i).1⟩ :
      BddBelow (range fun j => ⨆ k,(f j k).eval y)) j).trans
    exact ciSup_le fun k => ((h j k).2.1 y hj).le
  · intro z hz
    obtain ⟨k,hk⟩ := mem_iUnion.1 hz
    change (⨅ j,⨆ k,(f j k).eval z)=q
    apply le_antisymm (hc z).2
    apply le_ciInf
    intro j
    have hh := le_ciSup (⟨q,by rintro _ ⟨k,rfl⟩; exact ((h j k).1 z).2⟩ :
      BddAbove (range fun k => (f j k).eval z)) k
    exact ((h j k).2.2 z hk).ge.trans hh

private theorem ramp_separates {ι : Type*} {r : ι→ℝ} {B : ℝ}
    {p q c a₀ : ℚ} (i : ι) (s : Bool)
    (hpq : (p:ℝ)≤q) (hc : 0<(c:ℝ))
    (hb : |(p:ℝ)| + |(c:ℝ)| *(r i+|(a₀:ℝ)|)≤B) (hq : |(q:ℝ)|≤B)
    {A Z : Set (Diagram r)}
    (ha : ∀ y∈A, sgn s*coordinate y i≤a₀)
    (hz : ∀ z∈Z, (a₀:ℝ)+((q:ℝ)-p)/c≤sgn s*coordinate z i) :
    Separation (.ramp i s p q c a₀ hb hq) A Z p q := by
  refine ⟨fun y => ⟨le_min hpq (le_max_left _ _),min_le_left _ _⟩,?_,?_⟩
  · intro y hy
    change min (q:ℝ) (max (p:ℝ) ((p:ℝ)+(c:ℝ)*(sgn s*coordinate y i-(a₀:ℝ))))=p
    have hh := mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.2 (ha y hy))
    rw [max_eq_left (by linarith),min_eq_right hpq]
  · intro z hz'
    change min (q:ℝ) (max (p:ℝ) ((p:ℝ)+(c:ℝ)*(sgn s*coordinate z i-(a₀:ℝ))))=q
    have hh : ((q:ℝ)-p)/(c:ℝ)≤sgn s*coordinate z i-(a₀:ℝ) := by linarith [hz z hz']
    have hm := (div_le_iff₀ hc).1 hh
    exact min_eq_left ((show (q:ℝ)≤(p:ℝ)+(c:ℝ)*(sgn s*coordinate z i-(a₀:ℝ)) by
      nlinarith).trans (le_max_right _ _))

private lemma strict_coordinate {ι : Type*} {r : ι→ℝ} {P : ℝ}
    (hr : ∀ i, 0<r i) (hP : 0<P) {y z : Diagram r} (h : P≤rho y z) :
    ∃ i s, (P/2)*(r i)<sgn s*coordinate z i-sgn s*coordinate y i := by
  by_contra hn
  push Not at hn
  have hh : ∀ i, |coordinate z i-coordinate y i|≤(P/2)*r i := by
    intro i
    apply abs_le.2
    constructor
    · have h := hn i false
      simp [sgn] at h
      linarith
    · have h := hn i true
      simpa [sgn] using h
  have hp : rho y z≤P/2 := by
    apply csSup_le ⟨0,mem_insert _ _⟩
    rintro a (rfl|⟨i,rfl⟩)
    · linarith
    · rw [div_le_iff₀ (hr i),abs_sub_comm]
      exact hh i
  linarith

private lemma local_ramp {ι : Type*} {r : ι→ℝ} (hr : ∀ i, 0<r i)
    (C L : ℝ) (hL : 0<L) (p q : ℚ) (hpq : (p:ℝ)<q)
    (hp : |(p:ℝ)|≤C) (hq : |(q:ℝ)|≤C)
    (a b : Baire→Diagram r) (ha : Continuous a) (hb : Continuous b)
    (u v : Baire) (hd : ((q:ℝ)-p)/L≤rho (a u) (b v)) :
    ∃ (n m : ℕ) (e : Expr r (C+8*L)),
      Separation e (a '' cylinder (prefWord u n)) (b '' cylinder (prefWord v m)) p q := by
  have hgap : 0 < ((q:ℝ)-p)/L := div_pos (sub_pos.2 hpq) hL
  obtain ⟨i,s,hi⟩ := strict_coordinate hr hgap hd
  have hri := hr i
  obtain ⟨c,hcl,hcu⟩ := exists_rat_btwn (show 2*L/r i<4*L/r i by
    apply div_lt_div_of_pos_right _ hri; linarith)
  have hc : 0<(c:ℝ) := (div_pos (by linarith) hri).trans hcl
  have hgap' : ((q:ℝ)-p)/c < sgn s*coordinate (b v) i-sgn s*coordinate (a u) i := by
    have hh : ((q:ℝ)-p)/c < (((q:ℝ)-p)/L/2)*r i := by
      rw [div_lt_iff₀ hc]
      have hm := (div_lt_iff₀ hri).1 hcl
      have hh1 : 0 < (q:ℝ)-p := sub_pos.2 hpq
      have hx : 0 < (((q:ℝ)-p)/L/2) := by positivity
      have hm' := mul_lt_mul_of_pos_left hm hx
      have he : (((q:ℝ)-p)/L/2)*(2*L) = (q:ℝ)-p := by field_simp
      rw [he] at hm'
      nlinarith [hm']
    exact hh.trans hi
  obtain ⟨a₀,ha₀,hb₀⟩ := exists_rat_btwn (show sgn s*coordinate (a u) i <
      sgn s*coordinate (b v) i-((q:ℝ)-p)/c by linarith)
  have hab : |(a₀:ℝ)|≤r i := by
    have h1 := abs_le.1 ((signed_abs s _).symm ▸ coordinate_abs (a u) i)
    have h2 := abs_le.1 ((signed_abs s _).symm ▸ coordinate_abs (b v) i)
    exact abs_le.2 ⟨by linarith [h1.1],by linarith [h2.2,div_pos (sub_pos.2 hpq) hc]⟩
  have hbound : |(p:ℝ)|+|(c:ℝ)| *(r i+|(a₀:ℝ)|)≤C+8*L := by
    have hc' := (lt_div_iff₀ hri).1 hcu
    have hsum : r i+|(a₀:ℝ)|≤2*r i := by linarith
    rw [abs_of_pos hc]
    have hm := mul_le_mul_of_nonneg_left hsum hc.le
    nlinarith [hm,hc']
  have hq' : |(q:ℝ)|≤C+8*L := by linarith
  have haOpen : IsOpen {u' : Baire | sgn s*coordinate (a u') i<(a₀:ℝ)} :=
    isOpen_lt (continuous_const.mul ((coordinate_continuous i).comp ha)) continuous_const
  have hbOpen : IsOpen {v' : Baire | (a₀:ℝ)+((q:ℝ)-p)/c<sgn s*coordinate (b v') i} :=
    isOpen_lt continuous_const (continuous_const.mul ((coordinate_continuous i).comp hb))
  obtain ⟨n,hn⟩ := Baire_prefWord_neighborhood haOpen ha₀
  obtain ⟨m,hm⟩ := Baire_prefWord_neighborhood hbOpen (show (a₀:ℝ)+((q:ℝ)-p)/c<
    sgn s*coordinate (b v) i by linarith)
  exact ⟨n,m,.ramp i s p q c a₀ hbound hq',
    ramp_separates i s hpq.le hc hbound hq'
      (by rintro y ⟨g,hg,rfl⟩; exact (hn hg).le)
      (by rintro z ⟨g,hg,rfl⟩; exact (hm hg).le)⟩

private lemma prefix_append (g : Baire) (n : ℕ) :
    prefWord g (n+1)=prefWord g n++[g n] := by
  change List.ofFn (fun i : Fin (n+1) => g i) = List.ofFn (fun i : Fin n => g i) ++ [g n]
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

/-- Separation on the full analytic sets by an expression of the prior
syntax and a common bound. The recursion below is on failure states,
not an unproved assertion that a tree is well-founded. -/
theorem separate_ranges {ι : Type*} {r : ι→ℝ} (hr : ∀ i, 0<r i)
    (C L : ℝ) (hL : 0<L) (p q : ℚ) (hpq : (p:ℝ)<q)
    (hp : |(p:ℝ)|≤C) (hq : |(q:ℝ)|≤C)
    (a b : Baire→Diagram r) (ha : Continuous a) (hb : Continuous b)
    (hd : ∀ u v, ((q:ℝ)-p)/L≤rho (a u) (b v)) :
    ∃ e : Expr r (C+8*L), Separation e (range a) (range b) p q := by
  classical
  let Good := fun (s t : List ℕ) => ∃ e : Expr r (C+8*L),
    Separation e (a '' cylinder s) (b '' cylinder t) p q
  have merge : ∀ s t, (∀ j k, Good (s++[j]) (t++[k]))→Good s t := by
    intro s t h
    choose f hf using h
    have hh := sep_merge (fun j => a '' cylinder (s++[j]))
      (fun k => b '' cylinder (t++[k])) f hf
    rw [← image_iUnion,← image_iUnion,cylinder_iUnion_children,cylinder_iUnion_children] at hh
    exact ⟨_,hh⟩
  have hn : Good [] [] := by
    by_contra h
    have badChild : ∀ s t, ¬ Good s t → ∃ j k, ¬ Good (s++[j]) (t++[k]) := by
      intro s t hn
      by_contra he
      push Not at he
      exact hn (merge s t he)
    let State := { s : List ℕ × List ℕ // ¬ Good s.1 s.2 }
    let step : State→ℕ×ℕ := fun s =>
      (Classical.choose (badChild s.val.1 s.val.2 s.property),
       Classical.choose (Classical.choose_spec (badChild s.val.1 s.val.2 s.property)))
    have hs : ∀ s : State, ¬ Good (s.val.1++[(step s).1]) (s.val.2++[(step s).2]) :=
      fun s => Classical.choose_spec (Classical.choose_spec (badChild s.val.1 s.val.2 s.property))
    let next : State→State := fun s => ⟨(s.val.1++[(step s).1],s.val.2++[(step s).2]),hs s⟩
    let state : ℕ→State := fun n => Nat.rec ⟨([],[]),h⟩ (fun _ s => next s) n
    let u : Baire := fun n => (step (state n)).1
    let v : Baire := fun n => (step (state n)).2
    have hstate : ∀ n, (state n).val.1=prefWord u n ∧ (state n).val.2=prefWord v n := by
      intro n
      induction n with
      | zero => exact ⟨rfl,rfl⟩
      | succ n ih =>
        change (state n).val.1++[u n]=prefWord u (n+1) ∧
          (state n).val.2++[v n]=prefWord v (n+1)
        rw [prefix_append,prefix_append,ih.1,ih.2]
        exact ⟨rfl,rfl⟩
    obtain ⟨n,m,e,he⟩ := local_ramp hr C L hL p q hpq hp hq a b ha hb u v (hd u v)
    let N := max n m
    have hsub (w : Baire) (k N : ℕ) (hk : k≤N) :
        cylinder (prefWord w N)⊆cylinder (prefWord w k) := by
      intro x hx i
      have hi : i.val<N := by have h1 := i.isLt; simp at h1; omega
      have hh := hx ⟨i.val,by simpa using hi⟩
      simpa [prefWord,List.get_ofFn] using hh
    have hN : Good (prefWord u N) (prefWord v N) := ⟨e,he.1,
      fun y hy => he.2.1 y (image_mono (hsub u n N (le_max_left _ _)) hy),
      fun z hz => he.2.2 z (image_mono (hsub v m N (le_max_right _ _)) hz)⟩
    exact (state N).property ((hstate N).1.symm ▸ (hstate N).2.symm ▸ hN)
  obtain ⟨e,he⟩ := hn
  have heq : cylinder [] = univ := by ext; simp [cylinder]
  refine ⟨e,?_⟩
  simpa [heq] using he

theorem quantitative_analytic_separation {ι : Type*} [Countable ι] {r : ι→ℝ}
    (hr : ∀ i, 0<r i) (C L : ℝ) (hL : 0<L) (p q : ℚ)
    (hpq : (p:ℝ)<q) (hp : |(p:ℝ)|≤C) (hq : |(q:ℝ)|≤C)
    {A Z : Set (Diagram r)} (hA : AnalyticSet A) (hZ : AnalyticSet Z)
    (hd : ∀ y∈A, ∀ z∈Z, ((q:ℝ)-p)/L≤rho y z) :
    ∃ e : Expr r (C+8*L), Separation e A Z p q := by
  rcases hA with hA|⟨a,ha,hA⟩
  · subst A
    exact ⟨.const q (by linarith),fun y => ⟨hpq.le,le_rfl⟩,by simp,fun _ _ => rfl⟩
  rcases hZ with hZ|⟨b,hb,hZ⟩
  · subst Z
    exact ⟨.const p (by linarith),fun y => ⟨le_rfl,hpq.le⟩,fun _ _ => rfl,by simp⟩
  rw [← hA,← hZ] at hd ⊢
  exact separate_ranges hr C L hL p q hpq hp hq a b ha hb
    (fun u v => hd _ (mem_range_self u) _ (mem_range_self v))

def enumeration (α : Type*) [Nonempty α] [Countable α] : ℕ→α :=
  Classical.choose (exists_surjective_nat α)

lemma enumeration_surjective (α : Type*) [Nonempty α] [Countable α] :
    Surjective (enumeration α) := Classical.choose_spec (exists_surjective_nat α)

def Expr.supCountable {ι α : Type*} [Countable α] [Nonempty α]
    {r : ι→ℝ} {B : ℝ} (f : α→Expr r B) : Expr r B :=
  .sup (fun n => f (enumeration α n))

def Expr.infCountable {ι α : Type*} [Countable α] [Nonempty α]
    {r : ι→ℝ} {B : ℝ} (f : α→Expr r B) : Expr r B :=
  .inf (fun n => f (enumeration α n))

private lemma eval_supCountable {ι α : Type*} [Countable α] [Nonempty α]
    {r : ι→ℝ} {B : ℝ} (f : α→Expr r B) (y : Diagram r) :
    (Expr.supCountable f).eval y=⨆ a,(f a).eval y := by
  change sSup (range fun n => (f (enumeration α n)).eval y) = sSup (range fun a => (f a).eval y)
  congr 1
  ext z
  constructor
  · rintro ⟨n,rfl⟩; exact ⟨enumeration α n,rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨n,hn⟩ := enumeration_surjective α a
    exact ⟨n,congrArg (fun a => (f a).eval y) hn⟩

private lemma eval_infCountable {ι α : Type*} [Countable α] [Nonempty α]
    {r : ι→ℝ} {B : ℝ} (f : α→Expr r B) (y : Diagram r) :
    (Expr.infCountable f).eval y=⨅ a,(f a).eval y := by
  change sInf (range fun n => (f (enumeration α n)).eval y) = sInf (range fun a => (f a).eval y)
  congr 1
  ext z
  constructor
  · rintro ⟨n,rfl⟩; exact ⟨enumeration α n,rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨n,hn⟩ := enumeration_surjective α a
    exact ⟨n,congrArg (fun a => (f a).eval y) hn⟩

/-- The diagram representation theorem, before the Vaught transforms.
The input function is Borel on the actual Polish model space and
Lipschitz after applying its continuous diagram map. -/
theorem represent_on_diagrams {X ι : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [Countable ι] {r : ι→ℝ}
    (hr : ∀ i, 0<r i) (D : X→Diagram r) (hD : Continuous D)
    (f : X→ℝ) (hf : Measurable f) (C : ℚ) (hC : 0≤C) (L : ℝ) (hL : 0<L)
    (hb : ∀ x, |f x|≤C)
    (hlip : ∀ x y, |f x-f y|≤L*rho (D x) (D y)) :
    ∃ e : Expr r ((C:ℝ)+8*L), ∀ x, e.eval (D x)=f x := by
  classical
  let Q := Set.Icc (-C) C
  have hQ : Nonempty Q := ⟨⟨-C,le_rfl,by linarith⟩⟩
  let P := fun q : Q => {p : Q // p.val<q.val}
  have hsep : ∀ (q : Q) (p : P q), ∃ e : Expr r ((C:ℝ)+8*L),
      Separation e (D '' {x | f x≤(p.val.val:ℝ)})
        (D '' {x | (q.val:ℝ)≤f x}) p.val.val q.val := by
    intro q p
    have hpq : (p.val.val:ℝ)<q.val := by exact_mod_cast p.property
    have hp : |(p.val.val:ℝ)|≤C := by exact_mod_cast abs_le.2 p.val.property
    have hq : |(q.val:ℝ)|≤C := by exact_mod_cast abs_le.2 q.property
    refine quantitative_analytic_separation hr C L hL p.val.val q.val hpq hp hq
      ((measurableSet_le hf measurable_const).analyticSet.image_of_continuous hD)
      ((measurableSet_le measurable_const hf).analyticSet.image_of_continuous hD) ?_
    rintro y ⟨u,hu,rfl⟩ z ⟨v,hv,rfl⟩
    change f u≤(p.val.val:ℝ) at hu
    change (q.val:ℝ)≤f v at hv
    rw [div_le_iff₀ hL]
    calc
      (q.val:ℝ)-(p.val.val:ℝ) ≤ f v-f u := by linarith
      _ ≤ |f u-f v| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ L*rho (D u) (D v) := hlip _ _
      _ = rho (D u) (D v)*L := mul_comm _ _
  choose H hH using hsep
  let Inn : Q→Expr r ((C:ℝ)+8*L) := fun q => if h : Nonempty (P q) then
    Expr.infCountable (H q)
    else .const q.val (by
      have hq : |(q.val:ℝ)|≤C := by exact_mod_cast abs_le.2 q.property
      linarith)
  have hInn : ∀ q : Q, ∀ x,
      ((q.val:ℝ)≤f x → (Inn q).eval (D x)=q.val) ∧
      ((Inn q).eval (D x)≤f x) := by
    intro q x
    have hqb : |(q.val:ℝ)|≤C := by exact_mod_cast abs_le.2 q.property
    have hxb := abs_le.1 (hb x)
    by_cases hP : Nonempty (P q)
    · let := hP
      have he : (Inn q).eval (D x) = ⨅ p : P q, (H q p).eval (D x) := by
        simp [Inn,hP,eval_infCountable]
      have hbounded := fun p : P q => (hH q p).1 (D x)
      have hbb : BddBelow (range fun p : P q => (H q p).eval (D x)) := ⟨-(C:ℝ),by
        rintro _ ⟨p,rfl⟩
        have hp : -(C:ℝ)≤p.val.val := by exact_mod_cast p.val.property.1
        exact hp.trans (hbounded p).1⟩
      have heq : (q.val:ℝ)≤f x → (Inn q).eval (D x)=q.val := by
        intro hx
        rw [he]
        have hh : ∀ p : P q, (H q p).eval (D x)=q.val :=
          fun p => (hH q p).2.2 _ ⟨x,hx,rfl⟩
        simp [hh]
      refine ⟨heq,?_⟩
      by_cases hqx : (q.val:ℝ)≤f x
      · rw [heq hqx]; exact hqx
      · by_contra hn
        have hq' : f x<q.val := lt_of_not_ge hqx
        have hval : f x < (Inn q).eval (D x) := lt_of_not_ge hn
        obtain ⟨p,hpx,hpq⟩ := exists_rat_btwn (lt_min hq' hval)
        have hp1 : -C≤p := by exact_mod_cast (hxb.1.trans hpx.le)
        have hp2 : p<q.val := by exact_mod_cast hpq.trans_le (min_le_left _ _)
        let p' : P q := ⟨⟨p,hp1,hp2.le.trans q.property.2⟩,hp2⟩
        have hle := ciInf_le hbb p'
        have hHp : (H q p').eval (D x)=p := (hH q p').2.1 _ ⟨x,hpx.le,rfl⟩
        rw [← he,hHp] at hle
        exact (not_le_of_gt (hpq.trans_le (min_le_right _ _))) hle
    · have he : (Inn q).eval (D x)=q.val := by simp [Inn,hP,Expr.eval]
      have hq' : q.val = -C := by
        by_contra hn
        have hh : -C<q.val := lt_of_le_of_ne q.property.1 (Ne.symm hn)
        exact hP ⟨⟨⟨-C,le_rfl,by linarith⟩,hh⟩⟩
      exact ⟨fun _ => he,by rw [he,hq']; simpa using hxb.1⟩
  let e := Expr.supCountable Inn
  refine ⟨e,?_⟩
  intro x
  have he : e.eval (D x)=⨆ q : Q,(Inn q).eval (D x) := eval_supCountable _ _
  have hsupb : BddAbove (range fun q : Q => (Inn q).eval (D x)) :=
    ⟨f x,by rintro _ ⟨q,rfl⟩; exact (hInn q x).2⟩
  have hf' := abs_le.1 (hb x)
  apply le_antisymm
  · rw [he]; exact ciSup_le (fun q => (hInn q x).2)
  · by_contra hn
    have hn' : e.eval (D x)<f x := lt_of_not_ge hn
    let q0 : Q := ⟨-C,le_rfl,by linarith⟩
    have hq0 : (Inn q0).eval (D x)=-(C:ℝ) := by
      have h0 : (q0.val:ℝ)≤f x := by simpa [q0] using hf'.1
      simpa [q0] using (hInn q0 x).1 h0
    have hlow := le_ciSup hsupb q0
    rw [← he,hq0] at hlow
    obtain ⟨q,hql,hqu⟩ := exists_rat_btwn hn'
    have h1 : -C≤q := by exact_mod_cast hlow.trans hql.le
    have h2 : q≤C := by exact_mod_cast hqu.le.trans hf'.2
    let q' : Q := ⟨q,h1,h2⟩
    have hh := le_ciSup hsupb q'
    have hi := (hInn q' x).1 hqu.le
    rw [← he,hi] at hh
    exact (not_le_of_gt hql) hh

#print axioms quantitative_analytic_separation
#print axioms represent_on_diagrams


end
end QuantitativeRepresentation
