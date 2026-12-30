import Cohomology

namespace TangentCone
open Lean.Grind Std
variable {R : Type} [Semiring R]

/-- Finite coefficient sum. Only finitely many indices contribute to
each coefficient of a formal power series product. -/
def coeffSum (n : Nat) (f : Nat → R) : R :=
  ((List.range n).map f).sum

theorem coeffSum_congr (n : Nat) {f g : Nat → R} (h : ∀ j,j<n → f j=g j) :
    coeffSum n f=coeffSum n g := by
  unfold coeffSum
  congr 1
  apply List.map_congr_left
  intro a ha
  exact h a (List.mem_range.mp ha)

theorem coeffSum_zero (n : Nat) :
    coeffSum n (fun _ => (0:R))=0 := by
  unfold coeffSum
  induction List.range n with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; grind

theorem list_zero_sum (l : List Nat) : (l.map (fun _ => (0:R))).sum=0 := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.map_cons,List.sum_cons,ih]; grind

theorem coeffSum_single {n k : Nat} (hk : k<n) (a : R) :
    coeffSum n (fun j => if j=k then a else 0)=a := by
  unfold coeffSum
  have h : (List.range n).Nodup := List.nodup_range
  have hm : k∈List.range n := List.mem_range.mpr hk
  generalize List.range n=l at h hm
  induction l with
  | nil => simp at hm
  | cons j l ih =>
    have hn := List.nodup_cons.mp h
    simp only [List.map_cons,List.sum_cons]
    by_cases hj : j=k
    · subst j
      have he : (l.map fun j => if j=k then a else 0) = l.map (fun _ => (0:R)) := by
        apply List.map_congr_left
        intro j hj
        have hh : j≠k := fun e => hn.1 (e ▸ hj)
        simp [hh]
      rw [he,ite_eq_left rfl,list_zero_sum]; grind
    · rw [ite_eq_right hj,ih hn.2 (by
        rcases List.mem_cons.mp hm with h | h
        · exact False.elim (hj h.symm)
        · exact h)]; grind

namespace Generators
variable {e : Nat} (S : Generators e)

abbrev Series (R : Type) := Nat → R

/-- A semigroup power series in the d-th filtration. The d=0 case is
exactly the coefficient support in the numerical semigroup. -/
def Filtered (d : Nat) (f : Series R) : Prop :=
  ∀ n,f n≠0 → S.Representable n ∧ d≤S.ord n

def ExactDegree (d : Nat) (f : Series R) : Prop :=
  ∀ n,f n≠0 → S.Representable n ∧ S.ord n=d

def convolution (a b : Series R) : Series R :=
  fun n => coeffSum (n+1) (fun j => a j*b (n-j))

theorem convolution_filtered {d k : Nat} {a b : Series R}
    (ha : S.Filtered d a) (hb : S.Filtered k b) :
    S.Filtered (d+k) (convolution a b) := by
  intro n h
  by_cases H : S.Representable n ∧ d+k≤S.ord n
  · exact H
  · exfalso; apply h
    unfold convolution
    rw [coeffSum_congr (n+1) (g:=fun _ => 0) ?_,coeffSum_zero]
    intro j hj
    by_cases hj' : a j=0
    · rw [hj']; grind
    · by_cases hk' : b (n-j)=0
      · rw [hk']; grind
      · have ha' := ha j hj'
        have hb' := hb (n-j) hk'
        have he : j+(n-j)=n := by omega
        have ho := S.ord_add ha'.1 hb'.1
        rw [he] at ho
        exact False.elim (H ⟨he ▸ S.rep_add ha'.1 hb'.1,by omega⟩)

noncomputable def grade (d : Nat) (a : Series R) : Series R := by
  classical
  exact fun n => if S.Representable n ∧ S.ord n=d then a n else 0

theorem grade_exact (d : Nat) (a : Series R) : S.ExactDegree d (S.grade d a) := by
  intro n h
  by_cases hn : S.Representable n ∧ S.ord n=d
  · exact hn
  · exact False.elim (h (by simp [grade,hn]))

theorem exact_filtered {d : Nat} {a : Series R} (h : S.ExactDegree d a) :
    S.Filtered d a := fun n hn => ⟨(h n hn).1,Nat.le_of_eq (h n hn).2.symm⟩

theorem grade_id {d : Nat} {a : Series R} (h : S.ExactDegree d a) :
    S.grade d a=a := by
  funext n
  by_cases hn : S.Representable n ∧ S.ord n=d
  · simp [grade,hn]
  · have hz : a n=0 := by
      by_cases he : a n=0
      · exact he
      · exact False.elim (hn (h n he))
    simp [grade,hn,hz]

theorem degree_bound {d : Nat} {a : Series R} (h : S.ExactDegree d a)
    {n : Nat} (hn : a n≠0) : n≤S.maxGen*d := by
  obtain ⟨hr,ho⟩ := h n hn
  obtain ⟨w,hw,hl⟩ := S.ord_witness hr
  rw [← hw,← ho,← hl]
  exact S.weight_upper w

/-- Only exact initial degrees can contribute to a coefficient of degree
d+k. All deeper terms disappear automatically. -/
theorem grade_convolution {d k : Nat} {a b : Series R}
    (ha : S.Filtered d a) (hb : S.Filtered k b) :
    S.grade (d+k) (convolution a b)=
      S.grade (d+k) (convolution (S.grade d a) (S.grade k b)) := by
  classical
  funext n
  by_cases hn : S.Representable n ∧ S.ord n=d+k
  · simp only [grade,hn,convolution]
    apply coeffSum_congr
    intro j hj
    by_cases hja : a j=0
    · simp only [hja,ite_self,Semiring.zero_mul]
    · by_cases hjb : b (n-j)=0
      · simp only [hjb,ite_self,Semiring.mul_zero]
      · have h₁ := ha j hja
        have h₂ := hb (n-j) hjb
        have ho := S.ord_add h₁.1 h₂.1
        rw [show j+(n-j)=n by omega,hn.2] at ho
        have e₁ : S.ord j=d := by omega
        have e₂ : S.ord (n-j)=k := by omega
        simp [h₁.1,h₂.1,e₁,e₂]
  · simp [grade,hn]

/-- The degree-d piece is the actual quotient of the filtered series
by equality modulo the next filtration (expressed coefficientwise). -/
abbrev FilteredSeries (d : Nat) := {a : Series R // S.Filtered d a}
abbrev DegreeSeries (d : Nat) := {a : Series R // S.ExactDegree d a}

def filtrationSetoid (d : Nat) : Setoid (S.FilteredSeries (R:=R) d) where
  r a b := S.grade d a.val=S.grade d b.val
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h h' => h.trans h'⟩

abbrev GradedPiece (d : Nat) := Quotient (S.filtrationSetoid (R:=R) d)

noncomputable def initialForm (d : Nat) : S.GradedPiece (R:=R) d → S.DegreeSeries (R:=R) d :=
  Quotient.lift (fun a => ⟨S.grade d a.val,S.grade_exact d a.val⟩)
    (fun _ _ h => Subtype.ext h)

def liftDegree (d : Nat) (a : S.DegreeSeries (R:=R) d) : S.GradedPiece (R:=R) d :=
  Quotient.mk _ ⟨a.val,S.exact_filtered a.property⟩

theorem graded_inverse (d : Nat) :
    (∀ a : S.DegreeSeries (R:=R) d,S.initialForm d (S.liftDegree d a)=a) ∧
    (∀ a : S.GradedPiece (R:=R) d,S.liftDegree d (S.initialForm d a)=a) := by
  constructor
  · intro a
    apply Subtype.ext
    exact S.grade_id a.property
  · intro a
    induction a using Quotient.ind with
    | _ a =>
      apply Quotient.sound
      exact S.grade_id (S.grade_exact _ _)

noncomputable def gradedProduct (d k : Nat) (a : S.GradedPiece (R:=R) d)
    (b : S.GradedPiece (R:=R) k) : S.GradedPiece (R:=R) (d+k) :=
  Quotient.liftOn₂ a b (fun a b => Quotient.mk _ ⟨convolution a.val b.val,
    S.convolution_filtered a.property b.property⟩) (by
      intro a b a' b' ha hb
      apply Quotient.sound
      change S.grade (d+k) (convolution a.val b.val)=
        S.grade (d+k) (convolution a'.val b'.val)
      change S.grade d a.val=S.grade d a'.val at ha
      change S.grade k b.val=S.grade k b'.val at hb
      rw [S.grade_convolution a.property b.property,S.grade_convolution a'.property b'.property,ha,hb])

theorem initial_product (d k : Nat) (a : S.GradedPiece (R:=R) d)
    (b : S.GradedPiece (R:=R) k) :
    (S.initialForm (d+k) (S.gradedProduct d k a b)).val =
      S.grade (d+k) (convolution (S.initialForm d a).val (S.initialForm k b).val) := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b => exact S.grade_convolution a.property b.property

/-- Monomial in a formal power series, with arbitrary coefficient. -/
def monomial (n : Nat) (a : R) : Series R :=
  fun j => if j=n then a else 0

theorem monomial_degree {s d : Nat} (hr : S.Representable s) (h : S.ord s=d) (a : R) :
    S.ExactDegree d (monomial s a) := by
  intro j hj
  by_cases e : j=s
  · subst j; exact ⟨hr,h⟩
  · exact False.elim (hj (by simp [monomial,e]))

theorem convolution_monomial (s t : Nat) (a b : R) :
    convolution (monomial s a) (monomial t b)=monomial (s+t) (a*b) := by
  funext n
  unfold convolution
  by_cases hn : n=s+t
  · subst n
    rw [coeffSum_congr _ (g:=fun j => if j=s then a*b else 0) ?_,
      coeffSum_single (by omega) (a*b)]
    · simp [monomial]
    · intro j hj
      by_cases hj' : j=s
      · subst j; simp [monomial]
      · simp [monomial,hj',Semiring.zero_mul]
  · rw [coeffSum_congr _ (g:=fun _ => 0) ?_,coeffSum_zero]
    · simp [monomial,hn]
    · intro j hj
      by_cases hj' : j=s
      · subst j
        have h : n-s≠t := by omega
        simp [monomial,h,Semiring.mul_zero]
      · simp [monomial,hj',Semiring.zero_mul]

/-- Exact monomial multiplication in the actual associated graded pieces,
including the zero product when the order jumps. -/
theorem graded_monomial_product {s t : Nat} (hs : S.Representable s)
    (ht : S.Representable t) (a b : R) :
    S.grade (S.ord s+S.ord t) (convolution (monomial s a) (monomial t b)) =
      match S.monMul s t with
      | none => fun _ => 0
      | some n => monomial n (a*b) := by
  rw [convolution_monomial]
  unfold monMul
  by_cases h : S.ord (s+t)=S.ord s+S.ord t
  · simp only [h,ite_true]
    exact S.grade_id (S.monomial_degree (S.rep_add hs ht) h (a*b))
  · simp only [h,ite_false]
    funext n
    by_cases hn : n=s+t
    · subst n; simp [grade,h]
    · simp [grade,monomial,hn]

/-- All coefficients in m^d are precisely those supported where a
word of length d can be split off. -/
def HasLength (d a : Nat) : Prop := ∃ w : Word e,S.weight w=a ∧ w.length=d

theorem split_word (w : Word e) {d : Nat} (h : d≤w.length) :
    ∃ u v : Word e,w=u++v ∧ u.length=d := by
  exact ⟨w.take d,w.drop d,(List.take_append_drop d w).symm,by simp [Nat.min_eq_left h]⟩

theorem filtration_split {d n : Nat} (hr : S.Representable n) (h : d≤S.ord n) :
    ∃ a,a≤n ∧ S.HasLength d a ∧ S.Representable (n-a) := by
  obtain ⟨w,hw,hl⟩ := S.ord_witness hr
  obtain ⟨u,v,he,hu⟩ := split_word w (hl ▸ h)
  rw [he,S.weight_append] at hw
  refine ⟨S.weight u,by omega,⟨u,rfl,hu⟩,⟨v,by omega⟩⟩

theorem length_bound {d a : Nat} (h : S.HasLength d a) : a≤S.maxGen*d := by
  obtain ⟨w,hw,hl⟩ := h
  rw [← hw,← hl]
  exact S.weight_upper w

def shift (a : Nat) (f : Series R) : Series R :=
  fun n => if a≤n then f (n-a) else 0

theorem monomial_shift (a : Nat) (f : Series R) :
    convolution (monomial a (1:R)) f=shift a f := by
  funext n
  unfold convolution shift
  by_cases h : a≤n
  · rw [ite_eq_left h,coeffSum_congr _ (g:=fun j => if j=a then f (n-a) else 0) ?_,
      coeffSum_single (by omega)]
    intro j hj
    by_cases he : j=a
    · subst j; simp [monomial,Semiring.one_mul]
    · simp [monomial,he,Semiring.zero_mul]
  · rw [ite_eq_right h,coeffSum_congr _ (g:=fun _ => 0) ?_,coeffSum_zero]
    intro j hj
    have he : j≠a := by omega
    simp [monomial,he,Semiring.zero_mul]

/-- Concrete finite expression for the d-th power of the generator
monomial ideal: finite sum of t^a times semigroup series, with each
t^a a product of exactly d generating monomials. The bound lists
every possible exponent of such a product. -/
def IdealPower (d : Nat) (f : Series R) : Prop :=
  ∃ g : Nat → Series R,
    (∀ a,S.Filtered 0 (g a)) ∧
    (∀ a,¬ S.HasLength d a → ∀ r,g a r=0) ∧
    (∀ n,f n=coeffSum (S.maxGen*d+1) (fun a => shift a (g a) n))

theorem filtered_idealPower (d : Nat) (f : Series R) :
    S.Filtered d f ↔ S.IdealPower d f := by
  classical
  constructor
  · intro hf
    let chooseA : Nat → Nat := fun n =>
      if h : f n≠0 then Classical.choose (S.filtration_split (hf n h).1 (hf n h).2) else 0
    have hchoose (n : Nat) (h : f n≠0) :
        chooseA n≤n ∧ S.HasLength d (chooseA n) ∧ S.Representable (n-chooseA n) := by
      dsimp [chooseA]
      rw [dite_eq_left h]
      exact Classical.choose_spec (S.filtration_split (hf n h).1 (hf n h).2)
    let g : Nat → Series R := fun a r =>
      if S.HasLength d a ∧ S.Representable r ∧ chooseA (a+r)=a then f (a+r) else 0
    refine ⟨g,?_,?_,?_⟩
    · intro a r hr
      by_cases he : S.HasLength d a ∧ S.Representable r ∧ chooseA (a+r)=a
      · exact ⟨he.2.1,Nat.zero_le _⟩
      · exact False.elim (hr (by simp [g,he]))
    · intro a ha r
      simp [g,ha]
    · intro n
      by_cases hn : f n=0
      · rw [hn,coeffSum_congr _ (g:=fun _ => 0) ?_,coeffSum_zero]
        intro a _
        by_cases ha : a≤n
        · have he : a+(n-a)=n := by omega
          simp [shift,ha,g,he,hn]
        · simp [shift,ha]
      · have hA := hchoose n hn
        have hB := S.length_bound hA.2.1
        rw [coeffSum_congr _ (g:=fun a => if a=chooseA n then f n else 0) ?_,
          coeffSum_single (by omega)]
        intro a _
        by_cases ha : a=chooseA n
        · subst a
          have he : chooseA n+(n-chooseA n)=n := by omega
          simp [shift,hA.1,g,he,hA.2.1,hA.2.2]
        · by_cases hle : a≤n
          · have he : a+(n-a)=n := by omega
            have hne : chooseA n≠a := fun h => ha h.symm
            simp [shift,hle,g,he,ha,hne]
          · simp [shift,hle,ha]
  · rintro ⟨g,hg,hzero,he⟩ n hn
    by_cases h : S.Representable n ∧ d≤S.ord n
    · exact h
    · exfalso; apply hn
      rw [he,coeffSum_congr _ (g:=fun _ => 0) ?_,coeffSum_zero]
      intro a _
      by_cases ha : a≤n
      · by_cases ha' : S.HasLength d a
        · by_cases hr : g a (n-a)=0
          · simp [shift,ha,hr]
          · have hr' := (hg a (n-a) hr).1
            obtain ⟨w,hw,hl⟩ := ha'
            have hrep : S.Representable a := ⟨w,hw⟩
            have hd := S.ord_upper w hw
            have ho := S.ord_add hrep hr'
            have han : a+(n-a)=n := by omega
            rw [han] at ho
            exact False.elim (h ⟨han ▸ S.rep_add hrep hr',by omega⟩)
        · simp [shift,ha,hzero a ha']
      · simp [shift,ha]

#print axioms convolution_filtered
#print axioms graded_inverse
#print axioms initial_product
#print axioms graded_monomial_product
#print axioms filtered_idealPower
end Generators
end TangentCone
