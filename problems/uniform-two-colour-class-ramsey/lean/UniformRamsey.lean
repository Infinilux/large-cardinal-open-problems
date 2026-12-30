import Std

/-! Uniform comparison of separated finite blocks, the combinatorial
core of Enayat's Question 7.2. The ambient relation and arity are
parameters; no sequence of successively chosen homogeneous classes is used. -/

namespace UniformRamsey
universe u v w a b

structure Block {α : Type u} (R : α → α → Prop) (n : Nat) where
  points : List α
  length_eq : points.length = n
  increasing : points.Pairwise R

namespace Block
variable {α : Type u} {R : α → α → Prop} {n m : Nat}

theorem ext {s t : Block R n} (h : s.points = t.points) : s = t := by
  cases s
  cases t
  cases h
  rfl

def Inside (H : α → Prop) (b : Block R n) : Prop :=
  ∀ x ∈ b.points, H x

def Separated (s : Block R n) (t : Block R m) : Prop :=
  ∀ x ∈ s.points, ∀ y ∈ t.points, R x y

def join (s : Block R n) (t : Block R m) (h : s.Separated t) : Block R (n+m) where
  points := s.points ++ t.points
  length_eq := by simp [s.length_eq,t.length_eq]
  increasing := List.pairwise_append.mpr ⟨s.increasing,t.increasing,h⟩

def left (b : Block R (n+m)) : Block R n where
  points := b.points.take n
  length_eq := by rw [List.length_take,b.length_eq]; omega
  increasing := List.Pairwise.sublist (List.take_sublist n b.points) b.increasing

def right (b : Block R (n+m)) : Block R m where
  points := b.points.drop n
  length_eq := by rw [List.length_drop,b.length_eq]; omega
  increasing := List.Pairwise.sublist (List.drop_sublist n b.points) b.increasing

@[simp] theorem left_join (s : Block R n) (t : Block R m) (h : s.Separated t) :
    left (join s t h) = s := by
  apply ext
  change List.take n (s.points ++ t.points) = s.points
  have hl := s.length_eq
  rw [List.take_append_of_le_length (by omega : n ≤ s.points.length)]
  exact List.take_of_length_le (by omega)

@[simp] theorem right_join (s : Block R n) (t : Block R m) (h : s.Separated t) :
    right (join s t h) = t := by
  apply ext
  change List.drop n (s.points ++ t.points) = t.points
  rw [List.drop_append, List.drop_of_length_le (by have := s.length_eq; omega : s.points.length ≤ n)]
  simp [s.length_eq]

theorem join_inside {H : α → Prop} {s : Block R n} {t : Block R m}
    (hs : s.Inside H) (ht : t.Inside H) (h : s.Separated t) :
    (join s t h).Inside H := by
  intro x hx
  rcases List.mem_append.mp hx with hh | hh
  · exact hs x hh
  · exact ht x hh

theorem halves_inside {H : α → Prop} {b : Block R (n+m)} (h : b.Inside H) :
    (left b).Inside H ∧ (right b).Inside H :=
  ⟨fun x hx => h x (List.mem_of_mem_take hx), fun x hx => h x (List.mem_of_mem_drop hx)⟩

theorem split_join (b : Block R (n+m)) (h : (left b).Separated (right b)) :
    join (left b) (right b) h = b := by
  apply ext
  exact List.take_append_drop n b.points

end Block

variable {α : Type u} {R : α → α → Prop}

/-- The exact needed largeness property: a fresh point above any finite set.
For a linear order with no greatest point, an unbounded subset has this property. -/
def Large (R : α → α → Prop) (H : α → Prop) : Prop :=
  ∀ l : List α, ∃ z, H z ∧ ∀ x ∈ l, R x z

def Cofinal (R : α → α → Prop) (H : α → Prop) : Prop :=
  ∀ x, ∃ z, H z ∧ R x z

theorem cofinal_of_large {H : α → Prop} (h : Large R H) : Cofinal R H := by
  intro x
  obtain ⟨z,hz,habove⟩ := h [x]
  exact ⟨z,hz,habove x (by simp)⟩

/-- For the strict order of ordinals, finite-bound largeness is exactly
unboundedness. This proof works for any nonempty strict linear order. -/
theorem large_of_cofinal {H : α → Prop} (hne : Nonempty α)
    (ht : ∀ a b c, R a b → R b c → R a c)
    (hlin : ∀ a b, a = b ∨ R a b ∨ R b a)
    (h : Cofinal R H) : Large R H := by
  intro l
  induction l with
  | nil =>
    obtain ⟨a⟩ := hne
    obtain ⟨z,hz,_⟩ := h a
    exact ⟨z,hz,by simp⟩
  | cons a l ih =>
    obtain ⟨z,hz,habove⟩ := ih
    rcases hlin a z with he | he | he
    · subst a
      obtain ⟨w,hw,htw⟩ := h z
      refine ⟨w,hw,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with h' | h'
      · subst x; exact htw
      · exact ht _ _ _ (habove x h') htw
    · exact ⟨z,hz,fun x hx => (List.mem_cons.mp hx).elim (fun h' => h' ▸ he) (habove x)⟩
    · obtain ⟨w,hw,htw⟩ := h a
      refine ⟨w,hw,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with h' | h'
      · subst x; exact htw
      · exact ht _ _ _ (ht _ _ _ (habove x h') he) htw

/-- Construct one finite block above all points of the given finite list.
All selections have finite length, with no need to choose a family of classes. -/
theorem block_above {H : α → Prop} (h : Large R H) (n : Nat) (l : List α) :
    ∃ b : Block R n, b.Inside H ∧ ∀ x ∈ l, ∀ y ∈ b.points, R x y := by
  induction n generalizing l with
  | zero =>
    exact ⟨⟨[],rfl,by simp⟩,by simp [Block.Inside],by simp⟩
  | succ n ih =>
    obtain ⟨z,hz,hzAbove⟩ := h l
    obtain ⟨b,hb,hAbove⟩ := ih (z::l)
    have hb' : List.Pairwise R (z::b.points) := List.pairwise_cons.mpr
      ⟨hAbove z (by simp),b.increasing⟩
    refine ⟨⟨z::b.points,by simp [b.length_eq],hb'⟩, ?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with he | he
      · subst x; exact hz
      · exact hb x he
    · intro x hx y hy
      rcases List.mem_cons.mp hy with he | he
      · subst y; exact hzAbove x hx
      · exact hAbove x (by simp [hx]) y he

/-- A set-finite sequence of successive blocks in a single large class. -/
theorem many_blocks {H : α → Prop} (h : Large R H) (n k : Nat) :
    ∃ L : List (Block R n), L.length = k ∧
      (∀ b ∈ L, b.Inside H) ∧ L.Pairwise Block.Separated := by
  induction k with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨L,hL,hH,hsep⟩ := ih
    obtain ⟨b,hb,hAbove⟩ := block_above h n (L.flatMap Block.points)
    refine ⟨L++[b],by simp [hL],?_,?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · exact hH t ht
      · simp at ht
        subst t
        exact hb
    · apply List.pairwise_append.mpr
      refine ⟨hsep,by simp,?_⟩
      intro s hs t ht
      simp at ht
      subst t
      intro x hx y hy
      exact hAbove x (List.mem_flatMap.mpr ⟨s,hs,hx⟩) y hy

def Homogeneous {n : Nat} {C : Type v} (H : α → Prop) (f : Block R n → C) : Prop :=
  ∀ s t, s.Inside H → t.Inside H → f s = f t

def Ramsey (R : α → α → Prop) (n : Nat) (C : Type v) : Prop :=
  ∀ f : Block R n → C, ∃ H, Large R H ∧ Homogeneous H f

/-- The one comparison coloring: equality of the colors of the two halves.
It is a single definition, uniform in n and in the color type. -/
noncomputable def unequalColor {C : Type v} (a b : C) : Bool := by
  classical
  exact if a = b then false else true

@[simp] theorem unequalColor_true {C : Type v} (a b : C) :
    unequalColor a b = true ↔ a ≠ b := by
  classical
  by_cases h : a = b <;> simp [unequalColor,h]

@[simp] theorem unequalColor_false {C : Type v} (a b : C) :
    unequalColor a b = false ↔ a = b := by
  classical
  by_cases h : a = b <;> simp [unequalColor,h]

noncomputable def compareColor {n : Nat} {C : Type v} (f : Block R n → C) :
    Block R (n+n) → Bool :=
  fun b => unequalColor (f (Block.left b)) (f (Block.right b))

/-- On a homogeneous H, a true comparison color separates all successive
blocks, and a false one makes their colors equal. -/
theorem compare_on_blocks {n : Nat} {C : Type v} {f : Block R n → C} {H : α → Prop}
    (hh : Homogeneous H (compareColor f)) {s t : Block R n}
    (hs : s.Inside H) (ht : t.Inside H) (hst : s.Separated t)
    {b : Block R (n+n)} (hb : b.Inside H) :
    unequalColor (f s) (f t) = compareColor f b := by
  classical
  have h := hh (Block.join s t hst) b (Block.join_inside hs ht hst) hb
  simpa [compareColor] using h

/-- A zero comparison color throughout H determines all block colors by
comparison to one common block above both. -/
theorem homogeneous_of_zero {n : Nat} {C : Type v} {f : Block R n → C} {H : α → Prop}
    (hH : Large R H) (hzero : ∀ b, b.Inside H → compareColor f b = false) :
    Homogeneous H f := by
  intro s t hs ht
  obtain ⟨v,hv,hAbove⟩ := block_above hH n (s.points++t.points)
  have hsv : s.Separated v := fun x hx y hy => hAbove x (by simp [hx]) y hy
  have htv : t.Separated v := fun x hx y hy => hAbove x (by simp [hx]) y hy
  have h1 := hzero (Block.join s v hsv) (Block.join_inside hs hv hsv)
  have h2 := hzero (Block.join t v htv) (Block.join_inside ht hv htv)
  simp [compareColor] at h1 h2
  exact h1.trans h2.symm

/-- A separated chain indexed by a type that cannot inject into the color
set rules out the unequal comparison color. This is the form used by the
Hartogs argument for arbitrary set-sized colors. -/
theorem homogeneous_of_large_chain {n : Nat} {C : Type v} {I : Type w}
    {f : Block R n → C} {H : α → Prop} (hH : Large R H)
    (hh : Homogeneous H (compareColor f))
    (chain : I → Block R n) (hchain : ∀ i, (chain i).Inside H)
    (hsep : ∀ i j, i ≠ j → (chain i).Separated (chain j) ∨ (chain j).Separated (chain i))
    (hno : ¬ ∃ g : I → C, Function.Injective g) : Homogeneous H f := by
  classical
  have hzero (b : Block R (n+n)) (hb : b.Inside H) : compareColor f b = false := by
    cases hc : compareColor f b
    · rfl
    · exfalso
      apply hno
      refine ⟨fun i => f (chain i),?_⟩
      intro i j he
      by_cases hij : i = j
      · exact hij
      · rcases hsep i j hij with hij' | hij'
        · have h := compare_on_blocks hh (hchain i) (hchain j) hij' hb
          rw [hc] at h
          have hn := (unequalColor_true _ _).mp h
          exact False.elim (hn he)
        · have h := compare_on_blocks hh (hchain j) (hchain i) hij' hb
          rw [hc] at h
          exact False.elim (((unequalColor_true _ _).mp h) he.symm)
  exact homogeneous_of_zero hH hzero

/-- Hartogs formulation: if each large H supplies a chain of size not
injecting into C, two colors at arity 2n imply C-colors at arity n. -/
theorem arbitrary_color_reduction {n : Nat} {C : Type v} {I : Type w}
    (h2 : Ramsey R (n+n) Bool)
    (hsupply : ∀ H, Large R H → ∃ chain : I → Block R n,
      (∀ i, (chain i).Inside H) ∧
      (∀ i j, i ≠ j → (chain i).Separated (chain j) ∨ (chain j).Separated (chain i)))
    (hno : ¬ ∃ g : I → C, Function.Injective g) :
    Ramsey R n C := by
  intro f
  obtain ⟨H,hH,hh⟩ := h2 (compareColor f)
  obtain ⟨chain,hchain,hsep⟩ := hsupply H hH
  exact ⟨H,hH,homogeneous_of_large_chain hH hh chain hchain hsep hno⟩

/-- Set-length recursion from stagewise bounds: independently of the color
function, build a long successive chain in a *single* large predicate.
The bound premise corresponds to taking a supremum of the preceding
set-many blocks in the ordinal-class argument. -/
theorem separated_chain_of_bounds {n : Nat} {I : Type w} {H : α → Prop} (Q : I → I → Prop)
    (hw : WellFounded Q)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hH : Large R H)
    (hbound : ∀ i (prev : ∀ j, Q j i → Block R n),
      ∃ z, ∀ j (hj : Q j i), ∀ x ∈ (prev j hj).points, R x z) :
    ∃ chain : I → Block R n, (∀ i, (chain i).Inside H) ∧
      ∀ i j, Q i j → (chain i).Separated (chain j) := by
  classical
  have step (i : I) (prev : ∀ j, Q j i → Block R n) :
      ∃ b : Block R n, b.Inside H ∧ ∀ j (hj : Q j i), (prev j hj).Separated b := by
    obtain ⟨z,hz⟩ := hbound i prev
    obtain ⟨b,hb,hAbove⟩ := block_above hH n [z]
    refine ⟨b,hb,?_⟩
    intro j hj x hx y hy
    exact htrans _ _ _ (hz j hj x hx) (hAbove z (by simp) y hy)
  let F : (i : I) → ((j : I) → Q j i → Block R n) → Block R n :=
    fun i prev => Classical.choose (step i prev)
  let chain := hw.fix F
  have hstep (i : I) :
      (chain i).Inside H ∧ ∀ j, Q j i → (chain j).Separated (chain i) := by
    have he : chain i = F i (fun j _ => chain j) := hw.fix_eq F i
    rw [he]
    exact Classical.choose_spec (step i (fun j _ => chain j))
  exact ⟨chain,fun i => (hstep i).1,fun i j h => (hstep j).2 i h⟩

/-- Arbitrary set-sized colors from a wellordered obstruction type, given
only stagewise bounds. This proves the long-block argument itself rather
than assuming that the chain already exists. -/
theorem hartogs_color_reduction {n : Nat} {C : Type v} {I : Type w}
    (Q : I → I → Prop) (hw : WellFounded Q)
    (hlinear : ∀ i j, i ≠ j → Q i j ∨ Q j i)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hbound : ∀ i (prev : ∀ j, Q j i → Block R n),
      ∃ z, ∀ j (hj : Q j i), ∀ x ∈ (prev j hj).points, R x z)
    (hno : ¬ ∃ g : I → C, Function.Injective g)
    (h2 : Ramsey R (n+n) Bool) : Ramsey R n C := by
  apply arbitrary_color_reduction h2 _ hno
  intro H hH
  obtain ⟨chain,hchain,hsep⟩ := separated_chain_of_bounds Q hw htrans hH hbound
  refine ⟨chain,hchain,?_⟩
  intro i j hij
  exact (hlinear i j hij).elim (fun h => Or.inl (hsep i j h)) (fun h => Or.inr (hsep j i h))

/-- The ordinary finite-color form uses only m+1 successive finite blocks. -/
theorem finite_color_reduction (n m : Nat) (h2 : Ramsey R (n+n) Bool) :
    Ramsey R n (Fin m) := by
  classical
  intro f
  obtain ⟨H,hH,hh⟩ := h2 (compareColor f)
  have hzero (b : Block R (n+n)) (hb : b.Inside H) : compareColor f b = false := by
    cases hc : compareColor f b
    · rfl
    · exfalso
      obtain ⟨L,hL,hIn,hsep⟩ := many_blocks hH n (m+1)
      have hd : (L.map f).Nodup := by
        unfold List.Nodup
        rw [List.pairwise_map]
        apply hsep.imp_of_mem
        intro s t hs ht hst
        have he := compare_on_blocks hh (hIn s hs) (hIn t ht) hst hb
        rw [hc] at he
        exact (unequalColor_true _ _).mp he
      have hbound := hd.length_le_of_subset (l₂ := List.finRange m)
        (fun x _ => List.mem_finRange x)
      simp [hL] at hbound
      omega
  exact ⟨H,hH,homogeneous_of_zero hH hzero⟩

/-- Uniform in ALL natural arities and finite color counts. The converse
uses the two-element equivalence between Bool and Fin 2. -/
theorem uniform_equivalence :
    (∀ n, Ramsey R n Bool) ↔ (∀ n m, Ramsey R n (Fin m)) := by
  constructor
  · intro h n m
    exact finite_color_reduction n m (h (n+n))
  · intro h n f
    let g : Block R n → Fin 2 := fun b => if f b then 1 else 0
    obtain ⟨H,hH,hg⟩ := h n 2 g
    refine ⟨H,hH,?_⟩
    intro s t hs ht
    have he := hg s t hs ht
    cases h1 : f s <;> cases h2 : f t <;> simp_all [g]


/-! A class-model interface. Here the arities form an arbitrary type N,
not Lean's standard natural numbers. The proof does not recurse on N.
Only the required comprehension/collection operations are postulated in
the interface; constructing a model of GBC is not part of this file. -/
namespace Internal

variable {N : Type u} {B : N → Type v} {K : Type w}

structure Blocks (N : Type u) (B : N → Type v) (K : Type w) where
  double : N → N
  large : K → Prop
  inside : ∀ {n}, K → B n → Prop
  sep : ∀ {n}, B n → B n → Prop
  left : ∀ {n}, B (double n) → B n
  right : ∀ {n}, B (double n) → B n
  join : ∀ {n} (s t : B n), sep s t → B (double n)
  left_join : ∀ {n} (s t : B n) (h : sep s t), left (join s t h) = s
  right_join : ∀ {n} (s t : B n) (h : sep s t), right (join s t h) = t
  join_inside : ∀ {n} {H : K} {s t : B n} (h : sep s t), inside H s → inside H t → inside H (join s t h)
  common_upper : ∀ {n} (H : K), large H → ∀ s t : B n, inside H s → inside H t →
    ∃ v, inside H v ∧ sep s v ∧ sep t v

namespace Blocks
variable (D : Blocks N B K)

def Hom {C : Type a} {n : N} (H : K) (f : B n → C) :=
  ∀ s t, D.inside H s → D.inside H t → f s = f t

def Principle {C : Type a} (Admissible : ∀ n, (B n → C) → Prop) (n : N) : Prop :=
  ∀ f, Admissible n f → ∃ H, D.large H ∧ D.Hom H f

noncomputable def comparison {C : Type a} {n : N} (f : B n → C) : B (D.double n) → Bool :=
  fun b => unequalColor (f (D.left b)) (f (D.right b))

/-- A set-length sequence of class blocks with a Hartogs obstruction for
admissible set maps. The collection field represents class replacement:
restricting an admissible class coloring to the set sequence yields an
admissible set function. No injectivity claim is made about arbitrary
external functions in a nonstandard model. -/
structure Obstruction (C : Type a) (Admissible : ∀ n, (B n → C) → Prop) (n : N) (H : K) where
  I : Type b
  chain : I → B n
  inside : ∀ i, D.inside H (chain i)
  separated : ∀ i j, i ≠ j → D.sep (chain i) (chain j) ∨ D.sep (chain j) (chain i)
  SetMap : (I → C) → Prop
  collect : ∀ f, Admissible n f → SetMap (fun i => f (chain i))
  noInjection : ∀ g, SetMap g → ¬ Function.Injective g

/-- Uniform reduction in arbitrary internal arities. The two model-specific
hypotheses are (1) comparison class comprehension and (2) Hartogs-recursion
and collection as represented by Obstruction. No induction over the
possibly nonstandard arity or sequence of colorings occurs in the proof. -/
theorem uniform_internal_reduction {C : Type a}
    (Admissible : ∀ n, (B n → C) → Prop)
    (Admissible2 : ∀ n, (B n → Bool) → Prop)
    (hcomp : ∀ n f, Admissible n f → Admissible2 (D.double n) (D.comparison f))
    (hsupply : ∀ n H, D.large H → Nonempty (D.Obstruction C Admissible n H))
    (htwo : ∀ n, D.Principle Admissible2 n) : ∀ n, D.Principle Admissible n := by
  classical
  intro n f hf
  obtain ⟨H,hH,hh⟩ := htwo (D.double n) (D.comparison f) (hcomp n f hf)
  have compare {s t : B n} (hs : D.inside H s) (ht : D.inside H t)
      (hst : D.sep s t) {b : B (D.double n)} (hb : D.inside H b) :
      unequalColor (f s) (f t) = D.comparison f b := by
    have h := hh (D.join s t hst) b (D.join_inside hst hs ht) hb
    simpa [comparison,D.left_join,D.right_join] using h
  have hzero (b : B (D.double n)) (hb : D.inside H b) : D.comparison f b = false := by
    cases hc : D.comparison f b
    · rfl
    · exfalso
      obtain ⟨O⟩ := hsupply n H hH
      apply O.noInjection _ (O.collect f hf)
      intro i j he
      by_cases h : i = j
      · exact h
      · rcases O.separated i j h with h1 | h1
        · have hn := compare (O.inside i) (O.inside j) h1 hb
          rw [hc] at hn
          exact False.elim (((unequalColor_true _ _).mp hn) he)
        · have hn := compare (O.inside j) (O.inside i) h1 hb
          rw [hc] at hn
          exact False.elim (((unequalColor_true _ _).mp hn) he.symm)
  refine ⟨H,hH,?_⟩
  intro s t hs ht
  obtain ⟨v,hv,hsv,htv⟩ := D.common_upper H hH s t hs ht
  have h1 := hzero (D.join s v hsv) (D.join_inside hsv hs hv)
  have h2 := hzero (D.join t v htv) (D.join_inside htv ht hv)
  simp [comparison,D.left_join,D.right_join] at h1 h2
  exact h1.trans h2.symm

end Blocks
end Internal

#print axioms arbitrary_color_reduction
#print axioms hartogs_color_reduction
#print axioms finite_color_reduction
#print axioms uniform_equivalence
#print axioms Internal.Blocks.uniform_internal_reduction

end UniformRamsey
