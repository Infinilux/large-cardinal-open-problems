import Cores.Branches

/-!
# The labelled club-shooting tree

Use the closure-point definition of stationarity on ω₁. A real code
at a branching index determines both the new ordinal (unboundedly many
choices) and its label. Limit entries have no discretionary information.
-/
namespace Cano
open Std Classical
noncomputable section
universe u

structure OrdinalBase (I : Type u) [LE I] [LT I] where
  wf : WellFounded (α := I) (· < ·)
  zero : I
  bot : ∀ i, zero ≤ i
  next : I → I
  succ : ∀ i j, next i ≤ j ↔ i < j
  count : ∀ i : I, ∃ e : {j // j < i} → Nat, Function.Injective e
  bound : ∀ f : Nat → I, ∃ i, ∀ n, f n < i
  real : Real → I
  large : ∀ i, ∃ z, i < real z

variable {I : Type u} [LE I] [LT I] [IsLinearOrder I] [LawfulOrderLT I]

def IsStep (B : OrdinalBase I) (i : I) := i = B.zero ∨ ∃ j, i = B.next j

structure Stationary (I : Type u) [LE I] [LT I] extends OrdinalBase I where
  S : I → Prop
  above : ∀ i, ∃ x, i < x ∧ S x
  stat : ∀ F : List (Nat × I) → I, ∃ δ, S δ ∧ ¬ IsStep toOrdinalBase δ ∧
    ∀ l, (∀ x, x ∈ l → x.2 < δ) → F l < δ
  cost : ∀ f : I → I, ∃ δ, ¬ S δ ∧ ¬ IsStep toOrdinalBase δ ∧ ∀ i, i < δ → f i < δ

namespace Stationary
variable (U : Stationary I)

omit [LawfulOrderLT I] in
theorem lt_next (a : I) : a < U.next a := (U.succ _ _).mp (le_refl _)

theorem lt_next_iff {a b : I} : a < U.next b ↔ a ≤ b := by
  rw [←not_le,U.succ,not_lt]

theorem mono {a b : I} (h : a ≤ b) : U.next a ≤ U.next b :=
  (U.succ _ _).mpr ((U.lt_next_iff).mpr h)

theorem next_lt {a b : I} (h : a < b) : U.next a < U.next b :=
  lt_of_le_of_ne (U.mono (le_of_lt h)) (fun e => not_lt_of_ge
    (le_trans (le_of_eq e.symm) ((U.succ _ _).mpr h)) (U.lt_next b))

theorem limAbove {l} (hl : ¬IsStep U.toOrdinalBase l) {b} (hb : b < l) :
    U.next b < l := lt_of_le_of_ne ((U.succ _ _).mpr hb) (fun e => hl (.inr ⟨_,e.symm⟩))

omit [IsLinearOrder I] [LawfulOrderLT I] in
theorem nonzero {i} (h : ¬IsStep U.toOrdinalBase i) : i ≠ U.zero :=
  fun e => h (.inl e)

def pred (i : I) := if h : ∃ j, i = U.next j then h.choose else U.zero

theorem pred_next (i : I) : U.pred (U.next i) = i := by
  have h : ∃ j, U.next i = U.next j := ⟨_,rfl⟩
  rw [pred,dite_eq_left h]
  rcases lt_trichotomy h.choose i with lt|eq|gt
  · exact False.elim (lt_irrefl (show U.next i < U.next i by
      have := U.next_lt lt; rwa [← h.choose_spec] at this))
  · exact eq
  · exact False.elim (lt_irrefl (show U.next i < U.next i by
      have := U.next_lt gt; rwa [← h.choose_spec] at this))

abbrev Entry (_ : Stationary I) := I × Real
def blank : U.Entry := (U.zero,fun _ => false)

def high (p : I → U.Entry) (i : I) : I :=
  if i = U.zero then U.zero else (p (U.pred i)).1

def boundFor (p : I → U.Entry) (i : I) (z : Real) : I :=
  if U.real z ≤ U.high p i then U.high p i else U.real z

def height (p : I → U.Entry) (i : I) (z : Real) := (U.above (U.boundFor p i z)).choose

theorem newHeight (p : I → U.Entry) (i : I) (z : Real) :
    U.S (U.height p i z) ∧ U.high p i < U.height p i z ∧ U.real z < U.height p i z := by
  obtain ⟨gt,hS⟩ := (U.above (U.boundFor p i z)).choose_spec
  refine ⟨hS,lt_of_le_of_lt ?_ gt,lt_of_le_of_lt ?_ gt⟩ <;>
    unfold boundFor <;> split <;> grind

def EntryOK (p : I → U.Entry) (i : I) (a : U.Entry) :=
  U.S a.1 ∧ (∀ j, j < i → (p j).1 < a.1) ∧
  (IsStep U.toOrdinalBase i → a.1 = U.height p i a.2) ∧
  (¬ IsStep U.toOrdinalBase i → a.2 = (fun _ => false) ∧
    ∀ b, b < a.1 → ∃ j, j < i ∧ b < (p j).1)

structure Node where
  len : I
  data : I → U.Entry
  step : IsStep U.toOrdinalBase len
  valid : ∀ i, i < len → U.EntryOK data i (data i)
  pad : ∀ i, len ≤ i → data i = U.blank

end Stationary
end
end Cano

namespace Cano.Stationary
open Std Classical
noncomputable section
universe u
variable {I : Type u} [LE I] [LT I] [IsLinearOrder I] [LawfulOrderLT I]
variable {U : Stationary I}

theorem high_eq {p q : I → U.Entry} {i : I} (h : IsStep U.toOrdinalBase i)
    (e : ∀ j, j < i → p j = q j) : U.high p i = U.high q i := by
  rcases h with rfl|⟨j,rfl⟩
  · simp [high]
  · rw [high,high,U.pred_next,e j (U.lt_next j)]

theorem height_eq {p q : I → U.Entry} {i : I} (h : IsStep U.toOrdinalBase i)
    (e : ∀ j, j < i → p j = q j) (z : Real) : U.height p i z = U.height q i z := by
  have hb : U.boundFor p i z = U.boundFor q i z := by
    unfold boundFor; rw [high_eq h e]
  exact congrArg (fun a => (U.above a).choose) hb

theorem transfer {p q : I → U.Entry} {i : I} {a b : U.Entry}
    (eq : ∀ j, j < i → p j = q j) (e : a = b) (v : U.EntryOK p i a) : U.EntryOK q i b := by
  subst b
  refine ⟨v.1,fun j hj => ?_,fun step => (v.2.2.1 step).trans (height_eq step eq _),fun h => ?_⟩
  · rw [←eq j hj]; exact v.2.1 j hj
  · obtain ⟨bits,cof⟩ := v.2.2.2 h
    refine ⟨bits,fun x hx => ?_⟩
    obtain ⟨j,hj,gt⟩ := cof x hx
    exact ⟨j,hj,by rwa [←eq j hj]⟩

theorem forced_limit {p q : I → U.Entry} {i : I} {a b : U.Entry}
    (eq : ∀ j, j < i → p j = q j) (lim : ¬IsStep U.toOrdinalBase i)
    (v : U.EntryOK p i a) (w : U.EntryOK q i b) : a = b := by
  obtain ⟨ha,A⟩ := v.2.2.2 lim
  obtain ⟨hb,B⟩ := w.2.2.2 lim
  refine Prod.ext (le_antisymm (not_lt.mp ?_) (not_lt.mp ?_)) (ha.trans hb.symm)
  · intro lt
    obtain ⟨j,hj,gt⟩ := A _ lt
    rw [eq j hj] at gt
    exact not_lt_of_ge (le_of_lt (w.2.1 _ hj)) gt
  · intro lt
    obtain ⟨j,hj,gt⟩ := B _ lt
    rw [←eq j hj] at gt
    exact not_lt_of_ge (le_of_lt (v.2.1 _ hj)) gt

def Ext (p q : U.Node) := q.len ≤ p.len ∧ ∀ i, i < q.len → p.data i = q.data i

omit [LawfulOrderLT I] in
theorem reflexive (p : U.Node) : Ext p p := ⟨le_refl _,fun _ _ => rfl⟩
theorem transitive {p q r : U.Node} (h : Ext p q) (g : Ext q r) : Ext p r :=
  ⟨le_trans g.1 h.1,fun i hi => (h.2 i (lt_of_lt_of_le hi g.1)).trans (g.2 i hi)⟩

omit [IsLinearOrder I] [LawfulOrderLT I] in
theorem data_eq {p q : U.Node} (e : p.len = q.len) (d : p.data = q.data) : p = q := by
  cases p; cases q; simp_all

theorem same_length {p q : U.Node} (e : p.len = q.len)
    (d : ∀ i, i < p.len → p.data i = q.data i) : p = q := by
  apply data_eq e
  funext i
  by_cases hi : i < p.len
  · exact d i hi
  exact (p.pad _ (not_lt.mp hi)).trans (q.pad _ (by rw [← e];exact not_lt.mp hi)).symm

theorem ext_eq {p q : U.Node} (h : Ext p q) (e : p.len = q.len) : p = q :=
  same_length e (fun i hi => h.2 i (by rwa [←e]))

theorem shorter {p q r : U.Node} (h : Ext r p) (g : Ext r q) (e : p.len ≤ q.len) : Ext q p :=
  ⟨e,fun i hi => (g.2 i (lt_of_lt_of_le hi e)).symm.trans (h.2 _ hi)⟩

def root (U : Stationary I) : U.Node where
  len := U.zero
  data := fun _ => U.blank
  step := Or.inl rfl
  valid := fun i h => False.elim (not_lt_of_ge (U.bot i) h)
  pad := fun _ _ => rfl

omit [IsLinearOrder I] in
theorem root_ext (p : U.Node) : Ext p (root U) :=
  ⟨U.bot _,fun i hi => False.elim (not_lt_of_ge (U.bot i) hi)⟩

def cut (p : U.Node) (i : I) (step : IsStep U.toOrdinalBase i) (hi : i ≤ p.len) : U.Node where
  len := i
  data := fun j => if j < i then p.data j else U.blank
  step := step
  valid := by
    intro a ha
    apply transfer (p := p.data) _ _ (p.valid _ (lt_of_lt_of_le ha hi))
    · intro j hj; simp [lt_trans hj ha]
    · simp [ha]
  pad := fun j hj => ite_eq_right (not_lt_of_ge hj)

theorem cut_ext (p : U.Node) {i} (step : IsStep U.toOrdinalBase i) (hi : i ≤ p.len) :
    Ext p (cut p i step hi) := ⟨hi,fun _ h => (ite_eq_left h).symm⟩
end
end Cano.Stationary

namespace Cano.Stationary
open Std Classical
noncomputable section
universe u
variable {I : Type u} [LE I] [LT I] [IsLinearOrder I] [LawfulOrderLT I]
variable {U : Stationary I}

def close (s : I → U.Entry) (m : I) (valid : ∀ i, i < m → U.EntryOK s i (s i))
    (a : U.Entry) (ha : U.EntryOK s m a) : U.Node where
  len := U.next m
  data := fun j => if j < m then s j else if j = m then a else U.blank
  step := .inr ⟨_,rfl⟩
  valid := by
    intro i hi
    rcases le_iff_lt_or_eq.mp (U.lt_next_iff.mp hi) with lt|rfl
    · apply transfer _ _ (valid i lt)
      · intro j hj; simp [lt_trans hj lt]
      · simp [lt]
    · apply transfer _ _ ha
      · intro j hj; simp [hj]
      · simp [lt_irrefl]
  pad := by
    intro i le
    have gt := (U.succ _ _).mp le
    have ne : i ≠ m := by intro eq; subst i;exact lt_irrefl gt
    simp [not_lt_of_ge (le_of_lt gt),ne]

theorem high_bound (p : U.Node) (i) (hi : i < p.len) :
    (p.data i).1 ≤ U.high p.data p.len := by
  rcases p.step with eq|⟨j,eq⟩
  · rw [eq] at hi; exact False.elim (not_lt_of_ge (U.bot _) hi)
  have nz : U.next j ≠ U.zero :=
    fun e => not_lt_of_ge (U.bot j) (by rw [← e];exact U.lt_next j)
  rw [eq,high,ite_eq_right nz,U.pred_next]
  rw [eq] at hi
  rcases le_iff_lt_or_eq.mp (U.lt_next_iff.mp hi) with h|rfl
  · exact le_of_lt ((p.valid j (eq.symm ▸ U.lt_next j)).2.1 i h)
  · exact le_refl _

def child (p : U.Node) (z : Real) : U.Node :=
  close p.data p.len p.valid (U.height p.data p.len z,z)
    ⟨(U.newHeight _ _ _).1,fun i hi =>
      lt_of_le_of_lt (high_bound _ i hi) (U.newHeight _ _ _).2.1,
      fun _ => rfl,fun bad => False.elim (bad p.step)⟩

theorem child_ext (p : U.Node) (z) : Ext (child p z) p :=
  ⟨le_of_lt (U.lt_next _),fun _ h => ite_eq_left h⟩

theorem last_child (p : U.Node) (z) :
    (child p z).data p.len = (U.height p.data p.len z,z) := by
  simp [child,close,lt_irrefl]

theorem node_after {p q : U.Node} (h : Ext q p) (lt : p.len < q.len) :
    Ext q (child p (q.data p.len).2) := by
  have v := q.valid _ lt
  refine ⟨(U.succ _ _).mpr lt,?_⟩
  intro i hi
  rcases le_iff_lt_or_eq.mp (U.lt_next_iff.mp hi) with lo|rfl
  · exact (h.2 i lo).trans ((child_ext p _).2 i lo).symm
  · rw [last_child]
    exact Prod.ext ((v.2.2.1 p.step).trans (height_eq p.step h.2 _)) rfl

theorem child_eq {p q : U.Node} {z w} (e : child p z = child q w) : p = q ∧ z = w := by
  have eq := congrArg Node.len e
  change U.next p.len = U.next q.len at eq
  have same : p.len = q.len := by
    rcases lt_trichotomy p.len q.len with lt|eq'|gt
    · have := U.next_lt lt; rw [eq] at this;exact False.elim (lt_irrefl this)
    · exact eq'
    · have := U.next_lt gt; rw [eq] at this;exact False.elim (lt_irrefl this)
  have h : Ext (child q w) p := e ▸ child_ext p z
  have pq := ext_eq (shorter h (child_ext q w) (le_of_eq same)) same.symm
  subst q
  have e' := congrArg (fun x : U.Node => x.data p.len) e
  rw [last_child,last_child] at e'
  exact ⟨rfl,congrArg Prod.snd e'⟩

theorem distinct {p : U.Node} {z w} (hne : z ≠ w) : ¬Ext (child p z) (child p w) :=
  fun h => hne (child_eq (ext_eq h rfl)).2

omit [IsLinearOrder I] [LawfulOrderLT I] in
theorem minimum (U : Stationary I) (A : I → Prop) (h : ∃ i, A i) :
    ∃ i, A i ∧ ∀ j, j < i → ¬A j := by
  obtain ⟨i,hi⟩ := h
  induction i using U.wf.induction with
  | h i ih =>
    by_cases e : ∃ j, j < i ∧ A j
    · obtain ⟨j,lt,hj⟩ := e; exact ih j lt hj
    exact ⟨i,hi,fun j hj a => e ⟨j,hj,a⟩⟩

theorem first_split {p q : U.Node} (h : ¬Ext p q) (g : ¬Ext q p) :
    ∃ a z w, z ≠ w ∧ Ext p (child a z) ∧ Ext q (child a w) := by
  have diff : ∃ i, i < p.len ∧ i < q.len ∧ p.data i ≠ q.data i := by
    apply Classical.byContradiction
    intro none
    rcases (le_total : p.len ≤ q.len ∨ q.len ≤ p.len) with le|le
    · exact g ⟨le,fun i hi => Classical.byContradiction fun ne =>
        none ⟨i,hi,lt_of_lt_of_le hi le,Ne.symm ne⟩⟩
    · exact h ⟨le,fun i hi => Classical.byContradiction fun ne =>
        none ⟨i,lt_of_lt_of_le hi le,hi,ne⟩⟩
  obtain ⟨i,⟨hp,hq,ne⟩,first⟩ := U.minimum _ diff
  have same (j) (hj : j < i) : p.data j = q.data j := Classical.byContradiction fun hd =>
    first j hj ⟨lt_trans hj hp,lt_trans hj hq,hd⟩
  have step : IsStep U.toOrdinalBase i := Classical.byContradiction fun hl =>
    ne (forced_limit same hl (p.valid i hp) (q.valid i hq))
  let a := cut p i step (le_of_lt hp)
  have ap : Ext p a := cut_ext p _ _
  have aq : Ext q a :=
    ⟨le_of_lt hq,fun j hj => (same j hj).symm.trans (ap.2 j hj)⟩
  refine ⟨a,_,_,?_,node_after ap hp,node_after aq hq⟩
  intro eq
  apply ne
  apply Prod.ext _ eq
  change (p.data i).1 = (q.data i).1
  rw [(p.valid i hp).2.2.1 step,(q.valid i hq).2.2.1 step,height_eq step same]
  exact congrArg (U.height q.data i) eq
end
end Cano.Stationary
