import Std

/-!
# The labelled club tree and the P-point obstruction

Sub is literal inclusion. Almost means eventual inclusion. Dense sets
for semiselectivity use Sub. Only the dense tree reduction uses Almost.
-/
namespace Cano
abbrev Setω := Nat → Prop
def Sub (A B : Setω) := ∀ n, A n → B n
def Almost (A B : Setω) := ∃ k, ∀ n, k ≤ n → A n → B n
def Apart (A B : Setω) := ∃ k, ∀ n, k ≤ n → A n → ¬B n
def Infinite (A : Setω) := ∀ k, ∃ n, k ≤ n ∧ A n
def diff (A B : Setω) := fun n => A n ∧ ¬B n
def cap (A B : Setω) := fun n => A n ∧ B n
def tail (A : Setω) (m : Nat) : Setω := fun n => A n ∧ m < n

theorem Sub.almost {A B} (h : Sub A B) : Almost A B := ⟨0,fun n _ => h n⟩
theorem Almost.refl (A) : Almost A A := ⟨0,fun _ _ => id⟩

theorem Almost.trans {A B C} (h : Almost A B) (g : Almost B C) : Almost A C := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact ⟨i+j,fun n hn ha => hj n (by omega) (hi n (by omega) ha)⟩

theorem Almost.both {A B C} (h : Almost A B) (g : Almost A C) : Almost A (cap B C) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact ⟨i+j,fun n hn ha => ⟨hi n (by omega) ha,hj n (by omega) ha⟩⟩

theorem Apart.symm {A B} (h : Apart A B) : Apart B A := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun n hn hb ha => hi n hn ha hb⟩

theorem Apart.shrink {A B C D} (h : Apart A B) (a : Almost C A) (b : Almost D B) :
    Apart C D := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := a
  obtain ⟨k,hk⟩ := b
  exact ⟨i+j+k,fun n hn hc hd => hi n (by omega) (hj n (by omega) hc) (hk n (by omega) hd)⟩

theorem impossible {A B C} (hi : Infinite C) (a : Almost C A) (b : Almost C B)
    (dis : Apart A B) : False := by
  obtain ⟨k,hk⟩ := dis.shrink a b
  obtain ⟨n,hn,h⟩ := hi k
  exact hk _ hn h h

def OnePer (A : Setω) (c : Nat → Nat) := ∀ i j, A i → A j → c i = c j → i = j
def FiniteFibers (A : Setω) (c : Nat → Nat) :=
  ∀ k, ∃ b, ∀ n, A n → c n = k → n < b

universe u v
variable {P : Type u} {I : Type v} [LT I]

/-- The prefix tree has a root, arbitrary real labels at branching
levels, and a unique possible node over any completed limit prefix.
Height i denotes the *last* index, so the empty root has no such index. -/
structure Tree (P : Type u) (I : Type v) [LT I] where
  root : P
  ext : P → P → Prop
  refl : ∀ p, ext p p
  trans : ∀ a b c, ext a b → ext b c → ext a c
  child : P → (Nat → Bool) → P
  edge : ∀ p z, ext (child p z) p ∧ ¬ ext p (child p z)
  fork : ∀ p q, ext q p → ¬ ext p q → ∃ z, ext q (child p z)
  siblings : ∀ p z z', z ≠ z' → ¬ ext (child p z) (child p z')
  F : P → Setω
  univ : ∀ n, F root n
  inf : ∀ p, Infinite (F p)
  along : ∀ p q, ext q p → Almost (F q) (F p)
  split : ∀ p q, ¬ext p q → ¬ext q p → Apart (F p) (F q)
  /-- The bit read at the n-th position agrees eventually on the
  child's thinned branch. Finite early coding levels do not matter. -/
  bit : P → Nat → Nat → Bool
  branch : ∀ p z n, Almost (F (child p z)) (fun x => bit p n x = z n)
  two : ∀ p A, ∃ z, Sub (F (child p z)) A ∨ Sub (F (child p z)) (fun n => ¬A n)
  thin : ∀ p c, FiniteFibers (F p) c → ∃ z, OnePer (F (child p z)) c
  level : I → P → Prop
  wf : WellFounded (α := I) (· < ·)
  countable : ∀ i : I, ∃ e : {j // j < i} → Nat, Function.Injective e
  linear : ∀ i j : I, i = j ∨ i < j ∨ j < i
  orientation : ∀ i j p q, i < j → level i p → level j q → ¬ext p q
  levels : ∀ i,
    (∀ z, level i (child root z)) ∨
    (∃ j, j < i ∧ ∀ p, level j p → ∀ z, level i (child p z)) ∨
    (∀ s : ∀ j, j < i → P, (∀ j h, level j (s j h)) →
      ∀ t, (∀ j h, ext t (s j h)) →
        ∃ p, level i p ∧ ∀ t', (∀ j h, ext t' (s j h)) → ext t' p)
  noClub : ¬ ∃ f : I → P, (∀ i, level i (f i)) ∧ ∀ i j, i < j → ext (f j) (f i)

variable (T : Tree P I)
def H (A : Setω) := ∃ s, Almost (T.F s) A

theorem reflect {p q} (h : Almost (T.F q) (T.F p)) : T.ext q p := by
  by_cases he : T.ext q p
  · exact he
  by_cases hr : T.ext p q
  · obtain ⟨z,hz⟩ := T.fork q p hr he
    let w := fun n => !(z n)
    have ne : z ≠ w := by
      intro eq
      have e := congrFun eq 0
      simp only [w] at e
      cases he : z 0 <;> simp only [he] at e <;> contradiction
    have apart := T.split _ _ (T.siblings q z w ne) (T.siblings q w z (Ne.symm ne))
    have ha := (T.along q _ (T.edge q w).1).trans (h.trans (T.along _ p hz))
    exact False.elim (impossible (T.inf _) ha (Almost.refl _) apart)
  · exact False.elim (impossible (T.inf _) (Almost.refl _) h (T.split _ _ he hr))

theorem H.up {A B} (h : H T A) (sub : Almost A B) : H T B := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,hs.trans sub⟩

theorem H.inf {A} (h : H T A) : Infinite A := by
  obtain ⟨s,k,hk⟩ := h
  intro b
  obtain ⟨x,hx,he⟩ := T.inf s (b+k)
  exact ⟨x,by omega,hk x (by omega) he⟩

theorem H.part {A B : Setω} (h : H T (fun n => A n ∨ B n)) : H T A ∨ H T B := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨z,hz⟩ := T.two s A
  rcases hz with ha|hb
  · exact .inl ⟨_,ha.almost⟩
  · obtain ⟨k,hk⟩ := (T.along _ _ (T.edge s z).1).trans hs
    exact .inr ⟨_,k,fun n hn ha => (hk n hn ha).resolve_left (hb n ha)⟩


/-- Actual finite-piece selector, including the finitely many exceptions
in F_s outside A. -/
theorem selector {A c} (hp : H T A) (hc : FiniteFibers A c) :
    ∃ B, H T B ∧ Sub B A ∧ OnePer B c := by
  obtain ⟨p,k,hk⟩ := hp
  have h : FiniteFibers (T.F p) c := by
    intro i
    obtain ⟨b,hb⟩ := hc i
    refine ⟨k+b,fun n hn he => ?_⟩
    by_cases lo : k ≤ n
    · have := hb n (hk n lo hn) he; omega
    · omega
  obtain ⟨z,hz⟩ := T.thin p c h
  have incl := (T.along _ _ (T.edge p z).1).trans (show Almost (T.F p) A from ⟨k,hk⟩)
  exact ⟨cap (T.F (T.child p z)) A,⟨_,(Almost.refl _).both incl⟩,
    fun _ hh => hh.2, fun i j a b => hz i j a.1 b.1⟩

structure Dense (D : Setω → Prop) : Prop where
  dense : ∀ A, H T A → ∃ B, H T B ∧ Sub B A ∧ D B
  down : ∀ A B, H T B → Sub B A → D A → D B

def Distributed := ∀ p (D : Nat → P → Prop),
  (∀ n q, ∃ t, T.ext t q ∧ D n t) →
  (∀ n q t, T.ext t q → D n q → D n t) →
  ∃ t, T.ext t p ∧ ∀ n, D n t

/-- Standard countable model argument. Good is P ∩ M, Above describes
the external cofinal sequence and Append appends (δ,0^ω) to the union.
Only the dense sets in the given list need lie in M. -/
def Fusion := ∀ p (D : Nat → P → Prop),
  (∀ n q, ∃ t, T.ext t q ∧ D n t) →
  (∀ n q t, T.ext t q → D n q → D n t) →
  ∃ (Good : P → Prop) (Above : Nat → P → Prop), Good p ∧
    (∀ n s, Good s → ∃ t, Good t ∧ T.ext t s ∧ D n t ∧ Above n t) ∧
    (∀ s : Nat → P, (∀ n, Good (s n)) → (∀ n, T.ext (s (n+1)) (s n)) →
      (∀ n, Above n (s (n+1))) → ∃ t, ∀ n, T.ext t (s n))

theorem distributed (hf : Fusion T) : Distributed T := by
  intro p D hd ho
  obtain ⟨Good,Above,hp,step,append⟩ := hf p D hd ho
  let next := fun n (s : {q // Good q}) => step n s.val s.property
  let s : Nat → {q // Good q} := Nat.rec ⟨p,hp⟩
    (fun n x => ⟨(next n x).choose,(next n x).choose_spec.1⟩)
  have facts (n) : T.ext (s (n+1)).val (s n).val ∧ D n (s (n+1)).val ∧
      Above n (s (n+1)).val := (next n (s n)).choose_spec.2
  obtain ⟨t,ht⟩ := append (fun n => (s n).val) (fun n => (s n).property)
    (fun n => (facts n).1) (fun n => (facts n).2.2)
  exact ⟨t,ht 0,fun n => ho n _ _ (ht (n+1)) (facts n).2.1⟩

theorem weak_p (dist : Distributed T) {A} {D : Nat → Setω → Prop} (ha : H T A) (hd : ∀ n : Nat, Dense T (D n)) :
    ∃ B, H T B ∧ Sub B A ∧ ∀ n, ∃ C, D n C ∧ Almost B C := by
  obtain ⟨s,hs⟩ := ha
  let E := fun n t => ∃ C, D n C ∧ Almost (T.F t) C
  have dense (n p) : ∃ t, T.ext t p ∧ E n t := by
    obtain ⟨C,⟨t,ht⟩,inc,hc⟩ := (hd n).dense _ ⟨p,Almost.refl _⟩
    exact ⟨t,reflect T (ht.trans inc.almost),C,hc,ht⟩
  have op (n p q) (h : T.ext q p) (he : E n p) : E n q := by
    obtain ⟨C,hc,hp⟩ := he
    exact ⟨C,hc,(T.along _ _ h).trans hp⟩
  obtain ⟨t,ht,he⟩ := dist s E dense op
  refine ⟨cap (T.F t) A,⟨_,(Almost.refl _).both ((T.along _ _ ht).trans hs)⟩,
    fun _ h => h.2, fun n => ?_⟩
  obtain ⟨C,hc,h⟩ := he n
  exact ⟨C,hc,(Sub.almost (fun _ (a : cap _ _ _) => a.1)).trans h⟩


theorem block_indices (bound : Nat → Nat) :
    ∃ c : Nat → Nat, FiniteFibers (fun _ => True) c ∧
      ∀ i j, i < j → c i ≠ c j → c i % 2 = c j % 2 → bound i ≤ j := by
  let maxBelow : Nat → Nat := Nat.rec 0 (fun i t => max t (bound i))
  have le (i k) (h : i < k) : bound i ≤ maxBelow k := by
    induction k with
    | zero => omega
    | succ k ih =>
      change bound i ≤ max (maxBelow k) (bound k)
      by_cases e : i = k
      · subst i; exact Nat.le_max_right _ _
      · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)
  let cut : Nat → Nat := Nat.rec 0 (fun _ k => k+1+maxBelow k)
  have inc (i) : cut i < cut (i+1) := Nat.le_add_right _ _
  have mono (i j) (h : i ≤ j) : cut i ≤ cut j := by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (inc _))
  have existsBlock (x) : ∃ i, cut i ≤ x ∧ x < cut (i+1) := by
    induction x with
    | zero => exact ⟨0,Nat.le_refl _,inc 0⟩
    | succ x ih =>
      obtain ⟨i,hi,hi'⟩ := ih
      by_cases h : x+1 < cut (i+1)
      · exact ⟨i,by omega,h⟩
      · have := inc (i+1)
        exact ⟨i+1,by omega,by omega⟩
  let c := fun x => (existsBlock x).choose
  have pos (x) : cut (c x) ≤ x ∧ x < cut (c x+1) := (existsBlock x).choose_spec
  refine ⟨c,?_,?_⟩
  · intro k
    refine ⟨cut (k+1),fun n _ he => ?_⟩
    rw [← he]
    exact (pos n).2
  · intro i j lt ne par
    have hi := (pos i).1
    have hj := (pos j).2
    have gt : c i < c j := by
      by_cases h : c j < c i
      · have := mono (c j+1) (c i) h; omega
      · omega
    have h₂ := mono (c i+2) (c j) (by omega)
    have low := (pos j).1
    have bound' := le i _ (pos i).2
    change cut (c i+1) + 1 + maxBelow (cut (c i+1)) ≤ cut (c j) at h₂
    omega

def Semiselective (K : Setω → Prop) :=
  ∀ A, K A → ∀ D : Nat → Setω → Prop,
    (∀ n A, K A → ∃ B, K B ∧ Sub B A ∧ D n B) →
    (∀ n A B, K B → Sub B A → D n A → D n B) →
      ∃ C, K C ∧ Sub C A ∧ ∀ m, C m → D m (tail C m)

theorem semiselective (dist : Distributed T) : Semiselective (H T) := by
  intro A ha D hd ho
  obtain ⟨B,hB,inc,aux⟩ := weak_p T dist ha (D := D) (fun n => ⟨hd n,ho n⟩)
  let Y := fun n => (aux n).choose
  have hy (n) : D n (Y n) ∧ Almost B (Y n) := (aux n).choose_spec
  let bound := fun n => (hy n).2.choose
  obtain ⟨c,hc,gap⟩ := block_indices bound
  obtain ⟨Z,hZ,sub,one⟩ := selector T hB (c := c)
    (fun k => ⟨(hc k).choose,fun n _ => (hc k).choose_spec n trivial⟩)
  let side := fun r x => Z x ∧ c x % 2 = r
  have cover : H T (fun n => side 0 n ∨ side 1 n) := by
    apply H.up T hZ
    apply Sub.almost
    intro n hn
    by_cases h : c n % 2 = 0
    · exact .inl ⟨hn,h⟩
    · exact .inr ⟨hn,by omega⟩
  have pick : ∃ r, H T (side r) := (H.part T cover).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  obtain ⟨r,hr⟩ := pick
  refine ⟨side r,hr,fun n h => inc n (sub n h.1),fun m hm => ?_⟩
  have pos : H T (tail (side r) m) :=
    H.up T hr ⟨m+1,fun n hn h => ⟨h,hn⟩⟩
  refine ho m (Y m) _ pos ?_ (hy m).1
  rintro n ⟨hn,lt⟩
  have neq : c m ≠ c n := fun e => Nat.ne_of_lt lt (one _ _ hm.1 hn.1 e)
  have h := gap m n lt neq (hm.2.trans hn.2.symm)
  exact (hy m).2.choose_spec n h (sub n hn.1)


/-- Only the cofinite ultrafilter laws and countable
pseudointersection property are used. -/
structure PPoint (U : Setω → Prop) : Prop where
  top : U (fun _ => True)
  up : ∀ A B, U A → Sub A B → U B
  inter : ∀ A B, U A → U B → U (cap A B)
  decide : ∀ A, ¬ U A → U (fun n => ¬ A n)
  free : ∀ A, U A → Infinite A
  pseudo : ∀ f : Nat → Setω, (∀ n, U (f n)) → ∃ A, U A ∧ ∀ n, Almost A (f n)

variable {U : Setω → Prop} (pt : PPoint U) (inside : ∀ A, U A → H T A)
include pt in
theorem pseudo_countable {J : Type v} (e : J → Nat) (inj : Function.Injective e)
    (f : J → Setω) (hf : ∀ i, U (f i)) : ∃ A, U A ∧ ∀ i, Almost A (f i) := by
  classical
  let g := fun n => if h : ∃ i, e i = n then f h.choose else fun _ => True
  have hg (n) : U (g n) := by
    unfold g; split
    · exact hf _
    · exact pt.top
  obtain ⟨A,ha,h⟩ := pt.pseudo g hg
  refine ⟨A,ha,fun i => ?_⟩
  have he : ∃ j, e j = e i := ⟨i,rfl⟩
  have hh := h (e i)
  simp only [g,dite_eq_left he,inj he.choose_spec] at hh
  exact hh

include pt in
theorem comparable {p q} (hp : U (T.F p)) (hq : U (T.F q)) :
    T.ext p q ∨ T.ext q p := by
  apply Classical.byContradiction
  intro h
  have dis := T.split p q (fun he => h (.inl he)) (fun he => h (.inr he))
  exact impossible (pt.free _ (pt.inter _ _ hp hq))
    (Sub.almost (fun _ he => he.1)) (Sub.almost (fun _ he => he.2)) dis

include pt inside in
theorem chooseChild {p} (hp : U (T.F p)) : ∃ z, U (T.F (T.child p z)) := by
  classical
  let bit := T.bit p
  have side (n) : ∃ b, U (fun x => bit n x = b) := by
    by_cases h : U (fun x => bit n x = true)
    · exact ⟨true,h⟩
    · refine ⟨false,pt.up _ _ (pt.decide _ h) ?_⟩
      intro x hx
      cases he : bit n x
      · rfl
      · exact False.elim (hx he)
  let z := fun n => (side n).choose
  obtain ⟨A,ha,thin⟩ := pt.pseudo (fun n x => bit n x = z n) (fun n => (side n).choose_spec)
  refine ⟨z,?_⟩
  apply Classical.byContradiction
  intro notChild
  obtain ⟨q,hq⟩ := inside _ (pt.inter _ _ (pt.inter _ _ hp ha) (pt.decide _ notChild))
  have into : Almost (T.F q) (T.F p) :=
    hq.trans (Sub.almost fun _ h => h.1.1)
  have sub : Almost (T.F q) A := hq.trans (Sub.almost fun _ h => h.1.2)
  have dis : Apart (T.F q) (T.F (T.child p z)) :=
    ⟨hq.choose,fun n h a => (hq.choose_spec n h a).2⟩
  have back : ¬ T.ext p q := by
    intro e
    have hc := T.along _ _ (T.trans _ _ _ (T.edge p z).1 e)
    exact impossible (T.inf _) hc (Almost.refl _) dis
  obtain ⟨w,hw⟩ := T.fork p q (reflect T into) back
  have incl := T.along _ _ hw
  have eq : w = z := by
    funext n
    have both := (incl.trans (T.branch p w n)).both (sub.trans (thin n))
    obtain ⟨k,hk⟩ := both
    obtain ⟨m,hm,hq'⟩ := T.inf q k
    exact (hk m hm hq').1.symm.trans (hk m hm hq').2
  rw [eq] at incl
  exact impossible (T.inf _) (Almost.refl _) incl dis

include pt inside in
theorem every_level (i) : ∃ p, T.level i p ∧ U (T.F p) := by
  induction i using T.wf.induction with
  | h i ih =>
    rcases T.levels i with zero|⟨j,hj,succ⟩|lim
    · have root : U (T.F T.root) := pt.up _ _ pt.top (fun n _ => T.univ n)
      obtain ⟨z,hz⟩ := chooseChild T pt inside root
      exact ⟨_,zero z,hz⟩
    · obtain ⟨p,hl,hp⟩ := ih j hj
      obtain ⟨z,hz⟩ := chooseChild T pt inside hp
      exact ⟨_,succ p hl z,hz⟩
    · let s := fun j hj => (ih j hj).choose
      obtain ⟨e,inj⟩ := T.countable i
      obtain ⟨A,ha,hA⟩ := pseudo_countable pt e inj
        (fun j => T.F (s j.val j.property)) (fun j => (ih j.val j.property).choose_spec.2)
      have above (t) (h : Almost (T.F t) A) : ∀ j hj, T.ext t (s j hj) :=
        fun j hj => reflect T (h.trans (hA ⟨j,hj⟩))
      obtain ⟨t,ht⟩ := inside A ha
      obtain ⟨p,hl,unique⟩ := lim s (fun j hj => (ih j hj).choose_spec.1) t (above _ ht)
      refine ⟨p,hl,?_⟩
      apply Classical.byContradiction
      intro hn
      obtain ⟨t',ht'⟩ := inside _ (pt.inter _ _ ha (pt.decide _ hn))
      have he := unique t' (above _ (ht'.trans (Sub.almost (fun _ h => h.1))))
      have dis : Apart (T.F t') (T.F p) :=
        ⟨ht'.choose,fun n h a => (ht'.choose_spec n h a).2⟩
      exact impossible (T.inf _) (Almost.refl _) (T.along _ _ he) dis

theorem no_point : ¬ ∃ U, PPoint U ∧ ∀ A, U A → H T A := by
  rintro ⟨U,pt,inside⟩
  have all := every_level T pt inside
  apply T.noClub
  refine ⟨fun i => (all i).choose,fun i => (all i).choose_spec.1,fun i j h => ?_⟩
  exact (comparable T pt (all i).choose_spec.2 (all j).choose_spec.2).resolve_left
    (T.orientation _ _ _ _ h (all i).choose_spec.1 (all j).choose_spec.1)

structure Coideal (K : Setω → Prop) : Prop where
  top : K (fun _ => True)
  infinite : ∀ A, K A → Infinite A
  up : ∀ A B, K A → Almost A B → K B
  regular : ∀ A B : Setω, K (fun n => A n ∨ B n) → K A ∨ K B

theorem counterexample (hf : Fusion T) :
    ∃ K, Coideal K ∧ Semiselective K ∧ ¬ ∃ U, PPoint U ∧ ∀ A, U A → K A :=
  ⟨H T,⟨⟨T.root,0,fun _ _ _ => trivial⟩,fun _ => H.inf T,fun _ _ => H.up T,
    fun _ _ => H.part T⟩,semiselective T (distributed T hf),no_point T⟩

end Cano
