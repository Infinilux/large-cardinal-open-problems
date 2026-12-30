import Cores.ClubFacts

/-! # Coherent labels on the entire tree -/
namespace Cano
open Std Classical
noncomputable section
universe u

theorem pseudo_chain {J : Type u} (e : J → Nat) (inj : Function.Injective e)
    (A : J → Setω) (inf : ∀ i, Infinite (A i))
    (line : ∀ i j, Almost (A i) (A j) ∨ Almost (A j) (A i)) :
    ∃ B, Infinite B ∧ ∀ i, Almost B (A i) := by
  have floor (n : Nat) : ∃ B, (B = (fun _ => True) ∨ ∃ j, B = A j) ∧
      ∀ i, e i < n → Almost B (A i) := by
    induction n with
    | zero => exact ⟨_,.inl rfl,fun _ h => by omega⟩
    | succ n ih =>
      obtain ⟨B,hB,old⟩ := ih
      by_cases ex : ∃ j, e j = n
      · obtain ⟨j,hj⟩ := ex
        have comp : Almost (A j) B ∨ Almost B (A j) := by
          rcases hB with rfl|⟨i,rfl⟩
          · exact Or.inl ⟨0,fun _ _ _ => trivial⟩
          · exact line _ _
        have go (C) (a : Almost C B) (b : Almost C (A j)) :
            ∀ i, e i < n+1 → Almost C (A i) := by
          intro i hi
          by_cases h : e i < n
          · exact a.trans (old i h)
          · rwa [inj (show e i = e j by omega)]
        rcases comp with a|b
        · exact ⟨_,.inr ⟨j,rfl⟩,go _ a (Almost.refl _)⟩
        · exact ⟨B,hB,go _ (Almost.refl _) b⟩
      exact ⟨B,hB,fun i hi => old i (by
        have ne : e i ≠ n := fun eq => ex ⟨i,eq⟩
        omega)⟩
  have uniform (B : Setω) (n) (old : ∀ i, e i < n → Almost B (A i)) :
      ∃ b, ∀ x, b ≤ x → B x → ∀ i, e i < n → A i x := by
    induction n with
    | zero => exact ⟨0,fun _ _ _ _ h => by omega⟩
    | succ n ih =>
      obtain ⟨b,hb⟩ := ih (fun i h => old i (by omega))
      by_cases ex : ∃ j, e j = n
      · obtain ⟨j,hj⟩ := ex
        obtain ⟨k,hk⟩ := old j (by omega)
        refine ⟨b+k,fun x hx a i hi => ?_⟩
        by_cases h : e i < n
        · exact hb x (by omega) a i h
        · rw [inj (show e i = e j by omega)]
          exact hk x (by omega) a
      exact ⟨b,fun x hx a i hi => hb x hx a i (by
        have ne : e i ≠ n := fun eq => ex ⟨i,eq⟩; omega)⟩
  have pick (n : Nat) : ∃ x, n ≤ x ∧ ∀ i, e i < n → A i x := by
    obtain ⟨B,hB,old⟩ := floor n
    obtain ⟨b,hb⟩ := uniform B n old
    have big : Infinite B := by
      rcases hB with rfl|⟨i,rfl⟩
      · exact fun k => ⟨k,Nat.le_refl _,trivial⟩
      · exact inf i
    obtain ⟨x,hx,mem⟩ := big (b+n)
    exact ⟨x,by omega,hb x (by omega) mem⟩
  let f := fun n => (pick n).choose
  refine ⟨fun x => ∃ n, f n = x,fun n => ⟨_,(pick n).choose_spec.1,n,rfl⟩,fun i => ?_⟩
  obtain ⟨b,hb⟩ := threshold f (e i+1)
  refine ⟨b,?_⟩
  rintro _ hx ⟨n,rfl⟩
  exact (pick n).choose_spec.2 i (by
    apply Classical.byContradiction
    intro hn
    have := hb n (by omega)
    omega)

abbrev Pos := {B : Setω // Infinite B}
def full : Pos := ⟨fun _ => True,fun k => ⟨k,Nat.le_refl _,trivial⟩⟩
def successors (b : Pos) := Classical.choice (children b.property)
def pickChild (b : Pos) (z : Real) : Pos :=
  ⟨(successors b).child z,(successors b).infinite z⟩
end
end Cano

namespace Cano.Stationary
open Std Classical
noncomputable section
universe u
variable {I : Type u} [LE I] [LT I] [IsLinearOrder I] [LawfulOrderLT I]
variable {U : Stationary I}

def Older (q p : U.Node) := q.len < p.len

omit [IsLinearOrder I] [LawfulOrderLT I] in
theorem older_wf (U : Stationary I) : WellFounded (Older (U := U)) :=
  InvImage.wf Node.len U.wf

def Parent (p : U.Node) := ∃ q z, child q z = p

def Below (p : U.Node) (recVal : ∀ q, Older q p → Pos) (A : Pos) :=
  ∀ q h, Ext p q → Almost A.val (recVal q h).val

def produce (p : U.Node) (v : ∀ q, Older q p → Pos) : Pos :=
  if p.len = U.zero then full else
  if h : ∃ q : U.Node, ∃ z, child q z = p then
    pickChild (v h.choose (by
      have e := h.choose_spec.choose_spec
      exact Eq.mp (congrArg (fun r : U.Node => h.choose.len < r.len) e) (U.lt_next _))) h.choose_spec.choose
  else if e : ∃ B, Below p v B then e.choose else full

def label (p : U.Node) : Pos := (U.older_wf).fix produce p

theorem label_eq (p : U.Node) :
    label p = produce p (fun q _ => label q) := WellFounded.fix_eq _ _ _

theorem label_root (U : Stationary I) : label (root U) = full := by
  rw [label_eq,produce,ite_eq_left (show (root U).len = U.zero from rfl)]

theorem label_child (p : U.Node) (z : Real) :
    label (child p z) = pickChild (label p) z := by
  have nz : (child p z).len ≠ U.zero := by
    intro e
    have h : p.len < (child p z).len := U.lt_next _
    rw [e] at h
    exact not_lt_of_ge (U.bot p.len) h
  have h : ∃ q : U.Node, ∃ w, child q w = child p z := ⟨p,z,rfl⟩
  rw [label_eq,produce,ite_eq_right nz,dite_eq_left h]
  obtain ⟨e,d⟩ := child_eq h.choose_spec.choose_spec
  exact (congrArg (fun q => pickChild (label q) h.choose_spec.choose) e).trans
    (congrArg (pickChild (label p)) d)

end
end Cano.Stationary

namespace Cano.Stationary
open Std Classical
noncomputable section
universe u
variable {I : Type u} [LE I] [LT I] [IsLinearOrder I] [LawfulOrderLT I]
variable {U : Stationary I}

theorem nested (p : U.Node) : ∀ q, Ext p q → Almost (label p).val (label q).val := by
  induction p using (older_wf U).induction with
  | h p ih =>
    intro q hq
    by_cases e : p.len = q.len
    · rw [ext_eq hq e]
      exact Almost.refl _
    have lt := lt_of_le_of_ne hq.1 (Ne.symm e)
    have nz : p.len ≠ U.zero := by
      intro hz;rw [hz] at lt;exact not_lt_of_ge (U.bot _) lt
    by_cases ht : ∃ t z, child t z = p
    · obtain ⟨t,z,rfl⟩ := ht
      rw [label_child]
      have ext := shorter hq (child_ext t z) (U.lt_next_iff.mp lt)
      exact ((successors (label t)).below z).almost.trans (ih t (U.lt_next _) q ext)
    let J := {t : U.Node // Older t p ∧ Ext p t}
    obtain ⟨c,hc⟩ := U.count p.len
    let map : J → Nat := fun t => c ⟨t.val.len,t.property.1⟩
    have inj : Function.Injective map := by
      intro x y eq
      have same : x.val.len = y.val.len := congrArg Subtype.val (hc eq)
      apply Subtype.ext
      exact ext_eq (shorter y.property.2 x.property.2 (le_of_eq same.symm)) same
    let A := fun j : J => (label j.val).val
    have lin (x y : J) : Almost (A x) (A y) ∨ Almost (A y) (A x) := by
      rcases (le_total : x.val.len ≤ y.val.len ∨ y.val.len ≤ x.val.len) with le|le
      · exact Or.inr (ih y.val y.property.1 _ (shorter x.property.2 y.property.2 le))
      · exact Or.inl (ih x.val x.property.1 _ (shorter y.property.2 x.property.2 le))
    obtain ⟨B,inf,hB⟩ := pseudo_chain map inj A (fun i => (label i.val).property) lin
    have ex : ∃ b, Below p (fun t _ => label t) b :=
      ⟨⟨B,inf⟩,fun t ho he => hB ⟨t,ho,he⟩⟩
    rw [label_eq p,produce,ite_eq_right nz,dite_eq_right ht,dite_eq_left ex]
    exact ex.choose_spec q lt hq

theorem different {p q : U.Node} (h : ¬Ext p q) (g : ¬Ext q p) :
    Apart (label p).val (label q).val := by
  obtain ⟨a,z,w,d,hp,hq⟩ := first_split h g
  have lp := nested p _ hp
  have lq := nested q _ hq
  rw [label_child] at lp lq
  exact (siblings_apart (successors (label a)) d).shrink lp lq

def tree (U : Stationary I) : Tree U.Node I where
  root := root U
  ext := Ext
  refl := reflexive
  trans := fun _ _ _ => transitive
  child := child
  edge := fun p z => ⟨child_ext p z,fun e => not_lt_of_ge e.1 (U.lt_next _)⟩
  fork := by
    intro p q h g
    have lt := lt_of_le_of_ne h.1 (fun e => g ((ext_eq h e.symm) ▸ reflexive p))
    exact ⟨_,node_after h lt⟩
  siblings := fun _ _ _ => distinct
  F := fun p => (label p).val
  univ := by intro n;rw [label_root]; exact trivial
  inf := fun p => (label p).property
  along := fun p q h => nested q p h
  split := fun _ _ => different
  bit := fun p => (successors (label p)).bit
  branch := by
    intro p z n
    rw [label_child]
    exact (successors (label p)).branch z n
  two := by
    intro p A
    obtain ⟨z,h⟩ := (successors (label p)).two A
    exact ⟨z,by rw [label_child]; exact h⟩
  thin := by
    intro p c h
    obtain ⟨z,hz⟩ := (successors (label p)).thin c h
    exact ⟨z,by rw [label_child];exact hz⟩
  level := Level U
  wf := U.wf
  countable := U.count
  linear := by
    intro i j
    rcases lt_trichotomy i j with e|e|e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr e)
  orientation := by
    intro i j p q lt hl hr h
    have le := h.1
    rw [hl,hr] at le
    exact not_lt_of_ge le (U.next_lt lt)
  levels := by
    intro i
    by_cases h : IsStep U.toOrdinalBase i
    · rcases h with rfl|⟨j,rfl⟩
      · exact .inl (fun _ => rfl)
      · refine .inr (.inl ⟨j,U.lt_next j,fun p e _ => ?_⟩)
        exact congrArg U.next e
    exact .inr (.inr (fun s hs p hp => limit_node h s hs p hp))
  noClub := no_branch U

theorem tree_fusion (U : Stationary I) : Fusion U.tree := fun p D h _ => hull p D h

/-- The labelled tree, the labels, the thinning and the fusion are
all constructed here from the ordinary ω₁ and stationary-set inputs. -/
theorem coideal (U : Stationary I) :
    ∃ K, Coideal K ∧ Semiselective K ∧ ¬ ∃ V, PPoint V ∧ ∀ A, V A → K A :=
  counterexample U.tree U.tree_fusion

end
end Cano.Stationary
