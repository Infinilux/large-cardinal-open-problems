import Mitchell.Translation
import Mitchell.Powers

/-! # From one elementary embedding of V to the initial rank map

A sequence of relations with no thread has a rank on its dead nodes.
The rank need not be bounded below λ. We transfer one local decrease
at a time by the full embedding. No external closure assumption on the
target, and no correctness for its computations of well-foundedness,
is needed.
-/
namespace Mitchell
open V
universe u

/-- A global embedding with the critical ladder displayed. All objects
here belong to the pure membership universe, including the rank cuts. -/
structure Embedding (A : Ladder.{u}) where
  j : V.{u} → V.{u}
  target : V.{u} → Prop
  trans : ClassTrans target
  elem : IsElementary j target
  height : j A.D = A.D
  base_fixed : ∀ z, z ∈ᵥ A.level 0 → j z = z
  shift (i) : j (A.level i) = A.level (i+1)

namespace Embedding
variable {A : Ladder.{u}} (E : Embedding A)

noncomputable def restrict (x : A.Carrier) : A.Carrier :=
  A.down (E.j (A.inc x)) (by
    have h := (E.elem.mem E.trans _ _).mpr (A.inside x)
    rwa [E.height] at h)

theorem action (x) : A.inc (E.restrict x) = E.j (A.inc x) := A.inc_down _ _

theorem elementary : Elementary E.restrict where
  pair x y := by
    apply A.inc_inj
    change A.inc (E.restrict (A.pair x y)) = A.inc (A.pair (E.restrict x) (E.restrict y))
    rw [action, A.pair_inc, A.pair_inc, E.elem.op E.trans, action, action]
  transfer {p} hp x := by
    obtain ⟨P,hP,e⟩ := Ladder.code_formula (A := A) hp
    have h := hP.move E.elem E.trans A.D (A.inc x)
    rw [E.height, ← E.action x] at h
    exact (e _).symm.trans (h.trans (e _))

theorem moves (n) : E.restrict L[n] = L[n+1] := by
  apply A.inc_inj
  rw [action, A.inc_level, A.inc_level, E.shift]

theorem map : Map E.restrict where
  toElementary := E.elementary
  cover x := by
    obtain ⟨n,h⟩ := Rank.covers x
    exact ⟨n, by rw [E.moves]; exact grow (Nat.le_add_right _ 1) h⟩

end Embedding

namespace Dead
variable {X : Type u} [Rank X] (R : Nat → X)

def dead (n : Nat) (x : X) : Prop :=
  ¬ ∃ v : Nat → X, v 0 = x ∧ Thread (fun i => R (n+i)) v

theorem propagate {n} {x y : X} (hx : dead R n x) (he : ⟪x, y⟫ ∈ᵣ R n) :
    dead R (n+1) y := by
  rintro ⟨v, rfl, hv⟩
  let t : Nat → X | 0 => x | i+1 => v i
  apply hx
  refine ⟨t, rfl, ?_⟩
  intro i
  cases i with
  | zero => exact he
  | succ i =>
    change ⟪v i, v (i+1)⟫ ∈ᵣ R (n+(i+1))
    rw [show n+(i+1) = n+1+i by omega]
    exact hv i

def down (p q : Nat × X) : Prop :=
  dead R q.1 q.2 ∧ p.1 = q.1 + 1 ∧ ⟪q.2, p.2⟫ ∈ᵣ R q.1

theorem wf : WellFounded (down R) := by
  apply wf_of_no_chain
  intro v hv
  have e (n) : (v n).1 = (v 0).1 + n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [(hv n).2.1, ih]; rfl
  apply (hv 0).1
  refine ⟨fun n => (v n).2, rfl, ?_⟩
  intro n
  change ⟪(v n).2, (v (n+1)).2⟫ ∈ᵣ R ((v 0).1+n)
  rw [← e n]
  exact (hv n).2.2

noncomputable def rank : (Nat × X) → V.{u} :=
  (wf R).fix (C := fun _ => V.{u}) (fun q r =>
    collect (fun p : {p // down R p q} => r p.val p.property))

theorem decreases {n} {x y : X} (hx : dead R n x) (he : ⟪x, y⟫ ∈ᵣ R n) :
    rank R (n+1,y) ∈ᵥ rank R (n,x) := by
  conv => rhs; unfold rank; rw [WellFounded.fix_eq]
  exact mem_collect.mpr ⟨⟨(n+1,y), hx, rfl, he⟩, rfl⟩

/-- At each step the next label belongs to the current label. -/
def Falls (D B G H : V.{u}) : Prop :=
  ∀ x, x ∈ᵥ D → ∀ y, y ∈ᵥ D → op x y ∈ᵥ B →
  ∀ t, t ∈ᵥ G → ∀ w, w ∈ᵥ t → ∀ a, a ∈ᵥ w →
    op x a = t → ∃ b, b ∈ᵥ a ∧ op y b ∈ᵥ H

def Starts (D G K : V.{u}) : Prop :=
  ∀ x, x ∈ᵥ D → ∃ a, a ∈ᵥ K ∧ op x a ∈ᵥ G

theorem bd_starts : Ternary.{u} Starts := by
  intro n D G K hd hg hk
  unfold Starts
  apply BD.all hd
  apply BD.some hk.old
  exact bd_edge Var.new.old .new hg.old.old

theorem bd_falls : Quaternary.{u} Falls := by
  intro n D B G H hd hb hg hh
  unfold Falls
  apply BD.all hd
  apply BD.all hd.old
  apply BD.imp (bd_edge Var.new.old .new hb.old.old)
  apply BD.all hg.old.old
  apply BD.all Var.new
  apply BD.all Var.new
  apply BD.imp (bd_op Var.new.old.old.old.old .new Var.new.old.old)
  apply BD.some Var.new
  exact bd_edge Var.new.old.old.old.old .new hh.old.old.old.old.old.old

theorem move_falls {j : V.{u} → V.{u}} {M} (hj : IsElementary j M) (hm : ClassTrans M)
    (D B G H : V.{u}) : Falls D B G H → Falls (j D) (j B) (j G) (j H) := by
  let v : Env 4 := push D (push B (push G (push H Fin.elim0)))
  have hp := bd_falls (a := fun z : Env 4 => z 0) (x := fun z => z 1)
    (y := fun z => z 2) (z := fun z => z 3)
    ⟨0, fun _ => rfl⟩ ⟨1, fun _ => rfl⟩ ⟨2, fun _ => rfl⟩ ⟨3, fun _ => rfl⟩
  exact (BD.move hj hm hp v).mpr

theorem descend {D B G H : V.{u}} (h : Falls D B G H) {x y a}
    (hx : x ∈ᵥ D) (hy : y ∈ᵥ D) (he : op x y ∈ᵥ B) (ha : op x a ∈ᵥ G) :
    ∃ b, b ∈ᵥ a ∧ op y b ∈ᵥ H :=
  h x hx y hy he (op x a) ha (duo x a) (mem_duo.mpr (.inr rfl)) a
    (mem_duo.mpr (.inr rfl)) rfl

end Dead
end Mitchell

namespace Mitchell.Embedding
open Mitchell.V Mitchell.Dead
universe u
variable {A : Ladder.{u}} (E : Embedding A)

theorem complete : CC E.restrict := by
  rintro R ⟨v, hv⟩
  apply Classical.byContradiction
  intro none
  have dead0 (x) : dead R 0 x := by
    rintro ⟨w, _, hw⟩
    simp only [Nat.zero_add] at hw
    exact none ⟨w, hw⟩
  let G := fun n => collect (fun x : {x // dead R n x} =>
    op (A.inc x.val) (rank R (n, x.val)))
  let K := collect (fun x => rank R (0,x))
  have h0 : Starts A.D (G 0) K := by
    intro z hz
    obtain ⟨x, rfl⟩ := A.exists_inc hz
    exact ⟨_, mem_collect.mpr ⟨x, rfl⟩, mem_collect.mpr ⟨⟨x,dead0 x⟩, rfl⟩⟩
  have hstep (n) : Falls A.D (A.inc (R n)) (G n) (G (n+1)) := by
    intro z hz u hu he t ht w _ a _ eq
    obtain ⟨x, rfl⟩ := A.exists_inc hz
    obtain ⟨y, rfl⟩ := A.exists_inc hu
    obtain ⟨i, hi⟩ := mem_collect.mp ht
    obtain ⟨hi', ha⟩ := op_inj (hi.trans eq.symm)
    have hx : i.val = x := A.inc_inj hi'
    rw [← A.pair_inc] at he
    have edge : ⟪x, y⟫ ∈ᵣ R n := he
    have hd : dead R n x := hx ▸ i.property
    rw [← ha, hx]
    exact ⟨_, decreases R hd edge, mem_collect.mpr ⟨⟨y, propagate R hd edge⟩, rfl⟩⟩
  have init := (bd_starts.move E.elem E.trans _ _ _).mpr h0
  rw [E.height] at init
  obtain ⟨y, _, hy⟩ := init _ (A.inside (v 0))
  let Label := fun n => {a // op (A.inc (v n)) a ∈ᵥ E.j (G n)}
  have step (n) (a : Label n) : ∃ b : Label (n+1), b.val ∈ᵥ a.val := by
    have hm := move_falls E.elem E.trans _ _ _ _ (hstep n)
    rw [E.height, ← E.action] at hm
    have edge : op (A.inc (v n)) (A.inc (v (n+1))) ∈ᵥ A.inc (E.restrict (R n)) := by
      rw [← A.pair_inc]
      exact hv n
    obtain ⟨b, hb, hb'⟩ := descend hm (A.inside _) (A.inside _) edge a.property
    exact ⟨⟨b, hb'⟩, hb⟩
  let path : ∀ n, Label n := Nat.rec (motive := Label) ⟨y, hy⟩ (fun n a => (step n a).choose)
  exact no_chain V.wf (fun n => (path n).val) (fun n => (step n (path n)).choose_spec)

theorem start : Start E.restrict where
  toGood := ⟨E.map, E.complete⟩
  shift := E.moves
  fixed x hx := by
    apply A.inc_inj
    rw [E.action]
    apply E.base_fixed
    rw [← A.inc_level]
    exact hx

end Mitchell.Embedding
