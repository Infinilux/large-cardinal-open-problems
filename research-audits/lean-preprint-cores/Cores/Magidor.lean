import Std

/-!
# Garti–Hayut 3.4. Simultaneous square masters and the I0 parameter

The forcing theorem, support and distributivity facts are kept separate
from the local master argument. The local argument never assumes that the
square forcing is directed closed.
-/
namespace Magidor
open Std
universe u v w z
variable {O : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]

/-- The club predicate includes the order type bound. Need means that
the cofinality is θ. An empty club has no accumulation points. -/
structure Rules (O : Type u) [LT O] where
  allowed : O → Prop
  Need : O → Prop
  Club : O → (O → Prop) → Prop
  Acc : (O → Prop) → O → Prop
  empty : ∀ z, ¬Acc (fun _ => False) z

structure Square (R : Rules O) where
  last : O
  inStage : R.allowed last
  C : O → O → Prop
  legal : ∀ x, x ≤ last → R.Club x (C x) ∨ (¬ R.Need x ∧ C x = fun _ => False)
  coherent : ∀ x, x ≤ last → ∀ y, y < x → R.Acc (C x) y →
    C y = fun z => C x z ∧ z < y

variable {R : Rules O} {P : Type v}
def Extends (s t : Square R) := t.last ≤ s.last ∧ ∀ x, x ≤ t.last → s.C x = t.C x
def Directed (G : P → Prop) (Q : P → Square R) :=
  ∀ p q, G p → G q → ∃ r, G r ∧ Extends (Q r) (Q p) ∧ Extends (Q r) (Q q)

omit [IsLinearOrder O] [LawfulOrderLT O] in
theorem overlap {G : P → Prop} {Q : P → Square R} (hd : Directed G Q)
    {p q x} (hp : G p) (hq : G q) (h : x ≤ (Q p).last) (k : x ≤ (Q q).last) :
    (Q p).C x = (Q q).C x := by
  obtain ⟨r,_,hr,hr'⟩ := hd p q hp hq
  exact (hr.2 _ h).symm.trans (hr'.2 _ k)

/-- In the no-maximum case every old coordinate is read on a long
enough member. The new coordinate is empty and imposes no coherence
conditions on the old ones. -/
theorem close_union {G : P → Prop} {Q : P → Square R} (hd : Directed G Q)
    {b : O} (allowed : R.allowed b) (upper : ∀ p, G p → (Q p).last < b)
    (cof : ∀ x, x < b → ∃ p, G p ∧ x ≤ (Q p).last) (hn : ¬R.Need b) :
    ∃ s : Square R, s.last = b ∧ ∀ p, G p → Extends s (Q p) := by
  classical
  let C := fun x => if hx : x < b then (Q (cof x hx).choose).C x else fun _ => False
  have agrees (p) (hp : G p) (x) (h : x ≤ (Q p).last) : C x = (Q p).C x := by
    have hx := lt_of_le_of_lt h (upper _ hp)
    simp only [C,dite_eq_left hx]
    exact overlap hd (cof x hx).choose_spec.1 hp (cof x hx).choose_spec.2 h
  let s : Square R := {
    last := b
    inStage := allowed
    C := C
    legal := by
      intro x hx
      by_cases h : x < b
      · obtain ⟨p,hp,hpx⟩ := cof x h
        rw [agrees p hp x hpx]
        exact (Q p).legal x hpx
      · have eq : x = b := by grind
        subst x
        exact .inr ⟨hn,by simp only [C,dite_eq_right h]⟩
    coherent := by
      intro x hx y hy ha
      by_cases h : x < b
      · obtain ⟨p,hp,hpx⟩ := cof x h
        rw [agrees p hp x hpx] at ha ⊢
        rw [agrees p hp y (le_trans (le_of_lt hy) hpx)]
        exact (Q p).coherent x hpx y hy ha
      · simp only [C,dite_eq_right h] at ha
        exact False.elim (R.empty y ha)
  }
  exact ⟨s,rfl,fun p hp => ⟨le_of_lt (upper _ hp),agrees p hp⟩⟩

/-- Interface for one active square coordinate. The ambient input
set P consists of *ground* prefixes. G is membership in the projected
generic. A cover may contain arbitrary extra, incompatible conditions.
For a ground B, Active B denotes β ∈ j(E_B), and val evaluates j(u).
A condition reaching u is chosen by ground endpoint density. -/
structure Supply (G : P → Prop) (Q : P → Square R) where
  b : O
  bounded : R.allowed b
  directed : Directed G Q
  upper : ∀ p, G p → (Q p).last ≤ b
  cof : ∀ x, x < b → ∃ p, G p ∧ x ≤ (Q p).last
  small : (P → Prop) → Prop
  ground : (P → Prop) → Prop
  nontrivial : P → Prop
  short : R.Need b → (∀ p, G p → (Q p).last < b) →
    ∃ T, small T ∧ (∀ p, T p → G p ∧ nontrivial p) ∧
      ∀ x, x < b → ∃ p, T p ∧ x ≤ (Q p).last
  cover : ∀ T, small T → ∃ B, ground B ∧ small B ∧ ∀ p, T p → B p
  Active : (P → Prop) → Prop
  support : ∀ B, ground B → ∀ p, B p → nontrivial p → Active B
  Name : Type w
  val : Name → O
  Bound : (P → Prop) → Name → Prop
  Reaches : P → (P → Prop) → Name → Prop
  names : ∀ B, ground B → small B → ∃ u, Bound B u
  transferBound : ∀ B u, Bound B u → Active B → ∀ p, B p → (Q p).last < val u
  density : ∀ B u, Bound B u → ∃ p, G p ∧ Reaches p B u
  transferReach : ∀ p B u, G p → Reaches p B u → Active B → val u ≤ (Q p).last


variable {G : P → Prop} {Q : P → Square R}

/-- Density gives p* before we ask whether β is in the image support.
Select a cofinal witness above its endpoint. That very witness certifies
support membership and contradicts the transferred strict bound. -/
theorem Supply.no_obstruction (D : Supply G Q)
    (h : ∀ p, G p → (Q p).last < D.b) : ¬ R.Need D.b := by
  intro need
  obtain ⟨T,ht,sub,cof⟩ := D.short need h
  obtain ⟨B,hb,hs,incl⟩ := D.cover T ht
  obtain ⟨u,hu⟩ := D.names B hb hs
  obtain ⟨p,hp,reach⟩ := D.density B u hu
  obtain ⟨r,hr,above⟩ := cof _ (h p hp)
  have act := D.support B hb r (incl r hr) (sub r hr).2
  have bound := D.transferBound B u hu act r (incl r hr)
  exact not_lt_of_ge (le_trans (D.transferReach p B u hp reach act) above) bound

theorem Supply.lower (D : Supply G Q) :
    ∃ q : Square R, ∀ p, G p → Extends q (Q p) := by
  by_cases top : ∃ p, G p ∧ (Q p).last = D.b
  · obtain ⟨p,hp,ep⟩ := top
    refine ⟨Q p, fun r hr => ?_⟩
    have le : (Q r).last ≤ (Q p).last := ep.symm ▸ D.upper r hr
    exact ⟨le, fun x hx => overlap D.directed hp hr (le_trans hx le) hx⟩
  · have strict (p) (hp : G p) : (Q p).last < D.b := by
      have h := D.upper p hp
      have he : (Q p).last ≠ D.b := fun he => top ⟨p,hp,he⟩
      grind
    obtain ⟨s,_,he⟩ := close_union D.directed D.bounded strict D.cof (D.no_obstruction strict)
    exact ⟨s,he⟩

/-! ## The simultaneous recursion (1)
Coordinates outside the possible image support use the trivial name.
Each local forcing comparison is tested in every prefix generic through r.
A limit comparison is therefore coordinatewise, never an inference of
filter membership from all of its projections.
-/

variable {I : Type u} [LT I] {N : Type v} {W : Type w} {F : Type z}

/-- Conditions are total sequences of names with a support predicate.
The same predicate handles padded prefixes. W codes generic evaluations.
The finite product can be padded by trivial factors. -/
structure Iteration (I : Type u) [LT I] (N : Type v) (W : Type w)
    (F : Type z) (O : Type u) [LE O] [LT O] where
  wf : WellFounded (α := I) (· < ·)
  top : N
  Valid : (I → N) → Prop
  through : I → W → (I → N) → Prop
  rules : I → W → F → Rules O
  eval : ∀ b g f, N → Square (rules b g f)
  image : Nat → (I → N) → (I → N)
  image_valid : ∀ i p, Valid p → Valid (image i p)
  before : Nat → I → Prop
  active : Nat → I → Prop
  separate : ∀ i j b, active i b → active j b → i = j
  allowed : ∀ q, (∀ b, (¬∃ i, active i b) → q b = top) → Valid q
  restrict : ∀ b g p q, (∀ a, a < b → p a = q a) → through b g p → through b g q
  passive : ∀ i b, before i b → ¬ active i b → ∀ g p, Valid p → through b g p → ∀ f,
    Extends (eval b g f (p b)) (eval b g f (image i p b))

variable (A : Iteration I N W F O)

def At (b : I) (r p : I → N) :=
  ∀ g, A.through b g r → ∀ f, Extends (A.eval b g f (r b)) (A.eval b g f (p b))

def Prefix (b : I) (r p : I → N) := ∀ a, a < b → At A a r p

def LocalMaster (q : I → N) (b : I) :=
  ∀ i, A.before i b → ∀ g, A.through b g q → ∀ p, A.Valid p → A.through b g p →
    ∀ r, A.through b g r → At A b r q → At A b r p →
      ∀ f, Extends (A.eval b g f (r b)) (A.eval b g f (A.image i p b))

/-- At an active stage the earlier prefix is enough to construct the
directed image family over every generic through the master prefix.
The data can be indexed by a projected prefix, or by its padded copies. -/
structure StageFacts : Prop where
  mix : ∀ b q, (∀ g, A.through b g q → ∀ f, ∃ s : Square (A.rules b g f), ∀ i,
    A.active i b → ∀ p, A.Valid p → A.through b g p →
      Extends s (A.eval b g f (A.image i p b))) →
    ∃ name : N, ∀ g, A.through b g q → ∀ i, A.active i b →
      ∀ p, A.Valid p → A.through b g p → ∀ f,
        Extends (A.eval b g f name) (A.eval b g f (A.image i p b))
  supply : ∀ i b, A.active i b → ∀ q, A.Valid q →
    (∀ a, a < b → LocalMaster A q a) →
    ∀ g, A.through b g q → ∀ f,
      Nonempty (Supply.{u,max u v,v} (fun p => A.Valid p ∧ A.through b g p)
        (fun p => A.eval b g f (A.image i p b)))



def Obligation (b : I) (past : ∀ a, a < b → N) (v : N) :=
  (¬ (∃ i, A.active i b) → v = A.top) ∧
  ∀ q, (∀ a h, q a = past a h) → A.Valid q →
    (∀ a, a < b → LocalMaster A q a) →
    ∀ g, A.through b g q → ∀ i, A.active i b →
      ∀ p, A.Valid p → A.through b g p → ∀ f,
        Extends (A.eval b g f v) (A.eval b g f (A.image i p b))

omit [IsLinearOrder O] [LawfulOrderLT O] in
theorem Extends.trans {s t u : Square R} [IsPreorder O]
    (a : Extends s t) (b : Extends t u) : Extends s u :=
  ⟨le_trans b.1 a.1, fun x h => (a.2 x (le_trans h b.1)).trans (b.2 x h)⟩

theorem choose_stage (H : StageFacts A) (b : I) (past : ∀ a, a < b → N) :
    ∃ v, Obligation A b past v := by
  by_cases act : ∃ i, A.active i b
  · by_cases ready : ∃ q, (∀ a h, q a = past a h) ∧ A.Valid q ∧
        ∀ a, a < b → LocalMaster A q a
    · obtain ⟨i,hi⟩ := act
      obtain ⟨q,eq,hq,ih⟩ := ready
      have all : ∀ g, A.through b g q → ∀ f, ∃ s : Square (A.rules b g f),
          ∀ j, A.active j b → ∀ p, A.Valid p → A.through b g p →
            Extends s (A.eval b g f (A.image j p b)) := by
        intro g hg f
        obtain ⟨D⟩ := H.supply i b hi q hq ih g hg f
        obtain ⟨s,hs⟩ := D.lower
        refine ⟨s,fun j hj p hp hp' => ?_⟩
        rw [A.separate j i b hj hi]
        exact hs p ⟨hp,hp'⟩
      obtain ⟨v,hv⟩ := H.mix b q all
      refine ⟨v,fun h => False.elim (h ⟨i,hi⟩),fun z hz _ _ g hg => ?_⟩
      exact hv g (A.restrict _ _ z q (fun a h => (hz a h).trans (eq a h).symm) hg)
    · exact ⟨A.top,fun _ => rfl,fun q eq hq ih => False.elim (ready ⟨q,eq,hq,ih⟩)⟩
  · exact ⟨A.top,fun _ => rfl,fun _ _ _ _ _ _ i hi => False.elim (act ⟨i,hi⟩)⟩

theorem simultaneous (H : StageFacts A) :
    ∃ q, A.Valid q ∧ ∀ b, LocalMaster A q b := by
  let op := fun b past => (choose_stage A H b past).choose
  let q := A.wf.fix op
  have hq (b) : Obligation A b (fun a _ => q a) (q b) := by
    have eq : q b = op b (fun a _ => q a) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (choose_stage A H b _).choose_spec
  have valid : A.Valid q := A.allowed q fun b => (hq b).1
  refine ⟨q, valid, fun b => ?_⟩
  induction b using A.wf.induction with
  | h b ih =>
    intro i hi g hg p hp hg' r hr hrq hrp f
    by_cases act : A.active i b
    · exact (hrq g hr f).trans ((hq b).2 q (fun _ _ => rfl) valid ih g hg i act p hp hg' f)
    · exact (hrp g hr f).trans (A.passive i b hi act g p hp hg' f)

/-- A projected generic filter is tested only at its actual cutoff.
In particular, closure under arbitrary inverse limits of projections
is not an assumption. -/
def Stronger (i : Nat) (r p : I → N) := ∀ b, A.before i b → At A b r p
structure FilterAt (i : Nat) (H : (I → N) → Prop) : Prop where
  valid : ∀ p, H p → A.Valid p
  directed : ∀ p q, H p → H q → ∃ r, H r ∧ Stronger A i r p ∧ Stronger A i r q
  up : ∀ r p, H r → A.Valid p → Stronger A i r p → H p
  projection : ∀ r p b g, H r → A.before i b → Stronger A i r p →
    A.through b g r → A.through b g p

omit [IsLinearOrder O] [LawfulOrderLT O] in
theorem image_filter {q} (master : ∀ b, LocalMaster A q b)
    {i G} (H : FilterAt A i G) (hq : G q) (p) (hp : G p) :
    G (A.image i p) := by
  obtain ⟨r,hr,hp',hq'⟩ := H.directed p q hp hq
  apply H.up r _ hr (A.image_valid i p (H.valid p hp))
  intro b hb g hg f
  exact master b i hb g (H.projection _ _ b g hr hb hq' hg)
    p (H.valid p hp) (H.projection _ _ b g hr hb hp' hg)
    r hg (hq' b hb) (hp' b hb) f


/-! ## The V_{λ+1} parameter and the obstruction at the limit -/

/-- X stands for the new V_λ. Names are in the old V_λ. A ground
well-order codes names by ordinals. The predicates distinguish being a
ground sequence and belonging to the lifted inner model. -/
structure Capture (X : Type u) (Name : Type v) (Ord : Type w) where
  cut : Nat → X → Prop
  exhaust : ∀ x, ∃ n, cut n x
  eval : Name → X → Prop
  bounded : ∀ x : X → Prop, ∀ n, ∃ a, ∀ z, eval a z ↔ x z ∧ cut n z
  code : Name → Ord
  decode : Ord → Name
  inverse : ∀ a, decode (code a) = a
  old : (Nat → Ord) → Prop
  distrib : ∀ f, old f
  inM : (X → Prop) → Prop
  sequence_union : ∀ f, old f → inM (fun z => ∃ n, eval (decode (f n)) z)

theorem Capture.all_subsets {X : Type u} {Name : Type v} {Ord : Type w}
    (C : Capture X Name Ord) (x : X → Prop) : C.inM x := by
  let a := fun n => (C.bounded x n).choose
  let f := fun n => C.code (a n)
  have e : (fun z => ∃ n, C.eval (C.decode (f n)) z) = x := by
    funext z
    apply propext
    simp only [f,C.inverse]
    constructor
    · rintro ⟨n,h⟩
      exact ((C.bounded x n).choose_spec z |>.mp h).1
    · intro h
      obtain ⟨n,hz⟩ := C.exhaust z
      exact ⟨n, ((C.bounded x n).choose_spec z).mpr ⟨h,hz⟩⟩
  exact e ▸ C.sequence_union f (C.distrib f)

/-- The club predicate tests clubs at ordinals of cofinality θ below Λ.
On the upper branch the pulled back club is already cut above θ. -/
structure Coloring (O : Type u) [LT O] where
  θ : O
  cfω : O → Prop
  club : O → (O → Prop) → Prop
  piece : O → O
  otp : O → O
  hit : ∀ D, club θ D → ∀ γ, γ < θ → ∃ z, D z ∧ cfω z ∧ z < θ ∧ piece z = γ
  split : ∀ η D, club η D → η = θ ∨ θ < η
  pull : ∀ η D, θ < η → club η D →
    ∃ c : O → O, ∃ U, club θ U ∧
      ∀ z, U z → cfω z → z < θ → D (c z) ∧ θ < c z ∧ cfω (c z) ∧ otp (c z) = z

def Quilshon (C : Coloring O) :=
  ∃ color : O → O, ∀ η D, C.club η D → ∀ γ, γ < C.θ →
    ∃ x, D x ∧ C.cfω x ∧ color x = γ

omit [LE O] [IsLinearOrder O] [LawfulOrderLT O] in
theorem coloring (C : Coloring O) (asym : ∀ a b : O, a < b → ¬ b < a) :
    Quilshon C := by
  classical
  let color := fun x => if x < C.θ then C.piece x else C.piece (C.otp x)
  refine ⟨color, fun η D hd γ hg => ?_⟩
  rcases C.split η D hd with eq|gt
  · subst η
    obtain ⟨z,hz,hω,hθ,he⟩ := C.hit D hd γ hg
    exact ⟨z,hz,hω,by simp only [color,hθ,ite_true,he]⟩
  · obtain ⟨c,U,hu,hc⟩ := C.pull η D gt hd
    obtain ⟨z,hz,hω,hθ,he⟩ := C.hit U hu γ hg
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hc z hz hω hθ
    exact ⟨c z,h₁,h₃,by simp only [color,asym _ _ h₂,ite_false,h₄,he]⟩


/-- Here O ranges below Λ. The ambient parameters are those of the
extension through q. Lift is the set-forcing lifting criterion followed
by relativization to L of the correct new parameter and tail preservation.
The obstruction is Garti–Hayut Theorem 2.2 for cf Λ = ω. -/
structure Extension (q : I → N) where
  G : Nat → (I → N) → Prop
  generic : ∀ i, FilterAt A i (G i)
  contains : ∀ i, G i q
  X : Nat → Type u
  Name : Nat → Type v
  capture : ∀ i, Capture (X i) (Name i) O
  I0 : Nat → Prop
  lift : ∀ i, (∀ p, G i p → G i (A.image i p)) →
    (∀ x, (capture i).inM x) → I0 i
  square : Nat → Coloring O
  cofinal : ∀ a : O, ∃ i, a ≤ (square i).θ
  MagidorLimit : Prop
  obstruction : MagidorLimit → ∃ a, ∀ i, a ≤ (square i).θ → ¬ Quilshon (square i)

theorem common_condition (H : StageFacts A) :
    ∃ q, A.Valid q ∧ ∀ V : Extension A q,
      (∀ i, V.I0 i) ∧ ¬ V.MagidorLimit := by
  obtain ⟨q,hq,master⟩ := simultaneous A H
  refine ⟨q,hq,fun V => ⟨fun i => ?_,fun hm => ?_⟩⟩
  · exact V.lift i (image_filter A master (V.generic i) (V.contains i))
      (V.capture i).all_subsets
  · obtain ⟨a,ha⟩ := V.obstruction hm
    obtain ⟨i,hi⟩ := V.cofinal a
    exact ha i hi (coloring _ (fun _ _ h h' => by grind))

end Magidor
