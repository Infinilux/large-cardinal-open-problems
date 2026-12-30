import KYPortableNameMove
import KYFiniteOrbitAmenability

set_option Elab.async false
set_option maxHeartbeats 1350000

/-! An actual internal chart for check names in any ZF model. Charts
may be externally ill-founded; uniqueness uses only Separation and
the model's own Foundation. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge GroundNameAction
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop)

def graphAt {n} (D G : Fin n) : Formula n :=
  (ba G (.ex (.ex ((Formula.mem 1 D.succ.succ.succ).and (pairAt 2 1 0))))).and
    ((ba D (.ex (pairMemAt G.succ.succ 1 0))).and (functionalAt G))

theorem realize_graphAt {n} (D G : Fin n) (ρ : Fin n → A) :
    realize R (graphAt D G) ρ ↔ GraphOn R (ρ D) (ρ G) := by
  simp only [graphAt,realize,realize_ba,realize_pair,realize_edge,realize_functional]
  exact ⟨fun ⟨home,total,one⟩ => ⟨home,total,one⟩,fun ⟨home,total,one⟩ => ⟨home,total,one⟩⟩

def Row (G top x t : A) : Prop :=
  ∀ p, R p t ↔ ∃ b y, R b x ∧ Edge R G b y ∧ NativePair R p top y

def rowAt {n} (D G top : Fin n) : Formula n :=
  let s (i : Fin n) := i.succ.succ.succ.succ.succ
  ba D (Axioms.all (Axioms.imp (pairMemAt G.succ.succ 1 0)
    (Axioms.all (Axioms.equiv (.mem 0 1)
      (.ex (.ex ((Formula.mem 1 4).and ((pairMemAt (s G) 1 0).and (pairAt 2 (s top) 0)))))))))

theorem realize_rowAt {n} (D G top : Fin n) (ρ : Fin n → A) :
    realize R (rowAt D G top) ρ ↔
      ∀ x, R x (ρ D) → ∀ t, Edge R (ρ G) x t → Row R (ρ G) (ρ top) x t := by
  simp only [rowAt,Row,realize,realize_ba,Axioms.realize_all,Axioms.realize_imp,
    Axioms.realize_equiv,realize_pair,realize_edge]
  rfl

structure Diagram (D G top : A) : Prop where
  transitive : PortableMove.TransitiveSet R D
  graph : GraphOn R D G
  rows : ∀ x, R x D → ∀ t, Edge R G x t → Row R G top x t

def Check (top x y : A) : Prop :=
  ∃ D G, Diagram R D G top ∧ R x D ∧ Edge R G x y

def checkAt {n} (top x y : Fin n) : Formula n :=
  .ex (.ex ((GroundRank.transAt 1).and
    ((graphAt 1 0).and ((rowAt 1 0 top.succ.succ).and
      ((Formula.mem x.succ.succ 1).and (pairMemAt 0 x.succ.succ y.succ.succ))))))

theorem realize_checkAt {n} (top x y : Fin n) (ρ : Fin n → A) :
    realize R (checkAt top x y) ρ ↔ Check R (ρ top) (ρ x) (ρ y) := by
  simp only [checkAt,Check,realize,realize_graphAt R,realize_rowAt R,
    PortableMove.realize_transitiveSet R,realize_edge R]
  exact ⟨fun ⟨D,G,ht,hg,hr,hx,he⟩ => ⟨D,G,⟨ht,hg,hr⟩,hx,he⟩,
    fun ⟨D,G,⟨ht,hg,hr⟩,hx,he⟩ => ⟨D,G,ht,hg,hr,hx,he⟩⟩

variable (M : WModelOfZF R)

private def diffAt {n} (G H x : Fin n) : Formula n :=
  .ex (.ex ((pairMemAt G.succ.succ x.succ.succ 1).and
    ((pairMemAt H.succ.succ x.succ.succ 0).and (.not (.eq 1 0)))))

private theorem realize_diffAt {n} (G H x : Fin n) (ρ : Fin n → A) :
    realize R (diffAt G H x) ρ ↔
      ∃ u v, Edge R (ρ G) (ρ x) u ∧ Edge R (ρ H) (ρ x) v ∧ u≠v := by
  simp only [diffAt,realize,realize_edge R]
  rfl

include M in
/-- Compare any two certified charts on their intersection. The bad
nodes are separated internally, so external well-foundedness is not
invoked even if the charts have nonstandard-height domains. -/
theorem diagram_agreement {D D' G H top : A}
    (hG : Diagram R D G top) (hH : Diagram R D' H top) :
    ∀ x y y', Edge R G x y → Edge R H x y' → y=y' := by
  intro x y y' hy hy'
  by_contra hBad
  let ϕ : InternalZF.Def R
      (fun d => ∃ u v, Edge R G d u ∧ Edge R H d v ∧ u≠v) :=
    ⟨2,diffAt 1 2 0,![G,H],fun d => realize_diffAt R 1 2 0 (extend d ![G,H])⟩
  let S := InternalZF.sep R M D ϕ
  have hne : ∃ a, R a S := ⟨x,(mem_sep R M D ϕ x).mpr
    ⟨hG.graph.edge_index hy,y,y',hy,hy',hBad⟩⟩
  obtain ⟨a,ha,hmin⟩ := (Axioms.realize_axFoundation R).mp (M _ .foundation) S hne
  obtain ⟨haD,t,u,ht,hu,hne'⟩ := (mem_sep R M D ϕ a).mp ha
  have haD' := hH.graph.edge_index hu
  have agree (b s s' : A) (hb : R b a) (hs : Edge R G b s) (hs' : Edge R H b s') : s=s' := by
    by_contra hne''
    exact hmin b hb ((mem_sep R M D ϕ b).mpr ⟨hG.transitive hb haD,s,s',hs,hs',hne''⟩)
  apply hne'
  apply ext R M t u
  intro p
  constructor
  · intro hp
    obtain ⟨b,s,hb,hs,hpair⟩ := (hG.rows a haD t ht p).mp hp
    obtain ⟨s',hs'⟩ := hH.graph.total b (hH.transitive hb haD')
    exact (hH.rows a haD' u hu p).mpr ⟨b,s',hb,hs',(agree b s s' hb hs hs') ▸ hpair⟩
  · intro hp
    obtain ⟨b,s',hb,hs',hpair⟩ := (hH.rows a haD' u hu p).mp hp
    obtain ⟨s,hs⟩ := hG.graph.total b (hG.transitive hb haD)
    exact (hG.rows a haD t ht p).mpr ⟨b,s,hb,hs,(agree b s s' hb hs hs').symm ▸ hpair⟩

include M in
theorem check_unique {top x y y' : A} (h : Check R top x y) (h' : Check R top x y') :
    y=y' := by
  obtain ⟨D,G,hG,_,hx⟩ := h
  obtain ⟨D',H,hH,_,hx'⟩ := h'
  exact diagram_agreement R M hG hH x y y' hx hx'

theorem check_child {top x y b : A} (h : Check R top x y) (hb : R b x) :
    ∃ t, Check R top b t := by
  obtain ⟨D,G,hG,hx,_⟩ := h
  have hbD := hG.transitive hb hx
  obtain ⟨t,ht⟩ := hG.graph.total b hbD
  exact ⟨t,D,G,hG,hbD,ht⟩

#print axioms check_unique
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
