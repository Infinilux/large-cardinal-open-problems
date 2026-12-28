import Mathlib.ModelTheory.Graph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.ModelTheory.Types
import Mathlib.Data.Finsupp.NeLocus
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-!
# Fixed-alphabet Hamming products: complete limit theory and model classification

Benediktsson–Macpherson–Adler, arXiv:2610.40054v1 §6;
Benediktsson, PhD thesis (2021), chapter 7, p.111 (fixed-q regime).

Verified scope: for every fixed q ≥ 2 and d → ∞, every first-order
sentence of H(d,q) has an eventual truth value; the resulting complete
theory has exactly the nonempty disjoint unions of finitary Hamming
products with infinitely many directions and q symbols per direction
as its models (theorems `fixed_q_limit`, `limitTheory_complete` and
`fixed_q_model_classification`).

This file does not formalize omega-stability, Morley rank, or monadic
dependence, nor the two other parameter regimes. It is the complete
fixed-q convergence/classification portion of the paper proof, not a
claim that the entire wider research direction has been formalized.

We represent finitary Hamming components using actual finitely supported
functions over a common alphabet (e.g. ZMod q) and perform a bounded
back-and-forth argument in Mathlib's first-order graph language. The
model classification is proved by first-order transfer of the local
profile axioms, followed by explicit global coordinate reconstruction.
-/

namespace HammingLimit
open Set Function Finsupp FirstOrder
open scoped Classical BigOperators
noncomputable section
universe u v u' v' w
variable (K : Type w) [AddCommGroup K]

/-- A common reservoir of direction labels is used to avoid dependent
transport between components. The allowed directions can vary arbitrarily
with the component. Disjoint reservoirs give the usual dependent family
of products. -/
structure Frame where
  C : Type u
  D : Type v
  allowed : C → Set D

structure Vertex (F : Frame.{u,v}) where
  comp : F.C
  coord : F.D →₀ K
  valid : ∀ d, coord d ≠ 0 → d ∈ F.allowed comp

variable {K} {F : Frame.{u,v}} {G : Frame.{u',v'}}

@[ext] theorem Vertex.ext' {x y : Vertex K F}
    (hc : x.comp = y.comp) (ha : x.coord = y.coord) : x = y := by
  cases x
  cases y
  cases hc
  cases ha
  rfl

/-- Distances within a component are support sizes of coordinate differences. -/
def dist (x y : Vertex K F) : ℕ := (x.coord - y.coord).support.card

/-- Across different components the bounded-distance relation is false. -/
def Close (r : ℕ) (x y : Vertex K F) : Prop := x.comp = y.comp ∧ dist x y ≤ r

theorem dist_comm (x y : Vertex K F) : dist x y = dist y x := by
  rw [dist,dist,← Finsupp.neLocus_eq_support_sub,← Finsupp.neLocus_eq_support_sub,
    Finsupp.neLocus_comm]

theorem dist_self (x : Vertex K F) : dist x x = 0 := by simp [dist]

theorem dist_eq_zero_iff (x y : Vertex K F) : dist x y = 0 ↔ x.coord = y.coord := by
  simp [dist,sub_eq_zero]

theorem dist_triangle (x y z : Vertex K F) : dist x z ≤ dist x y + dist y z := by
  have h : x.coord - z.coord = (x.coord-y.coord)+(y.coord-z.coord) := by abel
  rw [dist,h]
  exact (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

theorem close_symm {r : ℕ} {x y : Vertex K F} (h : Close r x y) : Close r y x :=
  ⟨h.1.symm,(dist_comm y x).trans_le h.2⟩

theorem close_refl (r : ℕ) (x : Vertex K F) : Close r x x :=
  ⟨rfl,by simp [dist_self]⟩

theorem close_mono {r s : ℕ} {x y : Vertex K F} (h : Close r x y) (hrs : r ≤ s) :
    Close s x y := ⟨h.1,h.2.trans hrs⟩

theorem close_triangle {r s : ℕ} {x y z : Vertex K F}
    (hxy : Close r x y) (hyz : Close s y z) : Close (r+s) x z :=
  ⟨hxy.1.trans hyz.1, (dist_triangle x y z).trans (Nat.add_le_add hxy.2 hyz.2)⟩

theorem close_zero_iff (x y : Vertex K F) : Close 0 x y ↔ x = y := by
  constructor
  · intro h
    exact Vertex.ext' h.1 ((dist_eq_zero_iff x y).mp (Nat.eq_zero_of_le_zero h.2))
  · rintro rfl
    exact close_refl _ _

/-- Actual simple Hamming graph. -/
def hammingGraph (K : Type w) [AddCommGroup K] (F : Frame.{u,v}) :
    SimpleGraph (Vertex K F) where
  Adj x y := x.comp = y.comp ∧ dist x y = 1
  symm := ⟨fun _ _ h => ⟨h.1.symm,(dist_comm _ _).trans h.2⟩⟩
  loopless := ⟨fun x h => by have := h.2; rw [dist_self] at this; contradiction⟩

theorem adj_iff_close (x y : Vertex K F) :
    (hammingGraph K F).Adj x y ↔ Close 1 x y ∧ ¬ Close 0 x y := by
  constructor
  · intro h
    exact ⟨⟨h.1,h.2.le⟩,fun h0 => by have hd := h.2; have hn := h0.2; omega⟩
  · rintro ⟨hc,hn⟩
    have hd : dist x y ≠ 0 := fun he => hn ⟨hc.1,he.le⟩
    exact ⟨hc.1,by have hl := hc.2; omega⟩

/-- There are at least N directions in every component, formulated by
the availability of a fresh direction outside any smaller finite set.
This includes infinite direction sets without a cardinality choice. -/
def Enough (F : Frame.{u,v}) (N : ℕ) : Prop :=
  ∀ c : F.C, ∀ S : Finset F.D, S.card < N → ∃ d, d ∈ F.allowed c ∧ d ∉ S

theorem Enough.mono {N M : ℕ} {F : Frame.{u,v}} (h : Enough F N) (hM : M ≤ N) :
    Enough F M := fun c S hs => h c S (hs.trans_le hM)

theorem enough_of_infinite (F : Frame.{u,v})
    (h : ∀ c, (F.allowed c).Infinite) (N : ℕ) : Enough F N := by
  intro c S _
  by_contra! hn
  exact (h c) (S.finite_toSet.subset hn)

/-- A finite matching of directions, anchored at two vertices. We keep
both partial inverse functions and their exact finite domains.
The global values outside the chosen sets are immaterial. -/
structure Patch (x : Vertex K F) (y : Vertex K G) where
  left : Finset F.D
  right : Finset G.D
  toFun : F.D → G.D
  invFun : G.D → F.D
  left_allowed : ∀ d ∈ left, d ∈ F.allowed x.comp
  right_allowed : ∀ d ∈ right, d ∈ G.allowed y.comp
  left_inv : ∀ d ∈ left, toFun d ∈ right ∧ invFun (toFun d) = d
  right_inv : ∀ d ∈ right, invFun d ∈ left ∧ toFun (invFun d) = d

namespace Patch
variable {x : Vertex K F} {y : Vertex K G} (P : Patch x y)

def equiv : (↑P.left : Type v) ≃ (↑P.right : Type v') where
  toFun a := ⟨P.toFun a.1,(P.left_inv _ a.2).1⟩
  invFun b := ⟨P.invFun b.1,(P.right_inv _ b.2).1⟩
  left_inv a := Subtype.ext (P.left_inv _ a.2).2
  right_inv b := Subtype.ext (P.right_inv _ b.2).2

theorem card_eq : P.left.card = P.right.card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr P.equiv

theorem injectiveOn : Set.InjOn P.toFun (↑P.left : Set F.D) := by
  intro a ha b hb he
  exact (P.left_inv a ha).2.symm.trans ((congrArg P.invFun he).trans (P.left_inv b hb).2)

/-- Reverse the same finite matching. -/
def symm : Patch y x :=
  ⟨P.right,P.left,P.invFun,P.toFun,P.right_allowed,P.left_allowed,P.right_inv,P.left_inv⟩

/-- Matched points differ from the corresponding anchors on finitely
many matched directions and have identical normalized values there. -/
def Matches (a : Vertex K F) (b : Vertex K G) : Prop :=
  a.comp = x.comp ∧ b.comp = y.comp ∧
    (a.coord-x.coord).support ⊆ P.left ∧ (b.coord-y.coord).support ⊆ P.right ∧
    ∀ d ∈ P.left, (a.coord-x.coord) d = (b.coord-y.coord) (P.toFun d)

theorem matches_self : P.Matches x y := by
  exact ⟨rfl,rfl,by simp,by simp,by simp⟩

theorem matches_symm {a : Vertex K F} {b : Vertex K G} (h : P.Matches a b) :
    P.symm.Matches b a := by
  refine ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,?_⟩
  intro d hd
  have he := h.2.2.2.2 (P.invFun d) (P.right_inv d hd).1
  rw [(P.right_inv d hd).2] at he
  exact he.symm

/-- Matched supported vectors have equal support cardinality. -/
theorem support_card_eq {a : F.D →₀ K} {b : G.D →₀ K}
    (ha : a.support ⊆ P.left) (hb : b.support ⊆ P.right)
    (hm : ∀ d ∈ P.left, a d = b (P.toFun d)) : a.support.card = b.support.card := by
  have h₁ (d : F.D) (hd : d ∈ a.support) : P.toFun d ∈ b.support := by
    rw [Finsupp.mem_support_iff,← hm d (ha hd)]
    exact Finsupp.mem_support_iff.mp hd
  have h₂ (d : G.D) (hd : d ∈ b.support) : P.invFun d ∈ a.support := by
    rw [Finsupp.mem_support_iff,hm _ (P.right_inv _ (hb hd)).1,(P.right_inv _ (hb hd)).2]
    exact Finsupp.mem_support_iff.mp hd
  let e : (↑a.support : Type v) ≃ (↑b.support : Type v') := {
    toFun := fun d => ⟨P.toFun d.1,h₁ d.1 d.2⟩
    invFun := fun d => ⟨P.invFun d.1,h₂ d.1 d.2⟩
    left_inv := fun d => Subtype.ext (P.left_inv _ (ha d.2)).2
    right_inv := fun d => Subtype.ext (P.right_inv _ (hb d.2)).2 }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem matches_dist {a₁ a₂ : Vertex K F} {b₁ b₂ : Vertex K G}
    (h₁ : P.Matches a₁ b₁) (h₂ : P.Matches a₂ b₂) : dist a₁ a₂ = dist b₁ b₂ := by
  have hf : a₁.coord-a₂.coord = (a₁.coord-x.coord)-(a₂.coord-x.coord) := by abel
  have hg : b₁.coord-b₂.coord = (b₁.coord-y.coord)-(b₂.coord-y.coord) := by abel
  rw [dist,dist,hf,hg]
  apply P.support_card_eq
  · exact Finsupp.support_sub.trans (Finset.union_subset h₁.2.2.1 h₂.2.2.1)
  · exact Finsupp.support_sub.trans (Finset.union_subset h₁.2.2.2.1 h₂.2.2.2.1)
  · intro d hd
    change (a₁.coord-x.coord) d - (a₂.coord-x.coord) d =
      (b₁.coord-y.coord) (P.toFun d) - (b₂.coord-y.coord) (P.toFun d)
    rw [h₁.2.2.2.2 d hd,h₂.2.2.2.2 d hd]

theorem matches_close {a₁ a₂ : Vertex K F} {b₁ b₂ : Vertex K G}
    (h₁ : P.Matches a₁ b₁) (h₂ : P.Matches a₂ b₂) (r : ℕ) :
    Close r a₁ a₂ ↔ Close r b₁ b₂ := by
  have ha : a₁.comp = a₂.comp := h₁.1.trans h₂.1.symm
  have hb : b₁.comp = b₂.comp := h₁.2.1.trans h₂.2.1.symm
  simp [Close,ha,hb,P.matches_dist h₁ h₂]

/-- Change the anchors to an already matched pair; the chosen directions
and their matching remain unchanged. -/
def recenter {a : Vertex K F} {b : Vertex K G} (h : P.Matches a b) : Patch a b where
  left := P.left
  right := P.right
  toFun := P.toFun
  invFun := P.invFun
  left_allowed := fun d hd => h.1.symm ▸ P.left_allowed d hd
  right_allowed := fun d hd => h.2.1.symm ▸ P.right_allowed d hd
  left_inv := P.left_inv
  right_inv := P.right_inv

theorem matches_recenter {a₁ a₂ : Vertex K F} {b₁ b₂ : Vertex K G}
    (h₁ : P.Matches a₁ b₁) (h₂ : P.Matches a₂ b₂) :
    (P.recenter h₁).Matches a₂ b₂ := by
  have hf : a₂.coord-a₁.coord = (a₂.coord-x.coord)-(a₁.coord-x.coord) := by abel
  have hg : b₂.coord-b₁.coord = (b₂.coord-y.coord)-(b₁.coord-y.coord) := by abel
  refine ⟨h₂.1.trans h₁.1.symm,h₂.2.1.trans h₁.2.1.symm,?_,?_,?_⟩
  · rw [hf]
    exact Finsupp.support_sub.trans (Finset.union_subset h₂.2.2.1 h₁.2.2.1)
  · rw [hg]
    exact Finsupp.support_sub.trans (Finset.union_subset h₂.2.2.2.1 h₁.2.2.2.1)
  · intro d hd
    change (a₂.coord-a₁.coord) d = (b₂.coord-b₁.coord) (P.toFun d)
    rw [hf,hg]
    change (a₂.coord-x.coord) d - (a₁.coord-x.coord) d =
      (b₂.coord-y.coord) (P.toFun d) - (b₁.coord-y.coord) (P.toFun d)
    rw [h₂.2.2.2.2 d hd,h₁.2.2.2.2 d hd]

/-- No chosen directions: for a singleton marked tuple. -/
def empty [Nonempty F.D] [Nonempty G.D] (x : Vertex K F) (y : Vertex K G) :
    Patch x y :=
  ⟨∅,∅,fun _ => Classical.choice ‹Nonempty G.D›,fun _ => Classical.choice ‹Nonempty F.D›,
    by simp,by simp,by simp,by simp⟩

/-- Extending a patch preserves both finite domains and the old
coordinate matching. -/
def Extends (Q : Patch x y) : Prop :=
    P.left ⊆ Q.left ∧ P.right ⊆ Q.right ∧ ∀ d ∈ P.left, Q.toFun d = P.toFun d

theorem extends_refl : P.Extends P := ⟨le_rfl,le_rfl,fun _ _ => rfl⟩

theorem extends_trans {Q R : Patch x y} (h₁ : P.Extends Q) (h₂ : Q.Extends R) :
    P.Extends R := ⟨h₁.1.trans h₂.1,h₁.2.1.trans h₂.2.1,
      fun d hd => (h₂.2.2 d (h₁.1 hd)).trans (h₁.2.2 d hd)⟩

theorem matches_extend {a : Vertex K F} {b : Vertex K G} {Q : Patch x y}
    (he : P.Extends Q) (h : P.Matches a b) : Q.Matches a b := by
  refine ⟨h.1,h.2.1,h.2.2.1.trans he.1,h.2.2.2.1.trans he.2.1,?_⟩
  intro d hd
  by_cases hd' : d ∈ P.left
  · rw [he.2.2 d hd']
    exact h.2.2.2.2 d hd'
  · have ha : (a.coord-x.coord) d = 0 := Finsupp.notMem_support_iff.mp
      (fun hmem => hd' (h.2.2.1 hmem))
    have hnot : Q.toFun d ∉ P.right := by
      intro hmem
      let d' := P.invFun (Q.toFun d)
      have hd'₂ : d' ∈ P.left := (P.right_inv _ hmem).1
      have hQ : Q.toFun d' = Q.toFun d := (he.2.2 _ hd'₂).trans (P.right_inv _ hmem).2
      have heq : d' = d := Q.injectiveOn (he.1 hd'₂) hd hQ
      exact hd' (heq ▸ hd'₂)
    have hb : (b.coord-y.coord) (Q.toFun d) = 0 := Finsupp.notMem_support_iff.mp
      (fun hmem => hnot (h.2.2.2.1 hmem))
    rw [ha,hb]

/-- Add a new direction on each side of the patch. -/
def addOne (d : F.D) (e : G.D) (hd : d ∉ P.left) (he : e ∉ P.right)
    (hda : d ∈ F.allowed x.comp) (hea : e ∈ G.allowed y.comp) : Patch x y where
  left := insert d P.left
  right := insert e P.right
  toFun i := if i = d then e else P.toFun i
  invFun j := if j = e then d else P.invFun j
  left_allowed := fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact hda
    · exact P.left_allowed _ h
  right_allowed := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact hea
    · exact P.right_allowed _ h
  left_inv := fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl|h
    · simp
    · have hne : i ≠ d := fun hh => hd (hh ▸ h)
      have hne' : P.toFun i ≠ e := fun hh => he (hh ▸ (P.left_inv _ h).1)
      simp [hne,hne',(P.left_inv _ h).1,(P.left_inv _ h).2]
  right_inv := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl|h
    · simp
    · have hne : j ≠ e := fun hh => he (hh ▸ h)
      have hne' : P.invFun j ≠ d := fun hh => hd (hh ▸ (P.right_inv _ h).1)
      simp [hne,hne',(P.right_inv _ h).1,(P.right_inv _ h).2]

theorem addOne_extends (d : F.D) (e : G.D) (hd : d ∉ P.left) (he : e ∉ P.right)
    (hda : d ∈ F.allowed x.comp) (hea : e ∈ G.allowed y.comp) :
    P.Extends (P.addOne d e hd he hda hea) := by
  refine ⟨Finset.subset_insert _ _,Finset.subset_insert _ _,?_⟩
  intro i hi
  have hne : i ≠ d := fun hh => hd (hh ▸ hi)
  simp [addOne,hne]

/-- Extend to all directions in a finite set U on the left, provided
the other component has enough directions. No global isomorphism of
the ambient components is assumed. -/
theorem extendTo (U : Finset F.D) (hU : ∀ d ∈ U, d ∈ F.allowed x.comp)
    (N : ℕ) (hG : Enough G N) (hcap : P.left.card + U.card ≤ N) :
    ∃ Q : Patch x y, P.Extends Q ∧ Q.left = P.left ∪ U := by
  induction U using Finset.induction_on with
  | empty => exact ⟨P,P.extends_refl,by simp⟩
  | @insert d U hd ih =>
    have hcap' : P.left.card + U.card ≤ N := by
      rw [Finset.card_insert_of_notMem hd] at hcap
      omega
    obtain ⟨Q,he,hQ⟩ := ih (fun i hi => hU i (Finset.mem_insert_of_mem hi)) hcap'
    by_cases hm : d ∈ Q.left
    · refine ⟨Q,he,?_⟩
      rw [Finset.union_insert,← hQ,Finset.insert_eq_of_mem hm]
    · have hQl : Q.left.card ≤ P.left.card + U.card := by
        rw [hQ]
        exact Finset.card_union_le _ _
      have hQr : Q.right.card < N := by
        rw [← Q.card_eq]
        rw [Finset.card_insert_of_notMem hd] at hcap
        omega
      obtain ⟨e,hea,hen⟩ := hG y.comp Q.right hQr
      let R := Q.addOne d e hm hen (hU _ (Finset.mem_insert_self _ _)) hea
      have hR : Q.Extends R := Q.addOne_extends _ _ _ _ _ _
      refine ⟨R,P.extends_trans he hR,?_⟩
      change insert d Q.left = P.left ∪ insert d U
      rw [hQ,Finset.union_insert]

/-- Move a finite-support normalized vector into the matched directions,
putting zero elsewhere. -/
def transport (a : F.D →₀ K) : G.D →₀ K :=
  Finsupp.onFinset P.right (fun e => if e ∈ P.right then a (P.invFun e) else 0)
    (by intro e he; by_contra hn; exact he (by simp [hn]))

theorem transport_support (a : F.D →₀ K) : (P.transport a).support ⊆ P.right :=
  Finsupp.support_onFinset_subset

theorem transport_value (a : F.D →₀ K) (d : F.D) (hd : d ∈ P.left) :
    P.transport a (P.toFun d) = a d := by
  rw [transport,Finsupp.onFinset_apply]
  simp [(P.left_inv d hd).1,(P.left_inv d hd).2]

/-- Produce a matching point from its normalized difference vector. -/
def transportVertex (a : Vertex K F) : Vertex K G where
  comp := y.comp
  coord := y.coord + P.transport (a.coord-x.coord)
  valid := by
    intro d hd
    have hs : d ∈ y.coord.support ∪ (P.transport (a.coord-x.coord)).support :=
      Finsupp.support_add (Finsupp.mem_support_iff.mpr hd)
    rcases Finset.mem_union.mp hs with h|h
    · exact y.valid d (Finsupp.mem_support_iff.mp h)
    · exact P.right_allowed d (P.transport_support _ h)

theorem transportVertex_matches (a : Vertex K F) (hc : a.comp = x.comp)
    (hs : (a.coord-x.coord).support ⊆ P.left) : P.Matches a (P.transportVertex a) := by
  have he : (P.transportVertex a).coord-y.coord = P.transport (a.coord-x.coord) := by
    change y.coord + P.transport (a.coord-x.coord) - y.coord = _
    abel
  refine ⟨hc,rfl,hs,?_ ,?_⟩
  · rw [he]
    exact P.transport_support _
  · intro d hd
    rw [he,P.transport_value _ _ hd]

end Patch

/-- Choose any prescribed number of distinct available directions in a
single component. -/
theorem enough_finset {F : Frame.{u,v}} {N n : ℕ} (hF : Enough F N)
    (hn : n ≤ N) (c : F.C) : ∃ S : Finset F.D, S.card = n ∧ ∀ d ∈ S, d ∈ F.allowed c := by
  induction n with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,hs,hSa⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨d,hd,hnS⟩ := hF c S (by omega)
    exact ⟨insert d S,by rw [Finset.card_insert_of_notMem hnS,hs],
      fun i hi => (Finset.mem_insert.mp hi).elim (fun h => h.symm ▸ hd) (hSa i)⟩

/-- Given n marked points, n(r+1) available directions suffice to obtain
a point at distance greater than r from every marked point: allocate
a disjoint block of r+1 differing directions to each point. -/
theorem exists_far [Nontrivial K] [Nonempty F.C] (a : Fin n → Vertex K F)
    (r N : ℕ) (hF : Enough F N) (hcap : n*(r+1) ≤ N) :
    ∃ x : Vertex K F, ∀ i, ¬ Close r (a i) x := by
  obtain ⟨c⟩ := ‹Nonempty F.C›
  obtain ⟨U,hU,hUa⟩ := enough_finset hF hcap c
  let e : (Fin n × Fin (r+1)) ≃ (↑U : Type v) :=
    Fintype.equivOfCardEq (by simp [hU])
  obtain ⟨k,hk⟩ := exists_ne (0 : K)
  let f (d : F.D) : K := if hd : d ∈ U then
    (a (e.symm ⟨d,hd⟩).1).coord d + k else 0
  let p : F.D →₀ K := Finsupp.onFinset U f (by
    intro d hd
    by_contra hn
    exact hd (by simp [f,hn]))
  let x : Vertex K F := ⟨c,p,fun d hd => hUa d (Finsupp.support_onFinset_subset (Finsupp.mem_support_iff.mpr hd))⟩
  refine ⟨x,?_⟩
  intro i hclose
  have hd : ∀ j : Fin (r+1), (e (i,j)).1 ∈ ((a i).coord-x.coord).support := by
    intro j
    let d := e (i,j)
    have he : e.symm d = (i,j) := e.symm_apply_apply _
    rw [Finsupp.mem_support_iff,Finsupp.sub_apply]
    change (a i).coord d.1 - p d.1 ≠ 0
    have hpval : p d.1 = (a i).coord d.1 + k := by
      change Finsupp.onFinset U f _ d.1 = _
      rw [Finsupp.onFinset_apply]
      simp only [f,dite_eq_left d.2]
      have he' : e.symm ⟨d.1,d.2⟩ = (i,j) := he
      rw [he']
    rw [hpval]
    intro hz
    have heq := sub_eq_zero.mp hz
    exact hk (add_left_cancel (heq.symm.trans (add_zero _).symm))
  let g : Fin (r+1) → ↑((a i).coord-x.coord).support := fun j => ⟨(e (i,j)).1,hd j⟩
  have hginj : Function.Injective g := by
    intro j l h
    have he : (e (i,j)).1 = (e (i,l)).1 :=
      congrArg (fun d : ↑((a i).coord-x.coord).support => d.1) h
    exact congrArg Prod.snd (e.injective (Subtype.ext he))
  have hcard := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_fin,Fintype.card_coe] at hcard
  have hb := hclose.2
  change ((a i).coord-x.coord).support.card ≤ r at hb
  omega

/-- The local back-and-forth invariant. At each marked vertex record a
patch matching all marked points within radius r; the same indices lie
within radius r on the other side. Each patch uses at most B directions.
Different anchors need not use the same patch. -/
def Good (r B : ℕ) (a : Fin n → Vertex K F) (b : Fin n → Vertex K G) : Prop :=
  ∀ i, ∃ P : Patch (a i) (b i), P.left.card ≤ B ∧
    ∀ j, (Close r (a i) (a j) ↔ Close r (b i) (b j)) ∧
      (Close r (a i) (a j) → P.Matches (a j) (b j))

theorem Good.symm {r B : ℕ} {a : Fin n → Vertex K F} {b : Fin n → Vertex K G}
    (h : Good r B a b) : Good r B b a := by
  intro i
  obtain ⟨P,hB,hP⟩ := h i
  refine ⟨P.symm,by rw [show P.symm.left = P.right from rfl,← P.card_eq]; exact hB,?_⟩
  intro j
  exact ⟨(hP j).1.symm,fun hcl => P.matches_symm ((hP j).2 ((hP j).1.mpr hcl))⟩

theorem Good.shrink {r s B C : ℕ} {a : Fin n → Vertex K F} {b : Fin n → Vertex K G}
    (h : Good r B a b) (hs : s ≤ r) (hB : B ≤ C) : Good s C a b := by
  intro i
  obtain ⟨P,hsize,hP⟩ := h i
  have he (j : Fin n) : Close s (a i) (a j) ↔ Close s (b i) (b j) := by
    constructor
    · intro hcl
      exact (P.matches_close P.matches_self ((hP j).2 (close_mono hcl hs)) s).mp hcl
    · intro hcl
      exact (P.matches_close P.matches_self ((hP j).2 ((hP j).1.mpr (close_mono hcl hs))) s).mpr hcl
  exact ⟨P,hsize.trans hB,fun j => ⟨he j,fun hcl => (hP j).2 (close_mono hcl hs)⟩⟩

theorem Good.close_iff {r s B : ℕ} {a : Fin n → Vertex K F} {b : Fin n → Vertex K G}
    (h : Good r B a b) (hs : s ≤ r) (i j : Fin n) :
    Close s (a i) (a j) ↔ Close s (b i) (b j) := by
  obtain ⟨_,_,hP⟩ := h.shrink hs (le_refl B) i
  exact (hP j).1

theorem Good.atomic {r B : ℕ} {a : Fin n → Vertex K F} {b : Fin n → Vertex K G}
    (h : Good r B a b) (hr : 1 ≤ r) :
    (∀ i j, a i = a j ↔ b i = b j) ∧
      (∀ i j, (hammingGraph K F).Adj (a i) (a j) ↔ (hammingGraph K G).Adj (b i) (b j)) := by
  have h₀ (i j : Fin n) : Close 0 (a i) (a j) ↔ Close 0 (b i) (b j) :=
    h.close_iff (Nat.zero_le _) i j
  have h₁ (i j : Fin n) : Close 1 (a i) (a j) ↔ Close 1 (b i) (b j) :=
    h.close_iff hr i j
  exact ⟨fun i j => (close_zero_iff _ _).symm.trans ((h₀ i j).trans (close_zero_iff _ _)),
    fun i j => by rw [adj_iff_close,adj_iff_close,h₀ i j,h₁ i j]⟩

theorem close_comm_iff {r : ℕ} {x y : Vertex K F} : Close r x y ↔ Close r y x :=
  ⟨close_symm,close_symm⟩

/-- One move of the finite-radius game. Shrinking the radius by a factor
of three suffices: all old points needed when recentering at a neighbour
of the new point belonged to the old anchor's radius-3r patch. -/
theorem Good.extend [Nontrivial K] [Nonempty F.D] [Nonempty G.D] [Nonempty G.C]
    {r B N : ℕ} {a : Fin n → Vertex K F} {b : Fin n → Vertex K G}
    (h : Good (3*r) B a b) (hG : Enough G N) (hcap : B+r ≤ N)
    (hfar : n*(r+1) ≤ N) (z : Vertex K F) :
    ∃ w : Vertex K G, Good r (B+r) (Fin.snoc a z) (Fin.snoc b w) := by
  have hsmall := h.shrink (s:=r) (C:=B+r) (by omega) (by omega)
  by_cases hn : ∃ i : Fin n, Close r (a i) z
  · obtain ⟨i,hiz⟩ := hn
    obtain ⟨P,hPsize,hP⟩ := h i
    let U := (z.coord-(a i).coord).support
    have hU (d : F.D) (hd : d ∈ U) : d ∈ F.allowed (a i).comp := by
      by_contra hn
      have ha0 : (a i).coord d = 0 := by
        by_contra ha
        exact hn ((a i).valid d ha)
      have hz0 : z.coord d = 0 := by
        by_contra hb
        exact hn (hiz.1.symm ▸ z.valid d hb)
      exact (Finsupp.mem_support_iff.mp hd) (by rw [Finsupp.sub_apply,ha0,hz0,sub_zero])
    have hUsize : U.card ≤ r := by
      change dist z (a i) ≤ r
      rw [dist_comm]
      exact hiz.2
    obtain ⟨Q,hQext,hQ⟩ := P.extendTo U hU N hG (by omega)
    have hQsize : Q.left.card ≤ B+r := by
      rw [hQ]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hPsize hUsize)
    let w := Q.transportVertex z
    have hz : Q.Matches z w := Q.transportVertex_matches z hiz.1.symm (by rw [hQ]; exact Finset.subset_union_right)
    have hiw : Close r (b i) w := (Q.matches_close Q.matches_self hz r).mp hiz
    have hlocal (j : Fin n) (hj : Close (3*r) (a i) (a j)) :
        Q.Matches (a j) (b j) := P.matches_extend hQext ((hP j).2 hj)
    have hnew (j : Fin n) : Close r (a j) z ↔ Close r (b j) w := by
      constructor
      · intro hj
        have hij := close_mono (close_triangle hiz (close_symm hj)) (by omega : r+r ≤ 3*r)
        exact (Q.matches_close (hlocal j hij) hz r).mp hj
      · intro hj
        have hij := close_mono (close_triangle hiw (close_symm hj)) (by omega : r+r ≤ 3*r)
        exact (Q.matches_close (hlocal j ((hP j).1.mpr hij)) hz r).mpr hj
    refine ⟨w,fun j => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last,Fin.snoc_last]
      refine ⟨Q.recenter hz,hQsize,fun k => ?_⟩
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [Fin.snoc_last]
        exact ⟨Iff.intro (fun _ => close_refl _ _) (fun _ => close_refl _ _),
          fun _ => (Q.recenter hz).matches_self⟩
      · simp only [Fin.snoc_castSucc]
        have he : Close r z (a k) ↔ Close r w (b k) :=
          close_comm_iff.trans ((hnew k).trans close_comm_iff)
        refine ⟨he,fun hk => ?_⟩
        have hik := close_mono (close_triangle hiz hk) (by omega : r+r ≤ 3*r)
        exact Q.matches_recenter hz (hlocal k hik)
    · rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
      by_cases hj : Close r (a j) z
      · have hij := close_mono (close_triangle hiz (close_symm hj)) (by omega : r+r ≤ 3*r)
        have hmatch := hlocal j hij
        refine ⟨Q.recenter hmatch,hQsize,fun k => ?_⟩
        refine Fin.lastCases ?_ (fun k => ?_) k
        · simp only [Fin.snoc_last]
          exact ⟨hnew j,fun _ => Q.matches_recenter hmatch hz⟩
        · simp only [Fin.snoc_castSucc]
          have he := h.close_iff (by omega : r ≤ 3*r) j k
          refine ⟨he,fun hk => ?_⟩
          have hik := close_mono (close_triangle (close_triangle hiz (close_symm hj)) hk)
            (by omega : r+r+r ≤ 3*r)
          exact Q.matches_recenter hmatch (hlocal k hik)
      · obtain ⟨Pj,hPj,hPJ⟩ := hsmall j
        refine ⟨Pj,hPj,fun k => ?_⟩
        refine Fin.lastCases ?_ (fun k => ?_) k
        · simp only [Fin.snoc_last]
          exact ⟨hnew j,fun h => False.elim (hj h)⟩
        · simpa only [Fin.snoc_castSucc] using hPJ k
  · push Not at hn
    obtain ⟨w,hw⟩ := exists_far b r N hG hfar
    refine ⟨w,fun i => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last,Fin.snoc_last]
      let P := Patch.empty z w
      refine ⟨P,by change 0 ≤ B+r; omega,fun j => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last]
        exact ⟨Iff.intro (fun _ => close_refl _ _) (fun _ => close_refl _ _),fun _ => P.matches_self⟩
      · simp only [Fin.snoc_castSucc]
        exact ⟨⟨fun h => False.elim (hn j (close_symm h)),fun h => False.elim (hw j (close_symm h))⟩,
          fun h => False.elim (hn j (close_symm h))⟩
    · rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
      obtain ⟨P,hB,hP⟩ := hsmall i
      refine ⟨P,hB,fun j => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last]
        exact ⟨⟨fun h => False.elim (hn i h),fun h => False.elim (hw i h)⟩,
          fun h => False.elim (hn i h)⟩
      · simpa only [Fin.snoc_castSucc] using hP j

/-- Atomic preservation means equality and the graph relation itself. -/
def AtomicMatch (a : Fin n → Vertex K F) (b : Fin n → Vertex K G) : Prop :=
  (∀ i j, a i = a j ↔ b i = b j) ∧
    (∀ i j, (hammingGraph K F).Adj (a i) (a j) ↔ (hammingGraph K G).Adj (b i) (b j))

/-- Actual finite back-and-forth relation on tuples. -/
def BF : (k : ℕ) → {n : ℕ} → (Fin n → Vertex K F) → (Fin n → Vertex K G) → Prop
  | 0, _, a, b => AtomicMatch a b
  | k+1, _, a, b => AtomicMatch a b ∧
    (∀ x, ∃ y, BF k (Fin.snoc a x) (Fin.snoc b y)) ∧
    (∀ y, ∃ x, BF k (Fin.snoc a x) (Fin.snoc b y))

theorem BF.atomic {k : ℕ} {a : Fin n → Vertex K F} {b : Fin n → Vertex K G}
    (h : BF k a b) : AtomicMatch a b := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

/-- A concrete sufficient dimension bound for the remaining rounds; it
depends only on tuple length, current patch budget and remaining rank. -/
def Needed : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 1
  | n, B, k+1 => max (B+3^k) (max (n*(3^k+1)) (Needed (n+1) (B+3^k) k))

theorem needed_pos (n B k : ℕ) : 0 < Needed n B k := by
  cases k with
  | zero => simp [Needed]
  | succ k =>
    unfold Needed
    exact (by have h := Nat.pow_pos (n:=k) (by decide : 0<3); omega :
      0 < B+3^k).trans_le (le_max_left _ _)

theorem Good.bf [Nontrivial K] [Nonempty F.C] [Nonempty G.C] [Nonempty F.D] [Nonempty G.D]
    {k n B : ℕ} {a : Fin n → Vertex K F} {b : Fin n → Vertex K G}
    (h : Good (3^k) B a b) (hF : Enough F (Needed n B k))
    (hG : Enough G (Needed n B k)) : BF k a b := by
  induction k generalizing n B with
  | zero => exact h.atomic (by simp)
  | succ k ih =>
    have hR : Good (3*(3^k)) B a b := by simpa only [pow_succ,Nat.mul_comm] using h
    have hcap : B+3^k ≤ Needed n B (k+1) := le_max_left _ _
    have hfar : n*(3^k+1) ≤ Needed n B (k+1) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hnext : Needed (n+1) (B+3^k) k ≤ Needed n B (k+1) :=
      (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨h.atomic (Nat.one_le_pow _ _ (by decide)),?_,?_⟩
    · intro x
      obtain ⟨y,hy⟩ := hR.extend hG hcap hfar x
      exact ⟨y,ih hy (hF.mono hnext) (hG.mono hnext)⟩
    · intro y
      obtain ⟨x,hx⟩ := hR.symm.extend hF hcap hfar y
      exact ⟨x,ih hx.symm (hF.mono hnext) (hG.mono hnext)⟩

open FirstOrder.Language

/-- Quantifier rank of actual Mathlib graph formulas with finitely
many bound variables and no additional free variables. -/
def qRank : {n : ℕ} → Language.graph.BoundedFormula Empty n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (qRank φ) (qRank ψ)
  | _, .all φ => qRank φ + 1

/-- In the relational graph language, terms with this variable convention
are exactly the indicated variables. -/
theorem graph_term_variable {n : ℕ} (t : Language.graph.Term (Empty ⊕ Fin n)) :
    ∃ i : Fin n, t = .var (Sum.inr i) := by
  cases t with
  | var a =>
    cases a with
    | inl e => exact Empty.elim e
    | inr i => exact ⟨i,rfl⟩
  | func f ts => exact Empty.elim f

/-- Formula satisfaction in the actual structure attached to the graph. -/
def Realizes (F : Frame.{u,v}) (K : Type w) [AddCommGroup K] {n : ℕ}
    (φ : Language.graph.BoundedFormula Empty n) (a : Fin n → Vertex K F) : Prop :=
  @BoundedFormula.Realize Language.graph _ (hammingGraph K F).structure Empty n φ Empty.elim a

/-- Finite back-and-forth implies agreement of all actual first-order
formulas of the indicated quantifier rank. -/
theorem BF.realize_iff {n k : ℕ} {a : Fin n → Vertex K F} {b : Fin n → Vertex K G}
    (h : BF k a b) (φ : Language.graph.BoundedFormula Empty n) (hr : qRank φ ≤ k) :
    Realizes F K φ a ↔ Realizes G K φ b := by
  induction φ generalizing k with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    obtain ⟨i,rfl⟩ := graph_term_variable t₁
    obtain ⟨j,rfl⟩ := graph_term_variable t₂
    exact h.atomic.1 i j
  | rel R ts =>
    let _ : Language.graph.Structure (Vertex K F) := (hammingGraph K F).structure
    let _ : Language.graph.Structure (Vertex K G) := (hammingGraph K G).structure
    cases R
    obtain ⟨i,hi⟩ := graph_term_variable (ts 0)
    obtain ⟨j,hj⟩ := graph_term_variable (ts 1)
    change (hammingGraph K F).Adj
      ((ts 0).realize (Sum.elim Empty.elim a)) ((ts 1).realize (Sum.elim Empty.elim a)) ↔
      (hammingGraph K G).Adj
      ((ts 0).realize (Sum.elim Empty.elim b)) ((ts 1).realize (Sum.elim Empty.elim b))
    rw [hi,hj]
    exact h.atomic.2 i j
  | imp φ ψ ih₁ ih₂ =>
    have h₁ : qRank φ ≤ k := (le_max_left _ _).trans hr
    have h₂ : qRank ψ ≤ k := (le_max_right _ _).trans hr
    exact (ih₁ h h₁).imp (ih₂ h h₂)
  | all φ ih =>
    have hk : qRank φ+1 ≤ k := hr
    cases k with
    | zero => omega
    | succ k =>
      have hk' : qRank φ ≤ k := by omega
      change (∀ x : Vertex K F, Realizes F K φ (Fin.snoc a x)) ↔
        (∀ y : Vertex K G, Realizes G K φ (Fin.snoc b y))
      constructor
      · intro ha y
        obtain ⟨x,hx⟩ := h.2.2 y
        exact (ih hx hk').mp (ha x)
      · intro hb x
        obtain ⟨y,hy⟩ := h.2.1 x
        exact (ih hy hk').mpr (hb y)

/-- Sentence satisfaction in the Hamming graph frame. -/
def SentenceHolds (F : Frame.{u,v}) (K : Type w) [AddCommGroup K]
    (φ : Language.graph.Sentence) : Prop :=
  @Sentence.Realize Language.graph _ (hammingGraph K F).structure φ

theorem sentence_holds_iff_realizes (φ : Language.graph.Sentence) :
    SentenceHolds F K φ ↔ Realizes F K φ (Fin.elim0 : Fin 0 → Vertex K F) := by
  unfold SentenceHolds Sentence.Realize Formula.Realize Realizes
  rw [show (default : Empty → Vertex K F) = Empty.elim from Subsingleton.elim _ _,
    show (default : Fin 0 → Vertex K F) = Fin.elim0 from Subsingleton.elim _ _]

/-- Explicit quantifier-rank bound on the dimension sufficient to
agree on this sentence, in any two frames over the same alphabet. -/
theorem sentence_equiv_of_enough [Nontrivial K] [Nonempty F.C] [Nonempty G.C]
    [Nonempty F.D] [Nonempty G.D]
    (φ : Language.graph.Sentence)
    (hF : Enough F (Needed 0 0 (qRank φ))) (hG : Enough G (Needed 0 0 (qRank φ))) :
    SentenceHolds F K φ ↔ SentenceHolds G K φ := by
  have h : Good (3^(qRank φ)) 0 (Fin.elim0 : Fin 0 → Vertex K F)
      (Fin.elim0 : Fin 0 → Vertex K G) := fun i => Fin.elim0 i
  rw [sentence_holds_iff_realizes,sentence_holds_iff_realizes]
  exact (h.bf hF hG).realize_iff φ le_rfl

/-- Finite Hamming graph with d directions. -/
abbrev finiteFrame (d : ℕ) : Frame.{0,0} := ⟨Unit,Fin d,fun _ => Set.univ⟩

/-- Infinite countable-direction Hamming product, a canonical limit
model. -/
abbrev standardInfiniteFrame : Frame.{0,0} := ⟨Unit,ℕ,fun _ => Set.univ⟩

theorem finiteFrame_enough {N d : ℕ} (h : N ≤ d) : Enough (finiteFrame d) N := by
  intro c S hs
  change ∃ i : Fin d, i ∈ (Set.univ : Set (Fin d)) ∧ i ∉ S
  by_contra! hn
  have he : S = Finset.univ := Finset.eq_univ_of_forall (fun i => hn i (by simp))
  have hsize : S.card = d := by rw [he,Finset.card_univ,Fintype.card_fin]
  omega

theorem infiniteFrame_enough (N : ℕ) : Enough standardInfiniteFrame N :=
  enough_of_infinite _ (fun _ => Set.infinite_univ) N

instance (d : ℕ) : Nonempty (finiteFrame d).C := ⟨()⟩
instance (d : ℕ) [NeZero d] : Nonempty (finiteFrame d).D :=
  inferInstanceAs (Nonempty (Fin d))
instance : Nonempty standardInfiniteFrame.C := ⟨()⟩
instance : Nonempty standardInfiniteFrame.D := ⟨0⟩

/-- The finite direct-sum presentation really is the full Cartesian
power of the alphabet. -/
def finiteVertexEquiv (K : Type w) [AddCommGroup K] (d : ℕ) :
    Vertex K (finiteFrame d) ≃ (Fin d → K) where
  toFun x := x.coord
  invFun f := ⟨(),Finsupp.equivFunOnFinite.symm f,by simp [finiteFrame]⟩
  left_inv x := Vertex.ext' (Subsingleton.elim _ _) (Finsupp.equivFunOnFinite.left_inv x.coord)
  right_inv f := Finsupp.equivFunOnFinite.right_inv f

/-- The ordinary finite Hamming graph, with graph edges defined directly
by the number of unequal coordinates. -/
def finiteHamming (K : Type w) [AddCommGroup K] (d : ℕ) : SimpleGraph (Fin d → K) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun _ _ h => (hammingDist_comm _ _).trans h⟩
  loopless := ⟨fun _ h => by rw [hammingDist_self] at h; contradiction⟩

theorem finite_hamming_distance (d : ℕ) (x y : Vertex K (finiteFrame d)) :
    dist x y = hammingDist (finiteVertexEquiv K d x) (finiteVertexEquiv K d y) := by
  rw [dist,← Finsupp.neLocus_eq_support_sub,hammingDist]
  congr 1
  ext i
  change i ∈ x.coord.neLocus y.coord ↔
    i ∈ Finset.univ.filter (fun i => x.coord i ≠ y.coord i)
  simp

/-- A genuine first-order graph isomorphism with the ordinary H(d,q)
presentation, not just an equality of the number of vertices. -/
def finiteHammingFOEquiv (K : Type w) [AddCommGroup K] (d : ℕ) :
    @Language.Equiv Language.graph (Vertex K (finiteFrame d)) (Fin d → K)
      (hammingGraph K (finiteFrame d)).structure (finiteHamming K d).structure := by
  let _ : Language.graph.Structure (Vertex K (finiteFrame d)) := (hammingGraph K (finiteFrame d)).structure
  let _ : Language.graph.Structure (Fin d → K) := (finiteHamming K d).structure
  refine {toEquiv := finiteVertexEquiv K d, map_fun' := fun f => Empty.elim f, map_rel' := ?_}
  intro n R a
  cases R
  change hammingDist (finiteVertexEquiv K d (a 0)) (finiteVertexEquiv K d (a 1)) = 1 ↔
    (a 0).comp = (a 1).comp ∧ dist (a 0) (a 1) = 1
  rw [← finite_hamming_distance d]
  exact ⟨fun h => ⟨Subsingleton.elim _ _,h⟩,fun h => h.2⟩

/-- Each sentence has an eventual constant truth value along the finite
Hamming graphs with a fixed alphabet and d → ∞, and the actual
canonical infinite Hamming graph is its limit. -/
theorem fixed_alphabet_sentence_convergence [Nontrivial K] (φ : Language.graph.Sentence) :
    ∃ N : ℕ, ∀ d ≥ N,
      @Sentence.Realize Language.graph _ (finiteHamming K d).structure φ ↔
        SentenceHolds standardInfiniteFrame K φ := by
  let N := Needed 0 0 (qRank φ)
  refine ⟨N,fun d hd => ?_⟩
  have hN : 0 < N := needed_pos _ _ _
  have : NeZero d := ⟨by omega⟩
  have he := sentence_equiv_of_enough (F:=finiteFrame d) (G:=standardInfiniteFrame) (K:=K)
    φ (finiteFrame_enough hd) (infiniteFrame_enough N)
  have hfinite : SentenceHolds (finiteFrame d) K φ ↔
      @Sentence.Realize Language.graph _ (finiteHamming K d).structure φ :=
    @StrongHomClass.realize_sentence Language.graph _ _ (hammingGraph K (finiteFrame d)).structure
      (finiteHamming K d).structure _ _ _ (finiteHammingFOEquiv K d) φ
  exact hfinite.symm.trans he

/-- Every nonempty disjoint union of infinite-direction finitary Hamming
products has the same complete first-order theory. The directions are
allowed to have arbitrary infinite cardinalities in different components. -/
theorem all_infinite_frames_sentence_equiv [Nontrivial K] [Nonempty F.C]
    (hF : ∀ c, (F.allowed c).Infinite) (φ : Language.graph.Sentence) :
    SentenceHolds F K φ ↔ SentenceHolds standardInfiniteFrame K φ := by
  obtain ⟨c⟩ := ‹Nonempty F.C›
  have : Nonempty F.D := Nonempty.map Subtype.val (hF c).nonempty.to_subtype
  exact sentence_equiv_of_enough φ (enough_of_infinite F hF _) (infiniteFrame_enough _)

def limitTheory (K : Type w) [AddCommGroup K] : Language.graph.Theory :=
  @completeTheory Language.graph _ (hammingGraph K standardInfiniteFrame).structure

theorem limitTheory_complete (K : Type w) [AddCommGroup K] :
    (limitTheory K).IsComplete := by
  have : Nonempty (Vertex K standardInfiniteFrame) := ⟨⟨(),0,by simp⟩⟩
  exact @completeTheory.isComplete Language.graph _ (hammingGraph K standardInfiniteFrame).structure _

theorem all_infinite_frames_complete_theory [Nontrivial K] [Nonempty F.C]
    (hF : ∀ c, (F.allowed c).Infinite) :
    @completeTheory Language.graph _ (hammingGraph K F).structure = limitTheory K := by
  ext φ
  exact all_infinite_frames_sentence_equiv hF φ

/-- Specialization to precisely q alphabet symbols. ZMod q is merely a
convenient labelling of the q symbols by a finite additive group. -/
theorem fixed_q_limit (q : ℕ) [Fact (1 < q)] (φ : Language.graph.Sentence) :
    ∃ N : ℕ, ∀ d ≥ N,
      @Sentence.Realize Language.graph _ (finiteHamming (ZMod q) d).structure φ ↔
        SentenceHolds standardInfiniteFrame (ZMod q) φ :=
  fixed_alphabet_sentence_convergence φ

/-! ## First-order component reconstruction: basic path formulas -/

section GraphFormula
variable {V : Type*} (H : SimpleGraph V)

/-- Graph-theoretic bounded reachability, expressed recursively so that
its first-order definability is transparent. -/
def graphClose : ℕ → V → V → Prop
  | 0, x, y => x = y
  | r+1, x, y => graphClose r x y ∨ ∃ z : V, H.Adj x z ∧ graphClose r z y

def graphDistEq (r : ℕ) (x y : V) : Prop :=
    graphClose H r x y ∧ ∀ s < r, ¬ graphClose H s x y

theorem graphClose_mono {r s : ℕ} {x y : V} (hrs : r ≤ s)
    (h : graphClose H r x y) : graphClose H s x y := by
  induction s with
  | zero => cases Nat.eq_zero_of_le_zero hrs; exact h
  | succ s ih =>
    by_cases he : r = s+1
    · exact he ▸ h
    · exact Or.inl (ih (by omega))

theorem graphDistEq_zero (x y : V) : graphDistEq H 0 x y ↔ x = y := by
  simp [graphDistEq,graphClose]

theorem graphDistEq_succ (r : ℕ) (x y : V) :
    graphDistEq H (r+1) x y ↔ graphClose H (r+1) x y ∧ ¬ graphClose H r x y := by
  constructor
  · exact fun h => ⟨h.1,h.2 r (Nat.lt_succ_self _)⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,fun s hs h => h₂ (graphClose_mono H (by omega) h)⟩

/-- Every bounded path of length r or shorter in the Hamming graph
is exactly a pair of vertices at Hamming distance at most r. -/
theorem graphClose_hamming_iff (r : ℕ) (x y : Vertex K F) :
    graphClose (hammingGraph K F) r x y ↔ Close r x y := by
  induction r generalizing x y with
  | zero => exact (close_zero_iff _ _).symm
  | succ r ih =>
    constructor
    · rintro (h|⟨z,hxz,hzy⟩)
      · exact close_mono ((ih x y).mp h) (Nat.le_succ _)
      · have h₁ : Close 1 x z := ((adj_iff_close _ _).mp hxz).1
        exact close_mono (close_triangle h₁ ((ih z y).mp hzy)) (by omega)
    · intro h
      by_cases hr : dist x y ≤ r
      · exact Or.inl ((ih x y).mpr ⟨h.1,hr⟩)
      · have hpos : dist x y ≠ 0 := by have hh := h.2; omega
        have hnon : (x.coord-y.coord).support.Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
        obtain ⟨d,hd⟩ := hnon
        let v := x.coord.update d (y.coord d)
        have hv (e : F.D) (he : v e ≠ 0) : e ∈ F.allowed x.comp := by
          rw [Finsupp.update_apply] at he
          by_cases heq : e=d
          · exact h.1.symm ▸ y.valid e (by simpa only [heq,ite_true] using he)
          · exact x.valid e (by simpa only [heq,ite_false] using he)
        let z : Vertex K F := ⟨x.comp,v,hv⟩
        have hdiff : (z.coord-y.coord).support = (x.coord-y.coord).support.erase d := by
          ext e
          change e ∈ (v-y.coord).support ↔ e ∈ (x.coord-y.coord).support.erase d
          rw [Finsupp.mem_support_iff,Finsupp.sub_apply,Finsupp.update_apply,
            Finset.mem_erase,Finsupp.mem_support_iff,Finsupp.sub_apply]
          by_cases he : e=d <;> simp [he]
        have hxz : (x.coord-z.coord).support = {d} := by
          ext e
          change e ∈ (x.coord-v).support ↔ e ∈ ({d}:Finset F.D)
          rw [Finsupp.mem_support_iff,Finsupp.sub_apply,Finsupp.update_apply,Finset.mem_singleton]
          by_cases he : e=d
          · subst e
            simp only [ite_true]
            exact ⟨fun _ => trivial,fun _ => Finsupp.mem_support_iff.mp hd⟩
          · simp [he]
        have hadj : (hammingGraph K F).Adj x z := ⟨rfl,by simp [dist,hxz]⟩
        have hzy : Close r z y := by
          refine ⟨h.1,?_⟩
          change (z.coord-y.coord).support.card ≤ r
          rw [hdiff,Finset.card_erase_of_mem hd]
          have hsize := h.2
          change (x.coord-y.coord).support.card ≤ r+1 at hsize
          omega
        exact Or.inr ⟨z,hadj,(ih z y).mpr hzy⟩

theorem graphDistEq_hamming_iff (r : ℕ) (x y : Vertex K F) :
    graphDistEq (hammingGraph K F) r x y ↔ x.comp=y.comp ∧ dist x y=r := by
  cases r with
  | zero =>
    rw [graphDistEq_zero,← close_zero_iff]
    simp [Close]
  | succ r =>
    rw [graphDistEq_succ,graphClose_hamming_iff,graphClose_hamming_iff]
    simp only [Close]
    constructor
    · rintro ⟨⟨hc,hl⟩,hn⟩
      exact ⟨hc,by have hd : ¬dist x y ≤ r := fun h => hn ⟨hc,h⟩; omega⟩
    · rintro ⟨hc,he⟩
      exact ⟨⟨hc,he.le⟩,fun h => by have := h.2; omega⟩

abbrev GFormula (n : ℕ) := Language.graph.BoundedFormula Empty n

def sat (H : SimpleGraph V) {n : ℕ} (φ : GFormula n) (a : Fin n → V) : Prop :=
  @BoundedFormula.Realize Language.graph _ H.structure Empty n φ Empty.elim a

def eqForm {n : ℕ} (i j : Fin n) : GFormula n :=
  .equal (.var (.inr i)) (.var (.inr j))

def adjForm {n : ℕ} (i j : Fin n) : GFormula n :=
  .rel Language.adj ![.var (.inr i),.var (.inr j)]

@[simp] theorem sat_eqForm {n : ℕ} (a : Fin n → V) (i j) :
    sat H (eqForm i j) a ↔ a i = a j := Iff.rfl

@[simp] theorem sat_adjForm {n : ℕ} (a : Fin n → V) (i j) :
    sat H (adjForm i j) a ↔ H.Adj (a i) (a j) := Iff.rfl

@[simp] theorem sat_not {n : ℕ} (φ : GFormula n) (a : Fin n → V) :
    sat H φ.not a ↔ ¬ sat H φ a := Iff.rfl

@[simp] theorem sat_and {n : ℕ} (φ ψ : GFormula n) (a : Fin n → V) :
    sat H (φ ⊓ ψ) a ↔ sat H φ a ∧ sat H ψ a := by
  exact @BoundedFormula.realize_inf Language.graph V H.structure Empty n φ ψ Empty.elim a

@[simp] theorem sat_or {n : ℕ} (φ ψ : GFormula n) (a : Fin n → V) :
    sat H (φ ⊔ ψ) a ↔ sat H φ a ∨ sat H ψ a := by
  exact @BoundedFormula.realize_sup Language.graph V H.structure Empty n φ ψ Empty.elim a

@[simp] theorem sat_imp {n : ℕ} (φ ψ : GFormula n) (a : Fin n → V) :
    sat H (φ.imp ψ) a ↔ (sat H φ a → sat H ψ a) := Iff.rfl

@[simp] theorem sat_all {n : ℕ} (φ : GFormula (n+1)) (a : Fin n → V) :
    sat H φ.all a ↔ ∀ x : V, sat H φ (Fin.snoc a x) := Iff.rfl

@[simp] theorem sat_ex {n : ℕ} (φ : GFormula (n+1)) (a : Fin n → V) :
    sat H φ.ex a ↔ ∃ x : V, sat H φ (Fin.snoc a x) := by
  exact @BoundedFormula.realize_ex Language.graph V H.structure Empty n φ Empty.elim a

def iffForm {n : ℕ} (φ ψ : GFormula n) : GFormula n :=
    φ.imp ψ ⊓ ψ.imp φ

@[simp] theorem sat_iff {n : ℕ} (φ ψ : GFormula n) (a : Fin n → V) :
    sat H (iffForm φ ψ) a ↔ (sat H φ a ↔ sat H ψ a) := by
  simp [iffForm,iff_def]

/-- Finite quantification over a fixed syntactic finite index. -/
def allFin {n m : ℕ} (f : Fin m → GFormula n) : GFormula n :=
  (List.ofFn f).foldr (· ⊓ ·) ⊤

def exFin {n m : ℕ} (f : Fin m → GFormula n) : GFormula n :=
  (allFin fun i => (f i).not).not

@[simp] theorem sat_allFin {n m : ℕ} (f : Fin m → GFormula n) (a : Fin n → V) :
    sat H (allFin f) a ↔ ∀ i, sat H (f i) a := by
  let _ : Language.graph.Structure V := H.structure
  unfold allFin sat
  rw [BoundedFormula.realize_foldr_inf]
  simp only [List.mem_ofFn]
  exact ⟨fun h i => h _ ⟨i,rfl⟩,fun h φ ⟨i,he⟩ => he ▸ h i⟩

@[simp] theorem sat_exFin {n m : ℕ} (f : Fin m → GFormula n) (a : Fin n → V) :
    sat H (exFin f) a ↔ ∃ i, sat H (f i) a := by
  simp [exFin]

/-- Existentially quantify the last m variables of an (n+m)-formula. -/
def exLast (n : ℕ) : (m : ℕ) → GFormula (n+m) → GFormula n
  | 0, φ => φ
  | m+1, φ => exLast n m φ.ex

theorem sat_exLast {n m : ℕ} (φ : GFormula (n+m)) (a : Fin n → V) :
    sat H (exLast n m φ) a ↔ ∃ b : Fin m → V, sat H φ (Fin.append a b) := by
  induction m with
  | zero =>
    change sat H φ a ↔ _
    constructor
    · intro h
      exact ⟨Fin.elim0,by simpa using h⟩
    · rintro ⟨b,h⟩
      rw [Fin.append_right_nil _ _ rfl] at h
      simpa using h
  | succ m ih =>
    rw [exLast,ih]
    constructor
    · rintro ⟨b,h⟩
      obtain ⟨x,hx⟩ := (sat_ex H φ _).mp h
      exact ⟨Fin.snoc b x,by simpa only [Fin.append_snoc] using hx⟩
    · rintro ⟨b,hb⟩
      refine ⟨fun i => b i.castSucc, (sat_ex H φ _).mpr ⟨b (Fin.last m),?_⟩⟩
      rw [← Fin.append_snoc]
      have he : Fin.snoc (fun i => b i.castSucc) (b (Fin.last m)) = b := by ext i; cases i using Fin.lastCases <;> simp
      rwa [he]

/-- Formula for bounded graph distance using genuine quantification over
an intermediate vertex. -/
def closeForm : (r : ℕ) → {n : ℕ} → Fin n → Fin n → GFormula n
  | 0, _, i, j => eqForm i j
  | r+1, n, i, j => (closeForm r i j) ⊔
      (adjForm i.castSucc (Fin.last n) ⊓ closeForm r (Fin.last n) j.castSucc).ex

def distanceForm (r : ℕ) {n : ℕ} (i j : Fin n) : GFormula n :=
  match r with
  | 0 => eqForm i j
  | r+1 => closeForm (r+1) i j ⊓ (closeForm r i j).not

@[simp] theorem sat_closeForm (r : ℕ) {n : ℕ} (i j : Fin n) (a : Fin n → V) :
    sat H (closeForm r i j) a ↔ graphClose H r (a i) (a j) := by
  induction r generalizing n with
  | zero => exact Iff.rfl
  | succ r ih => simp [closeForm,graphClose,ih]

@[simp] theorem sat_distanceForm (r : ℕ) {n : ℕ} (i j : Fin n) (a : Fin n → V) :
    sat H (distanceForm r i j) a ↔ graphDistEq H r (a i) (a j) := by
  cases r with
  | zero => simp [distanceForm,graphDistEq_zero]
  | succ r => simp [distanceForm,graphDistEq_succ]

/-- Elementary agreement, in the actual FO graph language. -/
def SameTheory {W : Type*} (J : SimpleGraph W) : Prop :=
    ∀ φ : Language.graph.Sentence,
      @Sentence.Realize Language.graph V H.structure φ ↔
      @Sentence.Realize Language.graph W J.structure φ

theorem sameTheory_transfer_forall {W : Type*} {J : SimpleGraph W}
    (h : SameTheory H J) {n : ℕ} (φ : GFormula n) :
    (∀ a : Fin n → V, sat H φ a) ↔ ∀ b : Fin n → W, sat J φ b := by
  have h₁ := h φ.alls
  let _ : Language.graph.Structure V := H.structure
  let _ : Language.graph.Structure W := J.structure
  change φ.alls.Realize (default : Empty → V) ↔ φ.alls.Realize (default : Empty → W) at h₁
  rw [BoundedFormula.realize_alls,BoundedFormula.realize_alls] at h₁
  have hv : (default : Empty → V) = Empty.elim := Subsingleton.elim _ _
  have hw : (default : Empty → W) = Empty.elim := Subsingleton.elim _ _
  rw [hv,hw] at h₁
  exact h₁

end GraphFormula

#print axioms graphClose_hamming_iff
#print axioms sameTheory_transfer_forall

section Profiles
variable {V : Type*} (H : SimpleGraph V)

/-- The root's neighbour equivalence, on pairs of root neighbours. -/
def DirEq (a b : V) : Prop := a = b ∨ H.Adj a b

/-- The nearest root-neighbour profile of a vertex at radius r.
For radius zero the profile is empty. -/
def Profile (r : ℕ) (o x a : V) : Prop :=
  match r with
  | 0 => False
  | r+1 => H.Adj o a ∧ graphDistEq H r a x

def Transversal {r : ℕ} (o : V) (p : Fin r → V) : Prop :=
  (∀ i, H.Adj o (p i)) ∧ ∀ i j, i ≠ j → ¬ DirEq H (p i) (p j)

def EnumProfile {r : ℕ} (o x : V) (p : Fin r → V) : Prop :=
  ∀ a : V, Profile H r o x a ↔ ∃ i, p i = a

/-- Every component's adjacency is recovered from its profiles by
changing exactly one direction. -/
def ProfileAdj (r s : ℕ) (o x y : V) : Prop :=
  ∃ d : V, H.Adj o d ∧
    (∀ a, H.Adj o a → ¬ DirEq H a d → (Profile H r o x a ↔ Profile H s o y a)) ∧
    ∃ a, H.Adj o a ∧ DirEq H a d ∧ ¬ (Profile H r o x a ↔ Profile H s o y a)

end Profiles

/-- A neighbour of o in direction d, with nonzero normalized value k. -/
def neighborAt (o : Vertex K F) (d : F.D) (k : K) (hd : d ∈ F.allowed o.comp) :
    Vertex K F where
  comp := o.comp
  coord := o.coord + Finsupp.single d k
  valid := by
    intro e he
    by_cases heq : e=d
    · exact heq.symm ▸ hd
    · rw [Finsupp.add_apply,Finsupp.single_eq_of_ne heq,add_zero] at he
      exact o.valid e he

theorem neighborAt_diff (o : Vertex K F) (d : F.D) (k : K) (hd) :
    (neighborAt o d k hd).coord-o.coord = Finsupp.single d k := by
  change o.coord + Finsupp.single d k - o.coord = _
  abel

theorem neighborAt_adj (o : Vertex K F) (d : F.D) (k : K) (hd) (hk : k ≠ 0) :
    (hammingGraph K F).Adj o (neighborAt o d k hd) := by
  refine ⟨rfl,?_⟩
  rw [dist_comm,dist,neighborAt_diff,Finsupp.support_single _ hk]
  simp

/-- Every actual neighbour has a unique direction and nonzero
normalized coordinate value. -/
theorem adj_neighbor_rep {o a : Vertex K F} (ha : (hammingGraph K F).Adj o a) :
    ∃ (d : F.D) (k : K) (hd : d ∈ F.allowed o.comp), k ≠ 0 ∧ a = neighborAt o d k hd := by
  have hc : a.comp = o.comp := ha.1.symm
  have hs : (a.coord-o.coord).support.card = 1 := by
    rw [← dist,dist_comm]
    exact ha.2
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hs
  have hmem : d ∈ (a.coord-o.coord).support := by rw [hd]; simp
  let k := (a.coord-o.coord) d
  have hk : k ≠ 0 := Finsupp.mem_support_iff.mp hmem
  have hda : d ∈ F.allowed o.comp := by
    by_contra hn
    have h₁ : a.coord d = 0 := by
      by_contra h
      exact hn (hc ▸ a.valid d h)
    have h₂ : o.coord d = 0 := by
      by_contra h
      exact hn (o.valid d h)
    exact hk (by simp [k,h₁,h₂])
  refine ⟨d,k,hda,hk,Vertex.ext' hc ?_⟩
  have hdiff : a.coord-o.coord = Finsupp.single d k := by
    apply Finsupp.ext
    intro e
    by_cases he : e=d
    · subst e
      simp [k]
    · have hm : e ∉ (a.coord-o.coord).support := by rw [hd]; simpa using he
      rw [Finsupp.notMem_support_iff.mp hm,Finsupp.single_eq_of_ne he]
  change a.coord = o.coord + Finsupp.single d k
  rw [← hdiff]
  abel

/-- Two neighbours have the same direction exactly when they are equal
or adjacent. -/
theorem neighbor_direction_iff (o : Vertex K F) (d e : F.D) (k l : K)
    (hd) (he) (hk : k ≠ 0) (hl : l ≠ 0) :
    DirEq (hammingGraph K F) (neighborAt o d k hd) (neighborAt o e l he) ↔ d = e := by
  let a := neighborAt o d k hd
  let b := neighborAt o e l he
  have heq : a.coord-b.coord = Finsupp.single d k-Finsupp.single e l := by
    change o.coord+Finsupp.single d k - (o.coord+Finsupp.single e l) = _
    abel
  by_cases hde : d=e
  · subst e
    refine ⟨fun _ => rfl,fun _ => ?_⟩
    by_cases hkl : k=l
    · exact Or.inl (by subst l; rfl)
    · right
      refine ⟨rfl,?_⟩
      change (a.coord-b.coord).support.card=1
      rw [heq,← Finsupp.single_sub,Finsupp.support_single _ (sub_ne_zero.mpr hkl)]
      simp
  · have hs : (a.coord-b.coord).support = {d,e} := by
      rw [heq]
      ext i
      rw [Finsupp.mem_support_iff,Finsupp.sub_apply,Finset.mem_insert,Finset.mem_singleton]
      by_cases hi : i=d
      · subst i
        rw [Finsupp.single_eq_same,Finsupp.single_eq_of_ne hde,sub_zero]
        exact ⟨fun _ => Or.inl rfl,fun _ => hk⟩
      · by_cases hj : i=e
        · subst i
          rw [Finsupp.single_eq_same,Finsupp.single_eq_of_ne hi,zero_sub]
          exact ⟨fun _ => Or.inr rfl,fun _ => neg_ne_zero.mpr hl⟩
        · simp [Finsupp.single_eq_of_ne hi,Finsupp.single_eq_of_ne hj,hi,hj]
    have hdist : dist a b=2 := by rw [dist,hs,Finset.card_insert_of_notMem (by simpa using hde)]; simp
    refine ⟨fun h => ?_,fun h => False.elim (hde h)⟩
    rcases h with h|h
    · change a = b at h
      have hh : dist a b=0 := by rw [h,dist_self]
      omega
    · have hh : dist a b=1 := h.2
      omega

/-- Exact profile characterisation in terms of the actual normalized
support. This is the key structural identity used in model reconstruction. -/
theorem neighbor_profile_iff (o x : Vertex K F) (r : ℕ) (hx : graphDistEq (hammingGraph K F) r o x)
    (d : F.D) (k : K) (hd) (hk : k ≠ 0) :
    Profile (hammingGraph K F) r o x (neighborAt o d k hd) ↔
      d ∈ (x.coord-o.coord).support ∧ k = (x.coord-o.coord) d := by
  have hdist := (graphDistEq_hamming_iff r o x).mp hx
  let D := x.coord-o.coord
  let a := neighborAt o d k hd
  have hDcard : D.support.card = r := by
    change dist x o = r
    rw [dist_comm]
    exact hdist.2
  have hae : a.coord-x.coord = Finsupp.single d k-D := by
    change o.coord + Finsupp.single d k - x.coord = Finsupp.single d k - (x.coord-o.coord)
    abel
  cases r with
  | zero =>
    have hs : D.support = ∅ := Finset.card_eq_zero.mp hDcard
    change False ↔ d ∈ D.support ∧ k = D d
    rw [hs]
    simp
  | succ r =>
    change ((hammingGraph K F).Adj o a ∧ graphDistEq (hammingGraph K F) r a x) ↔ _
    rw [graphDistEq_hamming_iff]
    have haa := neighborAt_adj o d k hd hk
    have hcomp : a.comp = x.comp := hdist.1
    have hnot := Finsupp.notMem_support_iff (f:=D) (a:=d)
    have hds : dist a x = (Finsupp.single d k-D).support.card := by rw [dist,hae]
    by_cases he : k = D d
    · have hm : d ∈ D.support := Finsupp.mem_support_iff.mpr (he ▸ hk)
      have hs : (Finsupp.single d k-D).support = D.support.erase d := by
        ext i
        rw [Finset.mem_erase,Finsupp.mem_support_iff,Finsupp.mem_support_iff,Finsupp.sub_apply]
        by_cases hi : i=d
        · subst i
          simp [he]
        · simp [Finsupp.single_eq_of_ne hi,hi]
      have hh : dist a x=r := by rw [hds,hs,Finset.card_erase_of_mem hm,hDcard]; omega
      exact ⟨fun _ => ⟨hm,he⟩,fun _ => ⟨haa,hcomp,hh⟩⟩
    · have hs : D.support ⊆ (Finsupp.single d k-D).support := by
        intro i hi
        rw [Finsupp.mem_support_iff,Finsupp.sub_apply]
        by_cases hi' : i=d
        · subst i
          rwa [Finsupp.single_eq_same,sub_ne_zero]
        · simpa [Finsupp.single_eq_of_ne hi'] using Finsupp.mem_support_iff.mp hi
      have hle : D.support.card ≤ dist a x := hds.symm ▸ Finset.card_le_card hs
      exact ⟨fun h => by have hh := h.2.2; omega,fun h => False.elim (he h.2)⟩

theorem Profile.adj {V : Type*} {H : SimpleGraph V} {r : ℕ} {o x a : V}
    (h : Profile H r o x a) : H.Adj o a := by
  cases r with
  | zero => exact False.elim h
  | succ r => exact h.1

theorem diff_allowed {o x : Vertex K F} (hc : x.comp = o.comp)
    (d : F.D) (hd : d ∈ (x.coord-o.coord).support) : d ∈ F.allowed o.comp := by
  by_contra hn
  have h₁ : x.coord d = 0 := by
    by_contra hx
    exact hn (hc ▸ x.valid d hx)
  have h₂ : o.coord d = 0 := by
    by_contra ho
    exact hn (o.valid d ho)
  exact (Finsupp.mem_support_iff.mp hd) (by rw [Finsupp.sub_apply,h₁,h₂,sub_zero])

/-- Every actual Hamming vertex at radius r has an exactly r-element
profile, with distinct directions. -/
theorem canonical_profile_enum (o x : Vertex K F) (r : ℕ)
    (hx : graphDistEq (hammingGraph K F) r o x) :
    ∃ p : Fin r → Vertex K F, Transversal (hammingGraph K F) o p ∧
      EnumProfile (hammingGraph K F) o x p := by
  have ⟨hc,hr⟩ := (graphDistEq_hamming_iff r o x).mp hx
  let D := x.coord-o.coord
  have hD : D.support.card=r := by change dist x o=r; rwa [dist_comm]
  let e : Fin r ≃ (↑D.support : Type v) := Fintype.equivOfCardEq (by simp [hD])
  let p (i : Fin r) := neighborAt o (e i).1 (D (e i).1) (diff_allowed hc.symm _ (e i).2)
  have hp (i : Fin r) : Profile (hammingGraph K F) r o x (p i) :=
    (neighbor_profile_iff o x r hx _ _ _ (Finsupp.mem_support_iff.mp (e i).2)).mpr ⟨(e i).2,rfl⟩
  refine ⟨p,⟨fun i => (hp i).adj,?_⟩,?_⟩
  · intro i j hij hdir
    exact hij (e.injective (Subtype.ext ((neighbor_direction_iff o _ _ _ _ _ _
      (Finsupp.mem_support_iff.mp (e i).2) (Finsupp.mem_support_iff.mp (e j).2)).mp hdir)))
  · intro a
    constructor
    · intro ha
      obtain ⟨d,k,hd,hk,rfl⟩ := adj_neighbor_rep ha.adj
      obtain ⟨hm,heq⟩ := (neighbor_profile_iff o x r hx d k hd hk).mp ha
      obtain ⟨i,hi⟩ := e.surjective ⟨d,hm⟩
      refine ⟨i,?_⟩
      have hi' : (e i).1=d := congrArg Subtype.val hi
      refine Vertex.ext' (by rfl) ?_
      change o.coord + Finsupp.single (e i).1 (D (e i).1) = o.coord + Finsupp.single d k
      rw [hi',heq]
    · rintro ⟨i,rfl⟩
      exact hp i

/-- Profiles distinguish vertices (at the same exact radius). -/
theorem canonical_profile_identifies (o x y : Vertex K F) (r : ℕ)
    (hx : graphDistEq (hammingGraph K F) r o x) (hy : graphDistEq (hammingGraph K F) r o y)
    (h : ∀ a, Profile (hammingGraph K F) r o x a ↔ Profile (hammingGraph K F) r o y a) :
    x = y := by
  have hcx := (graphDistEq_hamming_iff r o x).mp hx
  have hcy := (graphDistEq_hamming_iff r o y).mp hy
  let D := x.coord-o.coord
  let E := y.coord-o.coord
  have he : D=E := by
    apply Finsupp.ext
    intro d
    by_cases hd : d ∈ D.support
    · have ha := (neighbor_profile_iff o x r hx d (D d) (diff_allowed hcx.1.symm d hd)
        (Finsupp.mem_support_iff.mp hd)).mpr ⟨hd,rfl⟩
      exact ((neighbor_profile_iff o y r hy d (D d) _ (Finsupp.mem_support_iff.mp hd)).mp (h _ |>.mp ha)).2
    · by_cases he : d ∈ E.support
      · have ha := (neighbor_profile_iff o y r hy d (E d) (diff_allowed hcy.1.symm d he)
          (Finsupp.mem_support_iff.mp he)).mpr ⟨he,rfl⟩
        exact False.elim (hd ((neighbor_profile_iff o x r hx d (E d) _ (Finsupp.mem_support_iff.mp he)).mp
          (h _ |>.mpr ha)).1)
      · rw [Finsupp.notMem_support_iff.mp hd,Finsupp.notMem_support_iff.mp he]
  refine Vertex.ext' (hcx.1.symm.trans hcy.1) ?_
  change x.coord-o.coord = y.coord-o.coord at he
  have he' := congrArg (fun t : F.D →₀ K => t + o.coord) he
  simpa using he' 

/-- Every finite transversal occurs as the profile of a vertex at the
prescribed radius. This supplies the converse of the profile coding
without using any model-theoretic saturation assumption. -/
theorem canonical_transversal_realized (o : Vertex K F) {r : ℕ} (p : Fin r → Vertex K F)
    (h : Transversal (hammingGraph K F) o p) :
    ∃ x : Vertex K F, graphDistEq (hammingGraph K F) r o x ∧ EnumProfile (hammingGraph K F) o x p := by
  have hrep (i : Fin r) := adj_neighbor_rep (h.1 i)
  choose d k hd hk hp using hrep
  have hinj : Function.Injective d := by
    intro i j he
    by_contra hn
    apply h.2 i j hn
    rw [hp i,hp j]
    exact (neighbor_direction_iff o _ _ _ _ _ _ (hk i) (hk j)).mpr he
  let U : Finset F.D := Finset.univ.image d
  let D : F.D →₀ K := ∑ i : Fin r, Finsupp.single (d i) (k i)
  have hval (i : Fin r) : D (d i) = k i := by
    change (∑ j : Fin r, Finsupp.single (d j) (k j)) (d i) = k i
    rw [Finset.sum_apply',Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact Finsupp.single_eq_of_ne (fun he => hji (hinj he.symm))
    · simp
  have hzero (e : F.D) (he : e ∉ U) : D e = 0 := by
    change (∑ j : Fin r, Finsupp.single (d j) (k j)) e = 0
    rw [Finset.sum_apply']
    apply Finset.sum_eq_zero
    intro j _
    exact Finsupp.single_eq_of_ne (fun heq => he (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,heq.symm⟩))
  have hD : D.support = U := by
    ext e
    constructor
    · intro he
      by_contra hn
      exact (Finsupp.mem_support_iff.mp he) (hzero e hn)
    · intro he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact Finsupp.mem_support_iff.mpr (by rw [hval]; exact hk i)
  have hDcard : D.support.card=r := by
    rw [hD,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  let x : Vertex K F := ⟨o.comp,o.coord+D,by
    intro e he
    have hd' : e ∈ o.coord.support ∪ D.support := Finsupp.support_add (Finsupp.mem_support_iff.mpr he)
    rcases Finset.mem_union.mp hd' with hh|hh
    · exact o.valid e (Finsupp.mem_support_iff.mp hh)
    · rw [hD] at hh
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
      exact hd i⟩
  have heq : x.coord-o.coord=D := by change o.coord+D-o.coord=D; abel
  have hx : graphDistEq (hammingGraph K F) r o x := (graphDistEq_hamming_iff r o x).mpr
    ⟨rfl,by rw [dist_comm,dist,heq,hDcard]⟩
  refine ⟨x,hx,fun a => ?_⟩
  constructor
  · intro ha
    obtain ⟨e,l,he,hl,rfl⟩ := adj_neighbor_rep ha.adj
    obtain ⟨hm,hval'⟩ := (neighbor_profile_iff o x r hx _ _ _ hl).mp ha
    rw [heq,hD] at hm
    obtain ⟨i,_,hei⟩ := Finset.mem_image.mp hm
    refine ⟨i,?_⟩
    rw [hp i]
    refine Vertex.ext' (by rfl) ?_
    change o.coord + Finsupp.single (d i) (k i) = o.coord + Finsupp.single e l
    rw [heq,← hei,hval i] at hval'
    rw [hei,hval']
  · rintro ⟨i,rfl⟩
    rw [hp i]
    apply (neighbor_profile_iff o x r hx _ _ _ (hk i)).mpr
    rw [heq,hval i,hD]
    exact ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩

/-- Equality of normalized values in a single direction is equivalent to
agreement of the two profiles on all neighbours in that direction. -/
theorem direction_value_iff_profiles (o x y : Vertex K F) (r s : ℕ)
    (hx : graphDistEq (hammingGraph K F) r o x)
    (hy : graphDistEq (hammingGraph K F) s o y)
    (d : F.D) (k : K) (hd : d ∈ F.allowed o.comp) (hk : k ≠ 0) :
    (x.coord-o.coord) d = (y.coord-o.coord) d ↔
      ∀ a, (hammingGraph K F).Adj o a →
        DirEq (hammingGraph K F) a (neighborAt o d k hd) →
        (Profile (hammingGraph K F) r o x a ↔ Profile (hammingGraph K F) s o y a) := by
  constructor
  · intro he a ha hdir
    obtain ⟨e,l,he',hl,rfl⟩ := adj_neighbor_rep ha
    have hed := (neighbor_direction_iff o e d l k he' hd hl hk).mp hdir
    subst e
    rw [neighbor_profile_iff o x r hx d l he' hl,neighbor_profile_iff o y s hy d l he' hl]
    simp only [Finsupp.mem_support_iff,he]
  · intro h
    by_cases hne : (x.coord-o.coord) d ≠ 0
    · let a := neighborAt o d ((x.coord-o.coord) d) hd
      have hpa : Profile (hammingGraph K F) r o x a :=
        (neighbor_profile_iff o x r hx _ _ hd hne).mpr ⟨Finsupp.mem_support_iff.mpr hne,rfl⟩
      have hdir : DirEq (hammingGraph K F) a (neighborAt o d k hd) :=
        (neighbor_direction_iff o d d _ _ hd hd hne hk).mpr rfl
      exact ((neighbor_profile_iff o y s hy d _ hd hne).mp ((h a hpa.adj hdir).mp hpa)).2
    · by_cases hny : (y.coord-o.coord) d ≠ 0
      · let a := neighborAt o d ((y.coord-o.coord) d) hd
        have hpa : Profile (hammingGraph K F) s o y a :=
          (neighbor_profile_iff o y s hy _ _ hd hny).mpr ⟨Finsupp.mem_support_iff.mpr hny,rfl⟩
        have hdir : DirEq (hammingGraph K F) a (neighborAt o d k hd) :=
          (neighbor_direction_iff o d d _ _ hd hd hny hk).mpr rfl
        exact (((neighbor_profile_iff o x r hx d _ hd hny).mp ((h a hpa.adj hdir).mpr hpa)).2).symm
      · exact (Classical.not_not.mp hne).trans (Classical.not_not.mp hny).symm

/-- The profile adjacency condition in the paper is exactly the actual
simple-graph adjacency, including the radius-zero cases. -/
theorem canonical_profile_adj [Nontrivial K] (o x y : Vertex K F) (r s : ℕ)
    (hx : graphDistEq (hammingGraph K F) r o x)
    (hy : graphDistEq (hammingGraph K F) s o y) :
    (hammingGraph K F).Adj x y ↔ ProfileAdj (hammingGraph K F) r s o x y := by
  have hx' := (graphDistEq_hamming_iff r o x).mp hx
  have hy' := (graphDistEq_hamming_iff s o y).mp hy
  let D := x.coord-o.coord
  let E := y.coord-o.coord
  have hdiff : x.coord-y.coord = D-E := by change x.coord-y.coord=(x.coord-o.coord)-(y.coord-o.coord); abel
  have hcomp : x.comp = y.comp := hx'.1.symm.trans hy'.1
  constructor
  · intro ha
    have hs : (D-E).support.card=1 := by rw [← hdiff]; exact ha.2
    obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hs
    have hdmem : d∈(D-E).support := by rw [hd]; simp
    have hne := Finsupp.mem_support_iff.mp hdmem
    have hda : d ∈ F.allowed o.comp := by
      have hmem := Finsupp.support_sub hdmem
      rcases Finset.mem_union.mp hmem with hD|hE
      · exact diff_allowed hx'.1.symm d hD
      · exact diff_allowed hy'.1.symm d hE
    obtain ⟨k,hk⟩ := exists_ne (0:K)
    refine ⟨neighborAt o d k hda,neighborAt_adj o d k hda hk,?_ ,?_⟩
    · intro a haa hn
      obtain ⟨e,l,he,hl,rfl⟩ := adj_neighbor_rep haa
      have hed : e≠d := fun hh => hn ((neighbor_direction_iff o e d l k he hda hl hk).mpr hh)
      have heq : D e = E e := by
        apply sub_eq_zero.mp
        have hzero : (D-E) e = 0 := Finsupp.notMem_support_iff.mp (by rw [hd]; simpa using hed)
        exact hzero
      rw [neighbor_profile_iff o x r hx _ _ _ hl,neighbor_profile_iff o y s hy _ _ _ hl]
      change (e∈D.support ∧ l=D e) ↔ e∈E.support ∧ l=E e
      simp only [Finsupp.mem_support_iff,heq]
    · by_contra! hn
      exact hne (sub_eq_zero.mpr ((direction_value_iff_profiles o x y r s hx hy d k hda hk).mpr hn))
  · rintro ⟨a,haa,hout,b,hb,hdir,hdiffp⟩
    obtain ⟨d,k,hd,hk,rfl⟩ := adj_neighbor_rep haa
    have hdne : D d ≠ E d := by
      intro he
      exact hdiffp ((direction_value_iff_profiles o x y r s hx hy d k hd hk).mp he b hb hdir)
    have heq (e : F.D) (hed : e≠d) : D e=E e := by
      by_cases he : e ∈ F.allowed o.comp
      · obtain ⟨l,hl⟩ := exists_ne (0:K)
        apply (direction_value_iff_profiles o x y r s hx hy e l he hl).mpr
        intro b hb hbdir
        have hnd : ¬ DirEq (hammingGraph K F) b (neighborAt o d k hd) := by
          obtain ⟨c,m,hc,hm,rfl⟩ := adj_neighbor_rep hb
          intro hcdir
          exact hed (((neighbor_direction_iff o c e m l hc he hm hl).mp hbdir).symm.trans
            ((neighbor_direction_iff o c d m k hc hd hm hk).mp hcdir))
        exact hout b hb hnd
      · have hDz : D e=0 := Finsupp.notMem_support_iff.mp (fun h => he (diff_allowed hx'.1.symm e h))
        have hEz : E e=0 := Finsupp.notMem_support_iff.mp (fun h => he (diff_allowed hy'.1.symm e h))
        exact hDz.trans hEz.symm
    have hs : (D-E).support = {d} := by
      ext e
      rw [Finsupp.mem_support_iff,Finsupp.sub_apply,sub_ne_zero,Finset.mem_singleton]
      exact ⟨fun h => by_contra (fun hn => h (heq e hn)),fun h => h.symm ▸ hdne⟩
    exact ⟨hcomp,by rw [dist,hdiff,hs]; simp⟩

/-- The complete set of local identities used for the reconstruction,
with exact neighbour class size m (=q-1). -/
structure LocalAxioms {V : Type*} (H : SimpleGraph V) (m : ℕ) : Prop where
  dir_trans : ∀ o a b c, H.Adj o a → H.Adj o b → H.Adj o c →
    DirEq H a b → DirEq H b c → DirEq H a c
  class_enum : ∀ o a, H.Adj o a → ∃ p : Fin m → V, Function.Injective p ∧
    ∀ b, H.Adj o b ∧ DirEq H b a ↔ ∃ i, p i=b
  many_dirs : ∀ (o : V) (n : ℕ), ∃ p : Fin n → V, Transversal H o p
  profile_enum : ∀ o x r, graphDistEq H r o x →
      ∃ p : Fin r → V, Transversal H o p ∧ EnumProfile H o x p
  transversal_realized : ∀ o r (p : Fin r → V), Transversal H o p →
      ∃ x, graphDistEq H r o x ∧ EnumProfile H o x p
  profile_identifies : ∀ o x y r, graphDistEq H r o x → graphDistEq H r o y →
    (∀ a, Profile H r o x a ↔ Profile H r o y a) → x=y
  profile_adj : ∀ o x y r s, graphDistEq H r o x → graphDistEq H s o y →
    (H.Adj x y ↔ ProfileAdj H r s o x y)

theorem canonical_dir_trans (o a b c : Vertex K F)
    (ha : (hammingGraph K F).Adj o a) (hb : (hammingGraph K F).Adj o b)
    (hc : (hammingGraph K F).Adj o c) (hab : DirEq (hammingGraph K F) a b)
    (hbc : DirEq (hammingGraph K F) b c) : DirEq (hammingGraph K F) a c := by
  obtain ⟨d,k,hd,hk,rfl⟩ := adj_neighbor_rep ha
  obtain ⟨e,l,he,hl,rfl⟩ := adj_neighbor_rep hb
  obtain ⟨f,m,hf,hm,rfl⟩ := adj_neighbor_rep hc
  exact (neighbor_direction_iff o d f k m hd hf hk hm).mpr
    (((neighbor_direction_iff o d e k l hd he hk hl).mp hab).trans
      ((neighbor_direction_iff o e f l m he hf hl hm).mp hbc))

theorem canonical_class_enum [Fintype K] (o a : Vertex K F)
    (ha : (hammingGraph K F).Adj o a) :
      ∃ p : Fin (Fintype.card K-1) → Vertex K F, Function.Injective p ∧
       ∀ b, (hammingGraph K F).Adj o b ∧ DirEq (hammingGraph K F) b a ↔ ∃ i, p i=b := by
  obtain ⟨d,k,hd,hk,rfl⟩ := adj_neighbor_rep ha
  let e : Fin (Fintype.card K-1) ≃ {l : K // l≠0} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_subtype_compl (· = (0:K)),Fintype.card_subtype_eq])
  let p (i : Fin (Fintype.card K-1)) := neighborAt o d (e i).1 hd
  refine ⟨p,?_ ,?_⟩
  · intro i j he
    apply e.injective
    apply Subtype.ext
    have he' := congrArg (fun x : Vertex K F => (x.coord-o.coord) d) he
    change (neighborAt o d (e i).1 hd).coord d - o.coord d =
      (neighborAt o d (e j).1 hd).coord d - o.coord d at he'
    change o.coord d + (Finsupp.single d (e i).1) d - o.coord d =
      o.coord d + (Finsupp.single d (e j).1) d - o.coord d at he'
    simpa using he'
  · intro b
    constructor
    · rintro ⟨hb,hdir⟩
      obtain ⟨d',k',hd',hk',rfl⟩ := adj_neighbor_rep hb
      have heq : d'=d := (neighbor_direction_iff o d' d k' k hd' hd hk' hk).mp hdir
      subst d'
      obtain ⟨i,hi⟩ := e.surjective ⟨k',hk'⟩
      exact ⟨i, by change neighborAt o d (e i).1 hd = _; rw [hi]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨neighborAt_adj o d (e i).1 hd (e i).2,
        (neighbor_direction_iff o d d (e i).1 k hd hd (e i).2 hk).mpr rfl⟩

theorem canonical_many_dirs [Nontrivial K] (o : Vertex K F) (n : ℕ)
    (hF : Enough F n) : ∃ p : Fin n → Vertex K F, Transversal (hammingGraph K F) o p := by
  obtain ⟨U,hU,hUa⟩ := enough_finset hF (le_refl n) o.comp
  let e : Fin n ≃ (↑U : Type v) := Fintype.equivOfCardEq (by simp [hU])
  obtain ⟨k,hk⟩ := exists_ne (0:K)
  let p (i : Fin n) := neighborAt o (e i).1 k (hUa _ (e i).2)
  refine ⟨p,⟨fun i => neighborAt_adj o _ k _ hk,?_⟩⟩
  intro i j hij hdir
  exact hij (e.injective (Subtype.ext ((neighbor_direction_iff o _ _ _ _ _ _ hk hk).mp hdir)))

theorem canonical_local_axioms [Fintype K] [Nontrivial K]
    (hF : ∀ c, (F.allowed c).Infinite) :
    LocalAxioms (hammingGraph K F) (Fintype.card K-1) :=
  ⟨canonical_dir_trans,canonical_class_enum,
    fun o n => canonical_many_dirs o n (enough_of_infinite F hF n),
    canonical_profile_enum,fun o _ => canonical_transversal_realized o,
    canonical_profile_identifies,canonical_profile_adj⟩

section FormulaAxioms
variable {V : Type*} (H : SimpleGraph V)

def dirForm {n : ℕ} (i j : Fin n) : GFormula n := eqForm i j ⊔ adjForm i j

def profileForm (r : ℕ) {n : ℕ} (o x a : Fin n) : GFormula n :=
  match r with
  | 0 => ⊥
  | r+1 => adjForm o a ⊓ distanceForm r a x

@[simp] theorem sat_dirForm {n : ℕ} (o a : Fin n) (v : Fin n → V) :
    sat H (dirForm o a) v ↔ DirEq H (v o) (v a) := by simp [dirForm,DirEq]

@[simp] theorem sat_profileForm (r : ℕ) {n : ℕ} (o x a : Fin n) (v : Fin n → V) :
    sat H (profileForm r o x a) v ↔ Profile H r (v o) (v x) (v a) := by
  cases r with
  | zero => exact Iff.rfl
  | succ r => simp [profileForm,Profile]

def transversalForm {n m : ℕ} (o : Fin n) (p : Fin m → Fin n) : GFormula n :=
  allFin (fun i => adjForm o (p i)) ⊓
      allFin (fun i => allFin (fun j => if i=j then ⊤ else (dirForm (p i) (p j)).not))

@[simp] theorem sat_transversalForm {n m : ℕ} (o : Fin n) (p : Fin m → Fin n) (v : Fin n → V) :
    sat H (transversalForm o p) v ↔ Transversal H (v o) (v ∘ p) := by
  simp only [transversalForm,Transversal,sat_and,sat_allFin,sat_adjForm,Function.comp_apply]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁,fun i j hne => ?_⟩
    have h := h₂ i j
    simpa only [hne,ite_false,sat_not,sat_dirForm] using h
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁,fun i j => ?_⟩
    by_cases he : i=j
    · have hc : sat H (⊤:GFormula n) v := (@BoundedFormula.realize_top Language.graph V H.structure Empty n Empty.elim v).mpr trivial
      simpa only [he,ite_true] using hc
    · simp only [he,ite_false,sat_not,sat_dirForm]
      exact h₂ i j he

def enumForm (r : ℕ) {n : ℕ} (o x : Fin n) (p : Fin r → Fin n) : GFormula n :=
  (iffForm (profileForm r o.castSucc x.castSucc (Fin.last n))
    (exFin fun i => eqForm (p i).castSucc (Fin.last n))).all

@[simp] theorem sat_enumForm (r : ℕ) {n : ℕ} (o x : Fin n) (p : Fin r → Fin n) (v : Fin n → V) :
    sat H (enumForm r o x p) v ↔ EnumProfile H (v o) (v x) (v ∘ p) := by
  simp [enumForm,EnumProfile,Function.comp_apply]

def profileEqualForm (r : ℕ) {n : ℕ} (o x y : Fin n) : GFormula n :=
  (iffForm (profileForm r o.castSucc x.castSucc (Fin.last n))
    (profileForm r o.castSucc y.castSucc (Fin.last n))).all

@[simp] theorem sat_profileEqualForm (r : ℕ) {n : ℕ} (o x y : Fin n) (v : Fin n → V) :
    sat H (profileEqualForm r o x y) v ↔
      ∀ a, Profile H r (v o) (v x) a ↔ Profile H r (v o) (v y) a := by
  simp [profileEqualForm]

/-- First-order expression of profile adjacency. -/
def profileAdjForm (r s : ℕ) {n : ℕ} (o x y : Fin n) : GFormula n :=
  let d := Fin.last n
  let a := Fin.last (n+1)
  let pa := profileForm r o.castSucc.castSucc x.castSucc.castSucc a
  let pb := profileForm s o.castSucc.castSucc y.castSucc.castSucc a
  let dir := dirForm a d.castSucc
  let neigh := adjForm o.castSucc.castSucc a
  (adjForm o.castSucc d ⊓
    (((neigh.imp (dir.not.imp (iffForm pa pb))).all) ⊓
      ((neigh ⊓ dir ⊓ (iffForm pa pb).not).ex))).ex

@[simp] theorem sat_profileAdjForm (r s : ℕ) {n : ℕ} (o x y : Fin n) (v : Fin n → V) :
    sat H (profileAdjForm r s o x y) v ↔ ProfileAdj H r s (v o) (v x) (v y) := by
  simp [profileAdjForm,ProfileAdj,Fin.snoc_castSucc,and_assoc]

/-- Finite list enumeration of one full neighbour class. -/
def classEnumForm {n m : ℕ} (o a : Fin n) (p : Fin m → Fin n) : GFormula n :=
  allFin (fun i => allFin (fun j => if i=j then ⊤ else (eqForm (p i) (p j)).not)) ⊓
    ((iffForm (adjForm o.castSucc (Fin.last n) ⊓ dirForm (Fin.last n) a.castSucc)
      (exFin fun i => eqForm (p i).castSucc (Fin.last n))).all)

@[simp] theorem sat_classEnumForm {n m : ℕ} (o a : Fin n) (p : Fin m → Fin n) (v : Fin n → V) :
    sat H (classEnumForm o a p) v ↔
      Function.Injective (v ∘ p) ∧
      ∀ b, H.Adj (v o) b ∧ DirEq H b (v a) ↔ ∃ i, (v ∘ p) i=b := by
  simp only [classEnumForm,sat_and,sat_allFin,sat_all,sat_iff,sat_adjForm,sat_dirForm,
    sat_exFin,sat_eqForm,Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply]
  apply and_congr_left'
  constructor
  · intro h i j hij
    by_contra! hne
    exact (sat_not H _ v).mp (by simpa only [hne,ite_false] using h i j) (by simpa using hij)
  · intro h i j
    by_cases he : i=j
    · have hc : sat H (⊤:GFormula n) v := (@BoundedFormula.realize_top Language.graph V H.structure Empty n Empty.elim v).mpr trivial
      simpa only [he,ite_true] using hc
    · simp only [he,ite_false,sat_not,sat_eqForm]
      exact fun heq => he (h heq)

end FormulaAxioms

def classEnumAxiom (m : ℕ) : GFormula 2 := (adjForm 0 1).imp
      (exLast 2 m (classEnumForm (Fin.castAdd m 0) (Fin.castAdd m 1) (Fin.natAdd 2)))
theorem sat_classEnumAxiom {Z : Type*} (G' : SimpleGraph Z) (m : ℕ) (v : Fin 2 → Z) :
    sat G' (classEnumAxiom m) v ↔ G'.Adj (v 0) (v 1) →
      ∃ p : Fin m → Z, Function.Injective p ∧
        ∀ b, G'.Adj (v 0) b ∧ DirEq G' b (v 1) ↔ ∃ i, p i=b := by
  simp [classEnumAxiom,sat_exLast,Function.comp_def]

def manyDirsAxiom (n : ℕ) : GFormula 1 :=
    exLast 1 n (transversalForm (Fin.castAdd n 0) (Fin.natAdd 1))
theorem sat_manyDirsAxiom {Z : Type*} (G' : SimpleGraph Z) (n : ℕ) (v : Fin 1 → Z) :
    sat G' (manyDirsAxiom n) v ↔ ∃ p : Fin n → Z, Transversal G' (v 0) p := by
  simp [manyDirsAxiom,sat_exLast,Function.comp_def]

def profileEnumAxiom (r : ℕ) : GFormula 2 := (distanceForm r 0 1).imp
      (exLast 2 r (transversalForm (Fin.castAdd r 0) (Fin.natAdd 2) ⊓
        enumForm r (Fin.castAdd r 0) (Fin.castAdd r 1) (Fin.natAdd 2)))
theorem sat_profileEnumAxiom {Z : Type*} (G' : SimpleGraph Z) (r : ℕ) (v : Fin 2 → Z) :
    sat G' (profileEnumAxiom r) v ↔ graphDistEq G' r (v 0) (v 1) →
      ∃ p : Fin r → Z, Transversal G' (v 0) p ∧ EnumProfile G' (v 0) (v 1) p := by
  simp [profileEnumAxiom,sat_exLast,Function.comp_def]

def transversalRealizedAxiom (r : ℕ) : GFormula (1+r) :=
    let o' : Fin (1+r) := Fin.castAdd r 0
    let p' : Fin r → Fin (1+r) := Fin.natAdd 1
    (transversalForm o' p').imp
      ((distanceForm r o'.castSucc (Fin.last (1+r)) ⊓
        enumForm r o'.castSucc (Fin.last (1+r)) (fun i => (p' i).castSucc)).ex)
theorem sat_transversalRealizedAxiom {Z : Type*} (G' : SimpleGraph Z) (r : ℕ) (v : Fin (1+r) → Z) :
    sat G' (transversalRealizedAxiom r) v ↔
      Transversal G' (v (Fin.castAdd r 0)) (v ∘ Fin.natAdd 1) →
      ∃ x, graphDistEq G' r (v (Fin.castAdd r 0)) x ∧
        EnumProfile G' (v (Fin.castAdd r 0)) x (v ∘ Fin.natAdd 1) := by
  simp only [transversalRealizedAxiom,sat_imp,sat_transversalForm,sat_ex,sat_and,
    sat_distanceForm,sat_enumForm,Function.comp_def,Fin.snoc_castSucc,Fin.snoc_last]

/-- The local axioms are first-order properties. In particular they
transfer to every model of the complete limit theory. -/
theorem localAxioms_of_sameTheory {V W : Type*} (H : SimpleGraph V) (J : SimpleGraph W)
    {m : ℕ} (h : SameTheory H J) (hj : LocalAxioms J m) : LocalAxioms H m := by
  constructor
  · let φ : GFormula 4 := (adjForm 0 1).imp ((adjForm 0 2).imp
      ((adjForm 0 3).imp ((dirForm 1 2).imp ((dirForm 2 3).imp (dirForm 1 3)))))
    have hJ (v : Fin 4 → W) : sat J φ v := by
      simpa [φ] using hj.dir_trans (v 0) (v 1) (v 2) (v 3)
    have hH := (sameTheory_transfer_forall H h φ).mpr hJ
    intro o a b c
    simpa [φ] using hH ![o,a,b,c]
  · have hJ (v : Fin 2 → W) : sat J (classEnumAxiom m) v :=
      (sat_classEnumAxiom J m v).mpr (hj.class_enum (v 0) (v 1))
    have hH := (sameTheory_transfer_forall H h (classEnumAxiom m)).mpr hJ
    intro o a
    simpa using (sat_classEnumAxiom H m ![o,a]).mp (hH ![o,a])
  · intro o n
    have hH := (sameTheory_transfer_forall H h (manyDirsAxiom n)).mpr
      (fun v => (sat_manyDirsAxiom J n v).mpr (hj.many_dirs (v 0) n))
    simpa using (sat_manyDirsAxiom H n ![o]).mp (hH ![o])
  · intro o x r
    have hH := (sameTheory_transfer_forall H h (profileEnumAxiom r)).mpr
      (fun v => (sat_profileEnumAxiom J r v).mpr (hj.profile_enum (v 0) (v 1) r))
    simpa using (sat_profileEnumAxiom H r ![o,x]).mp (hH ![o,x])
  · intro o r p
    have hH := (sameTheory_transfer_forall H h (transversalRealizedAxiom r)).mpr
      (fun v => (sat_transversalRealizedAxiom J r v).mpr
        (hj.transversal_realized (v (Fin.castAdd r 0)) r (v ∘ Fin.natAdd 1)))
    have hvec : (Fin.append ![o] p ∘ Fin.natAdd 1) = p := by funext i; simp
    simpa [hvec] using (sat_transversalRealizedAxiom H r (Fin.append ![o] p)).mp
      (hH (Fin.append ![o] p))
  · intro o x y r
    let φ : GFormula 3 := (distanceForm r 0 1).imp ((distanceForm r 0 2).imp
      ((profileEqualForm r 0 1 2).imp (eqForm 1 2)))
    have hH := (sameTheory_transfer_forall H h φ).mpr (fun v => by
      simpa [φ] using hj.profile_identifies (v 0) (v 1) (v 2) r)
    simpa [φ] using hH ![o,x,y]
  · intro o x y r s
    let φ : GFormula 3 := (distanceForm r 0 1).imp ((distanceForm s 0 2).imp
      (iffForm (adjForm 1 2) (profileAdjForm r s 0 1 2)))
    have hH := (sameTheory_transfer_forall H h φ).mpr (fun v => by
      simpa [φ] using hj.profile_adj (v 0) (v 1) (v 2) r s)
    simpa [φ] using hH ![o,x,y]

theorem model_local_axioms {V : Type*} (H : SimpleGraph V) (q : ℕ) [Fact (1<q)]
    (h : SameTheory H (hammingGraph (ZMod q) standardInfiniteFrame)) :
    LocalAxioms H (q-1) := by
  have hloc := canonical_local_axioms (K:=ZMod q) (F:=standardInfiniteFrame) (fun _ => Set.infinite_univ)
  have hq : NeZero q := ⟨by have := Fact.out (p:=1<q); omega⟩
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  rw [hcard] at hloc
  exact localAxioms_of_sameTheory H _ h hloc

/-! ## Reconstructing every connected component from the FO axioms -/

section Reconstruction
variable {V : Type u} (H : SimpleGraph V)

/-- Bounded path reachability agrees with Mathlib's actual walk
reachability. -/
theorem graphClose_reachable (r : ℕ) {x y : V} (h : graphClose H r x y) :
    H.Reachable x y := by
  induction r generalizing x y with
  | zero => subst y; exact SimpleGraph.Reachable.rfl
  | succ r ih =>
    rcases h with h|⟨z,hxz,hzy⟩
    · exact ih h
    · exact hxz.reachable.trans (ih hzy)

theorem reachable_exists_graphClose {x y : V} (h : H.Reachable x y) :
    ∃ r, graphClose H r x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨0,rfl⟩
  | cons ha p ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨r+1,Or.inr ⟨_,ha,hr⟩⟩

theorem graphDistEq_unique {x y : V} {r s : ℕ}
    (hr : graphDistEq H r x y) (hs : graphDistEq H s x y) : r=s := by
  rcases lt_trichotomy r s with h|h|h
  · exact False.elim (hs.2 r h hr.1)
  · exact h
  · exact False.elim (hr.2 s h hs.1)

/-- The actual connected component of a specified root. -/
abbrev Rooted (o : V) := {x : V // H.Reachable o x}

def radius {o : V} (x : Rooted H o) : ℕ :=
  Nat.find (reachable_exists_graphClose H x.2)

theorem radius_spec {o : V} (x : Rooted H o) : graphDistEq H (radius H x) o x.1 := by
  let hex : ∃ r, graphClose H r o x.1 := reachable_exists_graphClose H x.2
  change graphDistEq H (Nat.find hex) o x.1
  exact ⟨Nat.find_spec hex,fun s hs => Nat.find_min hex hs⟩

abbrev Neighbour (o : V) := {a : V // H.Adj o a}

variable {m : ℕ} (h : LocalAxioms H m) (o : V)

/-- Its direction equivalence relation on the neighbour set. -/
def neighbourSetoid : Setoid (Neighbour H o) where
  r a b := DirEq H a.1 b.1
  iseqv := ⟨fun _ => Or.inl rfl,
    fun hr => hr.elim (fun he => Or.inl he.symm) (fun ha => Or.inr ha.symm),
    fun {a b c} hab hbc => h.dir_trans o a.1 b.1 c.1 a.2 b.2 c.2 hab hbc⟩

abbrev Directions := Quotient (neighbourSetoid H h o)

def direction (a : Neighbour H o) : Directions H h o :=
  Quotient.mk (neighbourSetoid H h o) a

theorem direction_eq_iff {a b : Neighbour H o} :
    direction H h o a = direction H h o b ↔ DirEq H a.1 b.1 :=
  Quotient.eq

abbrev DirectionClass (d : Directions H h o) :=
  {a : Neighbour H o // direction H h o a = d}

/-- Each direction really has exactly m neighbours, by the transferred
class enumeration axiom. -/
def directionClassEquiv (d : Directions H h o) :
    Fin m ≃ DirectionClass H h o d := by
  let a := (Quotient.exists_rep d).choose
  have ha := (Quotient.exists_rep d).choose_spec
  let p := (h.class_enum o a.1 a.2).choose
  have hp := (h.class_enum o a.1 a.2).choose_spec.1
  have hclass := (h.class_enum o a.1 a.2).choose_spec.2
  have hpa (i : Fin m) : H.Adj o (p i) ∧ DirEq H (p i) a.1 :=
    (hclass (p i)).mpr ⟨i,rfl⟩
  let f (i : Fin m) : DirectionClass H h o d :=
    ⟨⟨p i,(hpa i).1⟩, ((direction_eq_iff H h o).mpr (hpa i).2).trans ha⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j he
    exact hp (congrArg (fun x : DirectionClass H h o d => x.1.1) he)
  · intro b
    have hdir := (direction_eq_iff H h o).mp (b.2.trans ha.symm)
    obtain ⟨i,hi⟩ := (hclass b.1.1).mp ⟨b.1.2,hdir⟩
    exact ⟨i,Subtype.ext (Subtype.ext hi)⟩

/-- There are infinitely many distinct directions at every root. -/
theorem directions_infinite : Infinite (Directions H h o) := by
  by_contra! hfin
  let _ : Finite (Directions H h o) := hfin
  let _ : Fintype (Directions H h o) := Fintype.ofFinite _
  obtain ⟨p,hp⟩ := h.many_dirs o (Fintype.card (Directions H h o)+1)
  let f (i : Fin (Fintype.card (Directions H h o)+1)) := direction H h o ⟨p i,hp.1 i⟩
  have hf : Function.Injective f := by
    intro i j he
    by_contra! hn
    exact hp.2 i j hn ((direction_eq_iff H h o).mp he)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hc
  omega

/-- A chosen finite enumeration of the actual root profile. -/
def profileEnum (x : Rooted H o) : Fin (radius H x) → V :=
  (h.profile_enum o x.1 (radius H x) (radius_spec H x)).choose

theorem profileEnum_trans (x : Rooted H o) :
    Transversal H o (profileEnum H h o x) :=
  (h.profile_enum o x.1 (radius H x) (radius_spec H x)).choose_spec.1

theorem profileEnum_exact (x : Rooted H o) :
    EnumProfile H o x.1 (profileEnum H h o x) :=
  (h.profile_enum o x.1 (radius H x) (radius_spec H x)).choose_spec.2

def enumNeighbour (x : Rooted H o) (i : Fin (radius H x)) : Neighbour H o :=
  ⟨profileEnum H h o x i,(profileEnum_trans H h o x).1 i⟩

def enumDirection (x : Rooted H o) (i : Fin (radius H x)) : Directions H h o :=
  direction H h o (enumNeighbour H h o x i)

theorem enumDirection_injective (x : Rooted H o) : Function.Injective (enumDirection H h o x) := by
  intro i j he
  by_contra! hn
  exact (profileEnum_trans H h o x).2 i j hn ((direction_eq_iff H h o).mp he)

theorem unique_profile_in_direction {x : Rooted H o} {a b : Neighbour H o}
    (hd : direction H h o a = direction H h o b)
    (ha : Profile H (radius H x) o x.1 a.1)
    (hb : Profile H (radius H x) o x.1 b.1) : a=b := by
  obtain ⟨i,hi⟩ := (profileEnum_exact H h o x _).mp ha
  obtain ⟨j,hj⟩ := (profileEnum_exact H h o x _).mp hb
  have hi' : enumNeighbour H h o x i = a := Subtype.ext hi
  have hj' : enumNeighbour H h o x j = b := Subtype.ext hj
  have he : enumDirection H h o x i = enumDirection H h o x j := by
    unfold enumDirection
    rwa [hi',hj']
  have hij := enumDirection_injective H h o x he
  exact hi'.symm.trans (hij.symm ▸ hj')

variable [Fintype K] (hm : m = Fintype.card K - 1)

/-- Label each class by the nonzero elements of the fixed q-symbol
alphabet. The zero symbol means no chosen neighbour in a direction. -/
def label (d : Directions H h o) : DirectionClass H h o d ≃ {k : K // k≠0} :=
  (directionClassEquiv H h o d).symm.trans (Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,hm,Fintype.card_subtype_compl (· = (0:K)),Fintype.card_subtype_eq]))

def hasProfile (x : Rooted H o) (d : Directions H h o) : Prop :=
  ∃ a : DirectionClass H h o d, Profile H (radius H x) o x.1 a.1.1

def coordValue (x : Rooted H o) (d : Directions H h o) : K :=
  if hd : hasProfile H h o x d then (label H h o hm d hd.choose).1 else 0

theorem coordValue_ne_zero_iff (x : Rooted H o) (d : Directions H h o) :
    coordValue H h o hm x d ≠ 0 ↔ hasProfile H h o x d := by
  by_cases hd : hasProfile H h o x d
  · rw [coordValue,dite_eq_left hd]
    exact ⟨fun _ => hd,fun _ => (label H h o hm d hd.choose).2⟩
  · simp [coordValue,hd]

theorem hasProfile_iff_enum (x : Rooted H o) (d : Directions H h o) :
    hasProfile H h o x d ↔ ∃ i, enumDirection H h o x i=d := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨i,hi⟩ := (profileEnum_exact H h o x a.1.1).mp ha
    have hi' : enumNeighbour H h o x i=a.1 := Subtype.ext hi
    exact ⟨i,(congrArg (direction H h o) hi').trans a.2⟩
  · rintro ⟨i,hi⟩
    exact ⟨⟨enumNeighbour H h o x i,hi⟩,(profileEnum_exact H h o x _).mpr ⟨i,rfl⟩⟩

/-- The actual finite-support coordinate vector of a vertex. Its
finite support is the set of directions represented in the profile. -/
def rootCoords (x : Rooted H o) : Directions H h o →₀ K :=
  Finsupp.onFinset (Finset.univ.image (enumDirection H h o x)) (coordValue H h o hm x)
    (fun d hd => by
      obtain ⟨i,hi⟩ := (hasProfile_iff_enum H h o x d).mp ((coordValue_ne_zero_iff H h o hm x d).mp hd)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)

theorem rootCoords_support (x : Rooted H o) :
    (rootCoords H h o hm x).support = Finset.univ.image (enumDirection H h o x) := by
  ext d
  rw [Finsupp.mem_support_iff,rootCoords,Finsupp.onFinset_apply,coordValue_ne_zero_iff,
    hasProfile_iff_enum,Finset.mem_image]
  simp

theorem rootCoords_radius (x : Rooted H o) :
    (rootCoords H h o hm x).support.card = radius H x := by
  rw [rootCoords_support,Finset.card_image_of_injective _ (enumDirection_injective H h o x),
    Finset.card_univ,Fintype.card_fin]

/-- An individual nonzero symbol occurs precisely when the corresponding
actual root neighbour is in the profile. -/
theorem rootCoords_label_iff (x : Rooted H o) (d : Directions H h o) (a : DirectionClass H h o d) :
    rootCoords H h o hm x d = (label H h o hm d a).1 ↔
      Profile H (radius H x) o x.1 a.1.1 := by
  rw [rootCoords,Finsupp.onFinset_apply]
  by_cases hd : hasProfile H h o x d
  · rw [coordValue,dite_eq_left hd]
    constructor
    · intro he
      have hEq : hd.choose = a := (label H h o hm d).injective (Subtype.ext he)
      exact hEq ▸ hd.choose_spec
    · intro hpa
      have hEq : hd.choose = a := Subtype.ext (unique_profile_in_direction H h o
        (hd.choose.2.trans a.2.symm) hd.choose_spec hpa)
      rw [hEq]
  · rw [coordValue,dite_eq_right hd]
    exact ⟨fun he => False.elim ((label H h o hm d a).2 he.symm),
      fun ha => False.elim (hd ⟨a,ha⟩)⟩

/-- Coordinate coding is injective, via the FO profile-identification
axiom and the exact cardinality of the support. -/
theorem rootCoords_injective : Function.Injective (rootCoords H h o hm) := by
  intro x y he
  have hr : radius H x = radius H y := by
    rw [← rootCoords_radius H h o hm x,he,rootCoords_radius]
  apply Subtype.ext
  apply h.profile_identifies o x.1 y.1 (radius H x) (radius_spec H x)
    (hr.symm ▸ radius_spec H y)
  intro a
  by_cases ha : H.Adj o a
  · let b : Neighbour H o := ⟨a,ha⟩
    let d := direction H h o b
    let e : DirectionClass H h o d := ⟨b,rfl⟩
    have hx := (rootCoords_label_iff H h o hm x d e).symm
    have hy := (rootCoords_label_iff H h o hm y d e).symm
    change Profile H (radius H x) o x.1 a ↔ _ at hx
    change Profile H (radius H y) o y.1 a ↔ _ at hy
    rw [hr,he] at hx
    rw [hr]
    exact hx.trans hy.symm
  · exact ⟨fun h => False.elim (ha h.adj),fun h => False.elim (ha h.adj)⟩

theorem rootCoords_support_iff (x : Rooted H o) (d : Directions H h o) :
    d ∈ (rootCoords H h o hm x).support ↔ hasProfile H h o x d := by
  rw [Finsupp.mem_support_iff,rootCoords,Finsupp.onFinset_apply,coordValue_ne_zero_iff]

/-- The coordinate coding is surjective onto all finitely supported
vectors over the fixed alphabet, by realization of finite transversals. -/
theorem rootCoords_surjective : Function.Surjective (rootCoords H h o hm) := by
  intro f
  let r := f.support.card
  let e : Fin r ≃ ↑f.support := Fintype.equivOfCardEq (by simp [r])
  let b (i : Fin r) : DirectionClass H h o (e i).1 :=
    (label H h o hm (e i).1).symm ⟨f (e i).1,Finsupp.mem_support_iff.mp (e i).2⟩
  let p (i : Fin r) : V := (b i).1.1
  have hp (i : Fin r) : H.Adj o (p i) := (b i).1.2
  have hps (i : Fin r) : direction H h o (b i).1 = (e i).1 := (b i).2
  have ht : Transversal H o p := by
    exact ⟨hp,fun i j hij hdir => hij (e.injective (Subtype.ext ((hps i).symm.trans
      (((direction_eq_iff H h o).mpr hdir).trans (hps j)))))⟩
  obtain ⟨v,hv,hprof⟩ := h.transversal_realized o r p ht
  let x : Rooted H o := ⟨v,graphClose_reachable H r hv.1⟩
  have hr : radius H x = r := graphDistEq_unique H (radius_spec H x) hv
  refine ⟨x,?_⟩
  apply Finsupp.ext
  intro d
  by_cases hd : d ∈ f.support
  · obtain ⟨i,hi⟩ := e.surjective ⟨d,hd⟩
    have hval : (label H h o hm (e i).1 (b i)).1 = f (e i).1 := by
      change ((label H h o hm (e i).1) ((label H h o hm (e i).1).symm _)).1 = _
      rw [Equiv.apply_symm_apply]
    have hpa : Profile H (radius H x) o x.1 (b i).1.1 := by
      rw [hr]
      exact (hprof _).mpr ⟨i,rfl⟩
    have heq := (rootCoords_label_iff H h o hm x (e i).1 (b i)).mpr hpa
    rw [hval,hi] at heq
    exact heq
  · rw [Finsupp.notMem_support_iff.mp hd]
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    obtain ⟨a,ha⟩ := (rootCoords_support_iff H h o hm x d).mp hmem
    have hap : Profile H r o v a.1.1 := hr ▸ ha
    obtain ⟨i,hi⟩ := (hprof _).mp hap
    have hne : (b i).1 = a.1 := Subtype.ext hi
    have hed : (e i).1=d := (hps i).symm.trans ((congrArg (direction H h o) hne).trans a.2)
    exact hd (hed ▸ (e i).2)

/-- Agreement of all profile symbols in a given direction is precisely
equality of that coordinate. -/
theorem rootCoords_dir_iff (x y : Rooted H o) (d : Directions H h o) :
    rootCoords H h o hm x d = rootCoords H h o hm y d ↔
        ∀ a : DirectionClass H h o d,
          Profile H (radius H x) o x.1 a.1.1 ↔ Profile H (radius H y) o y.1 a.1.1 := by
  constructor
  · intro he a
    rw [← rootCoords_label_iff H h o hm x d a,← rootCoords_label_iff H h o hm y d a,he]
  · intro he
    by_cases hx : rootCoords H h o hm x d ≠ 0
    · let a := (label H h o hm d).symm ⟨rootCoords H h o hm x d,hx⟩
      have hl : (label H h o hm d a).1 = rootCoords H h o hm x d := by
        change ((label H h o hm d) ((label H h o hm d).symm _)).1 = _
        rw [Equiv.apply_symm_apply]
      have hax := (rootCoords_label_iff H h o hm x d a).mp hl.symm
      exact hl.symm.trans ((rootCoords_label_iff H h o hm y d a).mpr ((he a).mp hax)).symm
    · by_cases hy : rootCoords H h o hm y d ≠ 0
      · let a := (label H h o hm d).symm ⟨rootCoords H h o hm y d,hy⟩
        have hl : (label H h o hm d a).1 = rootCoords H h o hm y d := by
          change ((label H h o hm d) ((label H h o hm d).symm _)).1 = _
          rw [Equiv.apply_symm_apply]
        have hay := (rootCoords_label_iff H h o hm y d a).mp hl.symm
        exact ((rootCoords_label_iff H h o hm x d a).mpr ((he a).mpr hay)).trans hl
      · exact (Classical.not_not.mp hx).trans (Classical.not_not.mp hy).symm

/-- Rooted coordinate coding is a graph isomorphism onto one finitary
Hamming product, with its actual finite-support Hamming distance. -/
theorem rootCoords_adj (x y : Rooted H o) :
    H.Adj x.1 y.1 ↔ (rootCoords H h o hm x - rootCoords H h o hm y).support.card = 1 := by
  rw [h.profile_adj o x.1 y.1 (radius H x) (radius H y) (radius_spec H x) (radius_spec H y)]
  let D := rootCoords H h o hm x
  let E := rootCoords H h o hm y
  constructor
  · rintro ⟨a,ha,hout,b,hb,hdir,hdiff⟩
    let d := direction H h o ⟨a,ha⟩
    have hdne : D d ≠ E d := by
      intro he
      let c : DirectionClass H h o d := ⟨⟨b,hb⟩,(direction_eq_iff H h o).mpr hdir⟩
      exact hdiff ((rootCoords_dir_iff H h o hm x y d).mp he c)
    have heq (d' : Directions H h o) (hn : d'≠d) : D d' = E d' :=
      (rootCoords_dir_iff H h o hm x y d').mpr (fun c => hout c.1.1 c.1.2
        (fun hdir => hn (c.2.symm.trans ((direction_eq_iff H h o).mpr hdir))))
    have hs : (D-E).support = {d} := by
      ext e
      rw [Finsupp.mem_support_iff,Finsupp.sub_apply,sub_ne_zero,Finset.mem_singleton]
      exact ⟨fun h => by_contra (fun hn => h (heq e hn)),fun h => h.symm ▸ hdne⟩
    change (D-E).support.card=1
    rw [hs]
    simp
  · intro hs
    change (D-E).support.card=1 at hs
    obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hs
    obtain ⟨a,ha⟩ := Quotient.exists_rep d
    have ha' : direction H h o a=d := ha
    have hdne : D d ≠ E d := by
      have hm' : d ∈ (D-E).support := by rw [hd]; simp
      exact sub_ne_zero.mp (Finsupp.mem_support_iff.mp hm')
    have heq (d' : Directions H h o) (hne : d'≠d) : D d' = E d' :=
      sub_eq_zero.mp (Finsupp.notMem_support_iff.mp (by rw [hd]; simpa using hne))
    refine ⟨a.1,a.2,?_,?_⟩
    · intro b hb hdir
      let d' := direction H h o ⟨b,hb⟩
      have hne : d'≠d := fun he => hdir ((direction_eq_iff H h o).mp (he.trans ha'.symm))
      exact (rootCoords_dir_iff H h o hm x y d').mp (heq d' hne) ⟨⟨b,hb⟩,rfl⟩
    · by_contra! hno
      apply hdne
      apply (rootCoords_dir_iff H h o hm x y d).mpr
      intro b
      exact hno b.1.1 b.1.2 ((direction_eq_iff H h o).mp (b.2.trans ha'.symm))

/-- The component is equivalent to the complete finitary product of all
its (infinitely many) directions. -/
def rootedEquiv : Rooted H o ≃ (Directions H h o →₀ K) :=
  Equiv.ofBijective _ ⟨rootCoords_injective H h o hm,rootCoords_surjective H h o hm⟩

#print axioms rootCoords_surjective
#print axioms rootCoords_adj
#print axioms rootedEquiv

#print axioms directionClassEquiv
#print axioms directions_infinite
#print axioms rootCoords_injective
end Reconstruction

/-- Choose one actual vertex of each graph-theoretic connected component. -/
def componentRoot {V : Type u} (H : SimpleGraph V) (c : H.ConnectedComponent) : V :=
  c.nonempty_supp.choose

theorem componentRoot_mem {V : Type u} (H : SimpleGraph V) (c : H.ConnectedComponent) :
    componentRoot H c ∈ c.supp := c.nonempty_supp.choose_spec

/-- The subtype of a component agrees with vertices reachable from its
chosen root. -/
def componentRootedEquiv {V : Type u} (H : SimpleGraph V) (c : H.ConnectedComponent) :
    ↑c.supp ≃ Rooted H (componentRoot H c) where
  toFun x := ⟨x.1,c.reachable_of_mem_supp (componentRoot_mem H c) x.2⟩
  invFun x := ⟨x.1,(SimpleGraph.ConnectedComponent.eq.mpr x.2.symm).trans (componentRoot_mem H c)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Each actual connected component of any graph satisfying the fixed
alphabet FO axioms is a finitary Hamming product with infinitely many
directions and the specified finite alphabet. -/
theorem components_are_hamming {V : Type u} (H : SimpleGraph V)
    [Fintype K] (h : LocalAxioms H (Fintype.card K-1)) (c : H.ConnectedComponent) :
    ∃ D : Type u, Infinite D ∧ ∃ e : ↑c.supp ≃ (D →₀ K),
      ∀ a b : ↑c.supp, H.Adj a.1 b.1 ↔ (e a-e b).support.card=1 := by
  let o := componentRoot H c
  let e := (componentRootedEquiv H c).trans (rootedEquiv H h o rfl)
  exact ⟨Directions H h o,directions_infinite H h o,e,fun a b =>
    rootCoords_adj H h o rfl ((componentRootedEquiv H c) a) ((componentRootedEquiv H c) b)⟩

/-- The full graph decomposes as the disjoint union of its actual
components, not an arbitrary partition. -/
def componentSigmaEquiv {V : Type u} (H : SimpleGraph V) :
    V ≃ (Σ c : H.ConnectedComponent, ↑c.supp) where
  toFun v := ⟨H.connectedComponentMk v,⟨v,rfl⟩⟩
  invFun a := a.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨c,⟨v,hv⟩⟩
    have he : H.connectedComponentMk v=c := hv
    subst c
    rfl

/-- Reconstructed frame, with disjoint sets of directions in the
components. -/
def reconstructionFrame {V : Type u} (H : SimpleGraph V) {m : ℕ} (h : LocalAxioms H m) :
    Frame.{u,u} where
  C := H.ConnectedComponent
  D := Σ c : H.ConnectedComponent, Directions H h (componentRoot H c)
  allowed c := Set.range (Sigma.mk c)

theorem reconstructionFrame_infinite {V : Type u} (H : SimpleGraph V) {m : ℕ} (h : LocalAxioms H m) :
    ∀ c, ((reconstructionFrame H h).allowed c).Infinite := by
  intro c
  let _ : Infinite (Directions H h (componentRoot H c)) := directions_infinite H h _
  exact Set.infinite_range_of_injective (Function.Embedding.sigmaMk c).injective

/-- Embed a coordinate vector for a single component into the common
reservoir of directions. The image support stays inside that
component's allowed directions. -/
def componentVectorVertex {V : Type u} (H : SimpleGraph V) {m : ℕ} (h : LocalAxioms H m)
    (c : H.ConnectedComponent) (v : Directions H h (componentRoot H c) →₀ K) :
    Vertex K (reconstructionFrame H h) where
  comp := c
  coord := Finsupp.embDomain (Function.Embedding.sigmaMk c) v
  valid := by
    intro d hd
    let e := Function.Embedding.sigmaMk (β := fun c => Directions H h (componentRoot H c)) c
    have hd' : d ∈ (Finsupp.embDomain e v).support := Finsupp.mem_support_iff.mpr hd
    rw [Finsupp.support_embDomain] at hd'
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hd'
    exact ⟨i,hi⟩

/-- Finitely supported functions on the common reservoir, with support
in the chosen component's directions, are exactly the usual single
component coordinate vectors. -/
def sigmaVectorEquiv {V : Type u} (H : SimpleGraph V) {m : ℕ} (h : LocalAxioms H m) :
    (Σ c : H.ConnectedComponent, Directions H h (componentRoot H c) →₀ K) ≃
      Vertex K (reconstructionFrame H h) where
  toFun v := componentVectorVertex H h v.1 v.2
  invFun x := 
    let e := Function.Embedding.sigmaMk (β := fun c => Directions H h (componentRoot H c)) x.comp
    ⟨x.comp,Finsupp.comapDomain e x.coord e.injective.injOn⟩
  left_inv := by
    rintro ⟨c,v⟩
    let e := Function.Embedding.sigmaMk (β := fun c => Directions H h (componentRoot H c)) c
    change (Sigma.mk c (Finsupp.comapDomain e
      (Finsupp.embDomain e v) e.injective.injOn) :
      Σ c : H.ConnectedComponent, Directions H h (componentRoot H c) →₀ K) = Sigma.mk c v
    rw [Finsupp.comapDomain_embDomain]
  right_inv x := by
    refine Vertex.ext' (by rfl) ?_
    apply Finsupp.embDomain_comapDomain
    exact fun d hd => x.valid d (Finsupp.mem_support_iff.mp hd)

/-- Comparison of two vectors embedded into the same component. -/
theorem componentVector_distance {V : Type u} (H : SimpleGraph V) {m : ℕ}
    (h : LocalAxioms H m) (c : H.ConnectedComponent)
    (x y : Directions H h (componentRoot H c) →₀ K) :
    dist (componentVectorVertex H h c x) (componentVectorVertex H h c y) = (x-y).support.card := by
  let e := Function.Embedding.sigmaMk (β := fun c => Directions H h (componentRoot H c)) c
  change (Finsupp.embDomain e x - Finsupp.embDomain e y).support.card = _
  have he : Finsupp.embDomain e x - Finsupp.embDomain e y = Finsupp.embDomain e (x-y) := by
    have hAdd : ∀ a b : Directions H h (componentRoot H c) →₀ K,
        Finsupp.embDomain e (a+b) = Finsupp.embDomain e a + Finsupp.embDomain e b :=
      fun a b => Finsupp.embDomain_add e a b
    have hsum := hAdd (x-y) y
    rw [sub_add_cancel] at hsum
    exact (sub_eq_iff_eq_add.mpr hsum)
  rw [he,Finsupp.support_embDomain,Finset.card_map]

/-- Global isomorphism between the graph and the disjoint union of
infinite-direction finitary Hamming products. -/
def reconstructionEquiv {V : Type u} (H : SimpleGraph V) [Fintype K]
    (h : LocalAxioms H (Fintype.card K-1)) :
    V ≃ Vertex K (reconstructionFrame H h) :=
  (componentSigmaEquiv H).trans ((Equiv.sigmaCongrRight (fun c =>
    (componentRootedEquiv H c).trans (rootedEquiv H h (componentRoot H c) rfl))).trans
    (sigmaVectorEquiv H h))

theorem sigma_component_adj {V : Type u} (H : SimpleGraph V) [Fintype K]
    (h : LocalAxioms H (Fintype.card K-1)) (c d : H.ConnectedComponent)
    (a : ↑c.supp) (b : ↑d.supp) :
    H.Adj a.1 b.1 ↔ (hammingGraph K (reconstructionFrame H h)).Adj
      (componentVectorVertex H h c (rootCoords H h _ rfl ((componentRootedEquiv H c) a)))
      (componentVectorVertex H h d (rootCoords H h _ rfl ((componentRootedEquiv H d) b))) := by
  by_cases he : c=d
  · subst d
    change H.Adj a.1 b.1 ↔ c=c ∧ dist
      (componentVectorVertex H h c (rootCoords H h _ rfl ((componentRootedEquiv H c) a)))
      (componentVectorVertex H h c (rootCoords H h _ rfl ((componentRootedEquiv H c) b)))=1
    rw [componentVector_distance]
    have hh := rootCoords_adj H h (componentRoot H c) (K:=K) rfl
      ((componentRootedEquiv H c) a) ((componentRootedEquiv H c) b)
    exact ⟨fun ha => ⟨rfl,hh.mp ha⟩,fun h' => hh.mpr h'.2⟩
  · exact ⟨fun hxy => False.elim (he (a.2.symm.trans
          ((SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).trans b.2))),
      fun hxy => False.elim (he hxy.1)⟩

theorem reconstruction_adj {V : Type u} (H : SimpleGraph V) [Fintype K]
    (h : LocalAxioms H (Fintype.card K-1)) (x y : V) :
    H.Adj x y ↔ (hammingGraph K (reconstructionFrame H h)).Adj
      (reconstructionEquiv H h x) (reconstructionEquiv H h y) := by
  have happ (z : V) : reconstructionEquiv H h z =
      componentVectorVertex H h (H.connectedComponentMk z)
        (rootCoords H h _ rfl ((componentRootedEquiv H (H.connectedComponentMk z)) ⟨z,rfl⟩)) := by
    simp only [reconstructionEquiv,Equiv.trans_apply,Equiv.sigmaCongrRight_apply,
      sigmaVectorEquiv,componentSigmaEquiv,rootedEquiv,Equiv.coe_fn_mk]
    exact congrArg (componentVectorVertex H h (H.connectedComponentMk z)) (Equiv.ofBijective_apply _ _ _)
  rw [happ x,happ y]
  exact sigma_component_adj (K:=K) H h (H.connectedComponentMk x) (H.connectedComponentMk y)
    ⟨x,rfl⟩ ⟨y,rfl⟩

/-- Complete reverse model classification at graph level: every graph
elementarily equivalent to the canonical fixed-q graph is isomorphic to
a union of the asserted products. -/
theorem sameTheory_classification {V : Type u} (H : SimpleGraph V) (q : ℕ) [Fact (1<q)]
    (h : SameTheory H (hammingGraph (ZMod q) standardInfiniteFrame)) :
    ∃ F : Frame.{u,u}, (∀ c, (F.allowed c).Infinite) ∧
      ∃ e : V ≃ Vertex (ZMod q) F, ∀ x y,
        H.Adj x y ↔ (hammingGraph (ZMod q) F).Adj (e x) (e y) := by
  have hl := model_local_axioms H q h
  have : NeZero q := ⟨by have := Fact.out (p:=1<q); omega⟩
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  have h' : LocalAxioms H (Fintype.card (ZMod q)-1) := by rw [hcard]; exact hl
  exact ⟨reconstructionFrame H h',reconstructionFrame_infinite H h',
    reconstructionEquiv H h', reconstruction_adj H h'⟩

/-- Turn a genuine graph isomorphism into an isomorphism of the actual
first-order graph structures. -/
def graphFOEquiv {V W : Type*} (H : SimpleGraph V) (J : SimpleGraph W)
    (e : V ≃ W) (he : ∀ x y, H.Adj x y ↔ J.Adj (e x) (e y)) :
    @Language.Equiv Language.graph V W H.structure J.structure := by
  let _ : Language.graph.Structure V := H.structure
  let _ : Language.graph.Structure W := J.structure
  refine {toEquiv := e,map_fun' := fun f => Empty.elim f,map_rel' := ?_}
  intro n R a
  cases R
  exact (he (a 0) (a 1)).symm

/-- The complete model classification in the actual first-order
language, not just an auxiliary graph predicate. Every model of the
fixed-q complete limit theory is isomorphic to precisely the indicated
kind of nonempty union of infinite-direction finitary products; the
converse holds for every such union. -/
theorem fixed_q_model_classification (q : ℕ) [Fact (1<q)] (M : Type u)
    [S : Language.graph.Structure M] :
    M ⊨ limitTheory (ZMod q) ↔
      ∃ F : Frame.{u,u}, Nonempty F.C ∧ (∀ c, (F.allowed c).Infinite) ∧
        Nonempty (@Language.Equiv Language.graph M (Vertex (ZMod q) F) S
          (hammingGraph (ZMod q) F).structure) := by
  constructor
  · intro hM
    let _ : M ⊨ limitTheory (ZMod q) := hM
    let C := Vertex (ZMod q) standardInfiniteFrame
    let J := hammingGraph (ZMod q) standardInfiniteFrame
    let _ : Language.graph.Structure C := J.structure
    have hC : Nonempty C := ⟨⟨(),0,by simp⟩⟩
    let _ : Nonempty C := hC
    have hCnon : C ⊨ Language.graph.nonemptyTheory := model_nonempty _
    have hnon : Nonempty M := (model_nonemptyTheory_iff Language.graph).mp
      ⟨fun φ hφ => hM.realize_of_mem φ (hCnon.realize_of_mem φ hφ)⟩
    let _ : Nonempty M := hnon
    have hCgraph : C ⊨ Theory.simpleGraph := @simpleGraph_model C J
    have hMgraph : M ⊨ Theory.simpleGraph :=
      ⟨fun φ hφ => hM.realize_of_mem φ (hCgraph.realize_of_mem φ hφ)⟩
    let _ : M ⊨ Theory.simpleGraph := hMgraph
    let H := simpleGraphOfStructure M
    have hHS : H.structure=S := structure_simpleGraphOfStructure
    let _ : C ⊨ limitTheory (ZMod q) := ⟨fun _ hφ => hφ⟩
    have hSame : SameTheory H J := by
      intro φ
      rw [hHS]
      exact ((limitTheory_complete (ZMod q)).realize_sentence_iff φ M).trans
        ((limitTheory_complete (ZMod q)).realize_sentence_iff φ C).symm
    obtain ⟨F,hInf,e,he⟩ := sameTheory_classification H q hSame
    have hF : Nonempty F.C := Nonempty.map (fun x => (e x).comp) hnon
    refine ⟨F,hF,hInf,?_⟩
    rw [← hHS]
    exact ⟨graphFOEquiv H _ e he⟩
  · rintro ⟨F,hF,hInf,⟨e⟩⟩
    let _ : Nonempty F.C := hF
    let _ : Language.graph.Structure (Vertex (ZMod q) F) := (hammingGraph (ZMod q) F).structure
    have heq := all_infinite_frames_complete_theory (K:=ZMod q) (F:=F) hInf
    refine ⟨fun φ hφ => ?_⟩
    have hφ' : φ ∈ @completeTheory Language.graph _ (hammingGraph (ZMod q) F).structure :=
      heq.symm ▸ hφ
    exact (StrongHomClass.realize_sentence e φ).mpr hφ'

#print axioms fixed_q_model_classification

#print axioms components_are_hamming
#print axioms reconstruction_adj
#print axioms sameTheory_classification

#print axioms localAxioms_of_sameTheory
#print axioms model_local_axioms

#print axioms canonical_local_axioms
#print axioms sat_profileAdjForm

#print axioms canonical_profile_adj

#print axioms canonical_profile_enum
#print axioms canonical_transversal_realized
#print axioms canonical_profile_identifies

#print axioms neighbor_direction_iff
#print axioms neighbor_profile_iff

#print axioms fixed_q_limit
#print axioms fixed_alphabet_sentence_convergence
#print axioms all_infinite_frames_complete_theory
#print axioms limitTheory_complete

#print axioms BF.realize_iff
#print axioms sentence_equiv_of_enough

#print axioms Good.extend

#print axioms Patch.matches_dist
#print axioms Patch.matches_recenter
end
end HammingLimit
