import CographColored
import Mathlib.Data.Fintype.Pi

open Set Function SimpleGraph
open scoped Classical
namespace CographJump
noncomputable section

/-- Finite induced rooted pattern. Repeated roots are allowed; this
records exactly the equality patterns of arbitrary free variables. -/
structure Pat (r : ℕ) where
  n : ℕ
  G : SimpleGraph (Fin n)
  free : P4Free G
  root : Fin r→Fin n

namespace Pat
variable {r : ℕ}

def Realizes {A : Type} (T : Pat r) (G : SimpleGraph A) (a : Fin r→A) : Prop :=
  ∃ e : Fin T.n ↪ A, (∀ x y, G.Adj (e x) (e y) ↔ T.G.Adj x y) ∧ ∀ i, e (T.root i)=a i

def Sub (T U : Pat r) : Prop := T.Realizes U.G U.root

theorem realizes_comp {A : Type} {G : SimpleGraph A} {a : Fin r→A} {T U : Pat r}
    (h : T.Sub U) (h' : U.Realizes G a) : T.Realizes G a := by
  obtain ⟨e,he,her⟩ := h
  obtain ⟨f,hf,hfr⟩ := h'
  exact ⟨e.trans f,fun x y => (hf _ _).trans (he x y),fun i => by change f (e (T.root i))=a i; rw [her,hfr]⟩

theorem sub_refl (T : Pat r) : T.Sub T := ⟨Function.Embedding.refl _,fun _ _ => Iff.rfl,fun _ => rfl⟩

instance : IsPreorder (Pat r) Sub where
  refl := sub_refl
  trans _ _ _ := realizes_comp

/-- The finite color vector encodes all root occurrences, not just an
unordered root set. -/
def color (T : Pat r) (v : Fin T.n) : Fin r→Bool := fun i => decide (T.root i=v)

theorem root_color {T U : Pat r} (e : Fin T.n ↪ Fin U.n)
    (h : ∀ x, U.color (e x)=T.color x) (i : Fin r) : e (T.root i)=U.root i := by
  have he := congrFun (h (T.root i)) i
  simpa [color,eq_comm] using he

theorem empty_sub (T U : Pat r) (h : T.n=0) : T.Sub U := by
  have hE : IsEmpty (Fin T.n) := by rw [h]; infer_instance
  let e : Fin T.n ↪ Fin U.n := ⟨isEmptyElim,fun x _ _ => isEmptyElim x⟩
  exact ⟨e,fun x _ => isEmptyElim x,fun i => isEmptyElim (T.root i)⟩

/-- WQO of all rooted finite cographs under genuine induced embeddings,
with a root tuple of any fixed length. This includes empty patterns. -/
theorem rooted_wqo (r : ℕ) : WellQuasiOrdered (@Sub r) := by
  intro T
  by_cases h0 : ∃ i, (T i).n=0
  · obtain ⟨i,hi⟩ := h0
    exact ⟨i,i+1,Nat.lt_succ_self _,empty_sub _ _ hi⟩
  · have hn (i : ℕ) : Nonempty (Fin (T i).n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (fun h => h0 ⟨i,h⟩))
    let S (i : ℕ) := @CT.representation (Fin r→Bool) (Fin (T i).n) inferInstance (hn i) (T i).G (T i).free (T i).color
    let t (i : ℕ) := (S i).choose
    let e (i : ℕ) : (t i).V ≃ Fin (T i).n := (S i).choose_spec.choose
    have ha (i : ℕ) : ∀ x y, (T i).G.Adj (e i x) (e i y) ↔ (t i).graph.Adj x y :=
      (S i).choose_spec.choose_spec.1
    have hc (i : ℕ) : ∀ x, (T i).color (e i x)=(t i).color x :=
      (S i).choose_spec.choose_spec.2
    obtain ⟨i,j,hij,h⟩ := CT.tree_wqo t
    obtain ⟨f⟩ := CT.emb_color h
    let g := (e i).symm.toEmbedding.trans (f.f.trans (e j).toEmbedding)
    refine ⟨i,j,hij,g,?_,?_⟩
    · intro x y
      change (T j).G.Adj (e j (f.f ((e i).symm x))) (e j (f.f ((e i).symm y))) ↔ (T i).G.Adj x y
      rw [ha,f.adj,←ha,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    · apply root_color g
      intro x
      change (T j).color (e j (f.f ((e i).symm x)))=(T i).color x
      rw [hc,f.col,←hc,Equiv.apply_symm_apply]

/-- Every set of finite rooted cographs has a finite subset generating
the same upward closure. Actual WQO, not an assumed finite-basis axiom. -/
theorem finite_basis (S : Set (Pat r)) : ∃ F : Finset (Pat r), (↑F : Set (Pat r))⊆S ∧
    ∀ t∈S, ∃ u∈F, u.Sub t := by
  by_contra! h
  let State := {F : Finset (Pat r) // (↑F : Set (Pat r))⊆S}
  let next (F : State) : Pat r := (h F.val F.property).choose
  have hn (F : State) : next F∈S ∧ ∀ u∈F.val, ¬u.Sub (next F) :=
    (h F.val F.property).choose_spec
  let step (F : State) : State := ⟨insert (next F) F.val,by
    intro x hx; rcases Finset.mem_insert.mp hx with h'|h'
    · rw [h']; exact (hn F).1
    · exact F.property h'⟩
  let stage : ℕ→State := Nat.rec ⟨∅,by simp⟩ (fun _ F => step F)
  have hmono {i j : ℕ} (hij : i≤j) : (stage i).val⊆(stage j).val := by
    induction hij with
    | refl => exact Finset.Subset.refl _
    | step h ih => exact ih.trans (Finset.subset_insert _ _)
  have hmem (i : ℕ) : next (stage i)∈(stage (i+1)).val := Finset.mem_insert_self _ _
  obtain ⟨i,j,hij,hsub⟩ := rooted_wqo r (fun i => next (stage i))
  exact (hn (stage j)).2 _ (hmono (Nat.succ_le_of_lt hij) (hmem i)) hsub

/-- Finite basis elimination works in arbitrary graphs, so in particular
uniformly across all P4-free countable graphs. -/
theorem finite_basis_realizes (S : Set (Pat r)) : ∃ F : Finset (Pat r), (↑F : Set (Pat r))⊆S ∧
    ∀ (A : Type) (G : SimpleGraph A) (a : Fin r→A),
    (∃ t∈S, t.Realizes G a) ↔ ∃ u∈F, u.Realizes G a := by
  obtain ⟨F,hF,hcover⟩ := finite_basis S
  refine ⟨F,hF,fun A G a => ?_⟩
  constructor
  · rintro ⟨t,ht,hreal⟩
    obtain ⟨u,hu,hs⟩ := hcover t ht
    exact ⟨u,hu,realizes_comp hs hreal⟩
  · rintro ⟨u,hu,hreal⟩
    exact ⟨u,hF hu,hreal⟩

/-- The finite pattern type is countable: its vertex count, finite
Boolean adjacency matrix, and finite tuple determine it. -/
theorem countable (r : ℕ) : Countable (Pat r) := by
  let f (T : Pat r) : Σ n : ℕ, ((Fin n×Fin n)→Bool) × (Fin r→Fin n) :=
    ⟨T.n,(fun xy => decide (T.G.Adj xy.1 xy.2)),T.root⟩
  apply Function.Injective.countable (f:=f)
  rintro ⟨n,G,hG,a⟩ ⟨m,H,hH,b⟩ h
  have hn : n=m := congrArg Sigma.fst h
  subst m
  have hh := (Sigma.mk.inj_iff.mp h).2
  have hp : ((fun xy : Fin n×Fin n => decide (G.Adj xy.1 xy.2)),a) =
    ((fun xy : Fin n×Fin n => decide (H.Adj xy.1 xy.2)),b) := eq_of_heq hh
  have he : G=H := by
    ext x y
    simpa using Bool.eq_iff_iff.mp (congrFun (congrArg Prod.fst hp) (x,y))
  have ha : a=b := congrArg Prod.snd hp
  subst H; subst b; rfl

#print axioms rooted_wqo
#print axioms finite_basis_realizes
#print axioms countable
end Pat
end
end CographJump
