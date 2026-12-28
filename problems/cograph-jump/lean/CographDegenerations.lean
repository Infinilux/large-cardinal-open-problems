import CographDiagrams
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset

open Set Function SimpleGraph FirstOrder FirstOrder.Language
open scoped FirstOrder Classical
namespace CographJump
noncomputable section
namespace Pat
variable {r : ℕ}

/-- All strict degenerations of a template: retain a subset of vertices
and an ordered subset of the surviving root markings. At least one
vertex or one root is discarded. Direct one-step degenerations form a
subfamily, and every member is obtained by repeated direct ones. -/
structure Deg (T : Pat r) where
  vert : Finset (Fin T.n)
  roots : Finset (Fin r)
  good : ∀ i∈roots, T.root i∈vert
  strict : vert.card + roots.card < T.n+r

instance (T : Pat r) : Finite (Deg T) := by
  apply Finite.of_injective (fun d : Deg T => (d.vert,d.roots))
  rintro ⟨V,R,hV,hS⟩ ⟨V',R',hV',hS'⟩ h
  have hv : V=V' := congrArg Prod.fst h
  have hr : R=R' := congrArg Prod.snd h
  subst V'; subst R'; rfl

def Deg.ve {T : Pat r} (d : Deg T) : Fin d.vert.card ≃ d.vert :=
  (d.vert.orderIsoOfFin rfl).toEquiv

def Deg.re {T : Pat r} (d : Deg T) : Fin d.roots.card ↪ Fin r :=
  (d.roots.orderEmbOfFin rfl).toEmbedding

def Deg.embed {T : Pat r} (d : Deg T) : Fin d.vert.card ↪ Fin T.n :=
  d.ve.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

theorem Deg.re_mem {T : Pat r} (d : Deg T) (i : Fin d.roots.card) : d.re i∈d.roots :=
  (d.roots.orderIsoOfFin rfl i).property

def Deg.pat {T : Pat r} (d : Deg T) : Pat d.roots.card :=
  ⟨d.vert.card,T.G.comap d.embed,T.free.of_embed d.embed (fun _ _ => Iff.rfl),
    fun i => d.ve.symm ⟨T.root (d.re i),d.good _ (d.re_mem i)⟩⟩

theorem Deg.root_eq {T : Pat r} (d : Deg T) (i : Fin d.roots.card) : d.embed (d.pat.root i)=T.root (d.re i) := by
  change (d.ve (d.ve.symm ⟨T.root (d.re i),d.good _ (d.re_mem i)⟩)).val=T.root (d.re i)
  rw [Equiv.apply_symm_apply]

theorem Deg.injective_roots {T : Pat r} (d : Deg T) (h : Injective T.root) : Injective d.pat.root := by
  intro i j he
  apply d.re.injective
  apply h
  rw [←d.root_eq i,←d.root_eq j,he]

theorem Deg.realizes {T : Pat r} {A : Type} {G : SimpleGraph A} {a : Fin r→A}
    (d : Deg T) (h : T.Realizes G a) : d.pat.Realizes G (a ∘ d.re) := by
  obtain ⟨e,he,hr⟩ := h
  refine ⟨d.embed.trans e,fun x y => he (d.embed x) (d.embed y),?_⟩
  intro i
  change e (d.embed (d.pat.root i))=a (d.re i)
  rw [d.root_eq,hr]

/-- A template is essential when there is a cograph realizing all strict
degenerations but not the template itself. This uses actual graph
realization, not a syntactic independence surrogate. -/
def Essential (T : Pat r) : Prop :=
  ∃ (A : Type) (G : SimpleGraph A) (a : Fin r→A), P4Free G ∧
    (∀ d : Deg T, d.pat.Realizes G (a ∘ d.re)) ∧ ¬T.Realizes G a

theorem nonessential_iff {T : Pat r} (h : ¬Essential T)
    {A : Type} {G : SimpleGraph A} (hp : P4Free G) (a : Fin r→A) :
    T.Realizes G a ↔ ∀ d : Deg T, d.pat.Realizes G (a ∘ d.re) := by
  refine ⟨fun h' d => d.realizes h',?_⟩
  intro hd
  by_contra hn
  exact h ⟨A,G,a,hp,hd,hn⟩

/-- Explicit finite size bound on a witness of essentiality: the roots
plus the total number of vertices of one witness per degeneration. -/
abbrev WitnessIndex (T : Pat r) := Fin r ⊕ (Σ d : Deg T, Fin d.pat.n)

instance (T : Pat r) : Finite (WitnessIndex T) := by
  let _ : Fintype (Deg T) := Fintype.ofFinite _
  exact inferInstance

def witnessBound (T : Pat r) : ℕ := Nat.card (WitnessIndex T)

theorem realizes_embed {r : ℕ} {T : Pat r} {A B : Type}
    {G : SimpleGraph A} {H : SimpleGraph B} {a : Fin r→A}
    (f : A↪B) (hf : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y)
    (h : T.Realizes G a) : T.Realizes H (f ∘ a) := by
  obtain ⟨e,he,hr⟩ := h
  exact ⟨e.trans f,fun x y => (hf _ _).trans (he x y),fun i => by change f (e (T.root i))=f (a i); rw [hr]⟩

/-- Essentiality has an exhaustive, bounded finite graph test. No
infinite cograph needs to be searched. -/
theorem essential_bounded (T : Pat r) : T.Essential ↔
    ∃ m≤T.witnessBound, ∃ (G : SimpleGraph (Fin m)) (a : Fin r→Fin m), P4Free G ∧
      (∀ d : Deg T, d.pat.Realizes G (a ∘ d.re)) ∧ ¬T.Realizes G a := by
  constructor
  · rintro ⟨A,G,a,hG,hpos,hneg⟩
    let e (d : Deg T) : Fin d.pat.n↪A := (hpos d).choose
    have he (d : Deg T) := (hpos d).choose_spec.1
    have hr (d : Deg T) := (hpos d).choose_spec.2
    let w : WitnessIndex T→A := Sum.elim a (fun p => e p.1 p.2)
    let F := range w
    let _ : Finite F := Set.finite_range w
    let m := Nat.card F
    let e0 : Fin m ≃ F := (Finite.equivFin F).symm
    let f : Fin m↪A := e0.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    let G' := G.comap f
    have hf (x y : Fin m) : G.Adj (f x) (f y) ↔ G'.Adj x y := Iff.rfl
    let a' (i : Fin r) : Fin m := e0.symm ⟨a i,⟨Sum.inl i,rfl⟩⟩
    let e' (d : Deg T) : Fin d.pat.n↪Fin m := {
      toFun := fun x => e0.symm ⟨e d x,⟨Sum.inr ⟨d,x⟩,rfl⟩⟩
      inj' := fun x y h => by apply (e d).injective; simpa using congrArg (fun z => (e0 z).val) h }
    have hfa (i : Fin r) : f (a' i)=a i := by
      change (e0 (e0.symm ⟨a i,⟨Sum.inl i,rfl⟩⟩)).val=a i
      rw [Equiv.apply_symm_apply]
    have hfe (d : Deg T) (x : Fin d.pat.n) : f (e' d x)=e d x := by
      change (e0 (e0.symm ⟨e d x,⟨Sum.inr ⟨d,x⟩,rfl⟩⟩)).val=e d x
      rw [Equiv.apply_symm_apply]
    refine ⟨m,Finite.card_range_le w,G',a',hG.of_embed f hf,?_,?_⟩
    · intro d
      refine ⟨e' d,?_,?_⟩
      · intro x y
        rw [←hf,hfe,hfe]
        exact he d x y
      · intro i
        apply f.injective
        rw [hfe]
        change e d (d.pat.root i)=f (a' (d.re i))
        rw [hfa]
        exact hr d i
    · intro ht
      have hh := realizes_embed f hf ht
      have h' : f ∘ a'=a := funext hfa
      rw [h'] at hh
      exact hneg hh
  · rintro ⟨m,hm,G,a,hG,hpos,hneg⟩
    exact ⟨Fin m,G,a,hG,hpos,hneg⟩

#print axioms essential_bounded
#print axioms nonessential_iff
end Pat
end
end CographJump
