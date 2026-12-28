import WAPFormula

open FirstOrder FirstOrder.Language Set Function
open scoped FirstOrder Classical
namespace HiddenClique
noncomputable section

/-- The actual induced visible substructure on a finite label set. -/
@[instance_reducible] def subVisible (D : Finset ℕ) : V.Structure ↥D where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun r v => @Structure.RelMap V ℕ Hstruct _ r (Subtype.val ∘ v)

def nativeEmb (D : Finset ℕ) (f : Equiv.Perm ℕ) (h : VisiblePres H H f D) : @V.Embedding ↥D ℕ (subVisible D) Hstruct := by
  let _ : V.Structure ↥D := subVisible D
  let e : ↥D ↪ ℕ := ⟨fun x => f x.val,fun x y he => Subtype.ext (f.injective he)⟩
  refine { toEmbedding := e, map_fun' := fun {_} r => Empty.elim r, map_rel' := ?_ }
  intro n r v
  cases r
  · exact (h.U _ (v 0).property).symm
  · exact (h.G _ (v 0).property _ (v 1).property).symm
  · exact (h.S _ (v 0).property _ (v 1).property).symm
  · exact (h.T _ (v 0).property _ (v 1).property).symm

/-- Any actual finite first-order embedding is represented by a
permutation on the natural-number labels, preserving visible relations. -/
theorem nativeEmb_perm (D : Finset ℕ) (e : @V.Embedding ↥D ℕ (subVisible D) Hstruct) :
    ∃ f : Equiv.Perm ℕ, VisiblePres H H f D ∧ ∀ x : ↥D, f x.val=e x := by
  let _ : V.Structure ↥D := subVisible D
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair Subtype.val (e : ↥D→ℕ) Subtype.val_injective e.injective
  refine ⟨f,⟨?_,?_,?_,?_⟩,hf⟩
  · intro x hx y hy
    have he := e.map_rel VRel.graph ![⟨x,hx⟩,⟨y,hy⟩]
    change H.G (e ⟨x,hx⟩) (e ⟨y,hy⟩) ↔ H.G x y at he
    simpa only [←hf] using he.symm
  · intro x hx y hy
    have he := e.map_rel VRel.s ![⟨x,hx⟩,⟨y,hy⟩]
    change H.S (e ⟨x,hx⟩) (e ⟨y,hy⟩) ↔ H.S x y at he
    simpa only [←hf] using he.symm
  · intro x hx y hy
    have he := e.map_rel VRel.t ![⟨x,hx⟩,⟨y,hy⟩]
    change H.T (e ⟨x,hx⟩) (e ⟨y,hy⟩) ↔ H.T x y at he
    simpa only [←hf] using he.symm
  · intro x hx
    have he := e.map_rel VRel.unary ![⟨x,hx⟩]
    change H.U (e ⟨x,hx⟩) ↔ H.U x at he
    simpa only [←hf] using he.symm

theorem nativeAuto_pres (g : ℕ ≃[V] ℕ) : VisiblePres H H g Set.univ := by
  constructor
  · intro x _ y _; exact (g.map_rel VRel.graph ![x,y]).symm
  · intro x _ y _; exact (g.map_rel VRel.s ![x,y]).symm
  · intro x _ y _; exact (g.map_rel VRel.t ![x,y]).symm
  · intro x _; exact (g.map_rel VRel.unary ![x]).symm

/-- The exact author's equivalent hypothesis, now quantifying genuine
native Mathlib first-order finite embeddings and automorphisms. -/
def NativeUniformWeak : Prop := ∃ bound : ℕ → ℕ, ∀ A : Finset ℕ, ∃ (B : Finset ℕ) (hAB : A⊆B),
    B.card≤bound A.card ∧ ∀ e : @V.Embedding ↥B ℕ (subVisible B) Hstruct,
      ∃ g : ℕ ≃[V] ℕ, ∀ x : ↥A, g x.val=e ⟨x.val,hAB x.property⟩

theorem native_uniform_weak : NativeUniformWeak := by
  obtain ⟨b,hb⟩ := uniform_weak
  refine ⟨b,?_⟩
  intro A
  obtain ⟨B,hAB,hcard,hB⟩ := hb A
  refine ⟨B,hAB,hcard,?_⟩
  intro e
  obtain ⟨f,hf,he⟩ := nativeEmb_perm B e
  obtain ⟨g,hg,hge⟩ := hB f hf
  exact ⟨nativeEquiv H H g hg,fun x => (hge x.val x.property).trans (he ⟨x.val,hAB x.property⟩)⟩

def NativeNotCofinal : Prop := ∃ A : Finset ℕ, ∀ B : Finset ℕ, A⊆B →
    ∃ e : @V.Embedding ↥B ℕ (subVisible B) Hstruct,
      ¬∃ g : ℕ ≃[V] ℕ, ∀ x : ↥B, g x.val=e x

theorem native_not_cofinal : NativeNotCofinal := by
  obtain ⟨A,hA⟩ := not_cofinal
  refine ⟨A,?_⟩
  intro B hAB
  obtain ⟨f,hf,hnf⟩ := hA B hAB
  refine ⟨nativeEmb B f hf,?_⟩
  rintro ⟨g,hg⟩
  exact hnf ⟨g.toEquiv,nativeAuto_pres g,fun x hx => hg ⟨x,hx⟩⟩

#print axioms native_uniform_weak
#print axioms native_not_cofinal
end
end HiddenClique
