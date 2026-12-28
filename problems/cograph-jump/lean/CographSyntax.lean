import CographPatterns
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Encoding

open Set Function SimpleGraph FirstOrder FirstOrder.Language
open scoped FirstOrder Classical
namespace CographJump
noncomputable section

/-- Actual native first-order graph language, exactly one binary relation. -/
inductive GRel : ℕ→Type
  | edge : GRel 2

abbrev GL : Language := ⟨fun _ => Empty,GRel⟩

@[instance_reducible] def graphStructure {A : Type} (G : SimpleGraph A) : GL.Structure A where
  funMap := fun {_} f => f.elim
  RelMap := fun r v => match r with | .edge => G.Adj (v 0) (v 1)

instance : Countable GL.Symbols := by
  let f : GL.Symbols → Unit := fun _ => ()
  apply Function.Injective.countable (f:=f)
  intro x y _
  rcases x with ⟨_,h⟩|⟨_,a⟩
  · exact h.elim
  rcases y with ⟨_,h⟩|⟨_,b⟩
  · exact h.elim
  cases a; cases b; rfl

/-- An induced embedding is a genuine embedding in the native language. -/
def nativeEmb {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B) (f : A↪B)
    (h : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) :
    @GL.Embedding A B (graphStructure G) (graphStructure H) := by
  let _ : GL.Structure A := graphStructure G
  let _ : GL.Structure B := graphStructure H
  refine {toEmbedding:=f,map_fun':=fun {_} r => r.elim,map_rel':=?_}
  intro n r v
  cases r
  exact h (v 0) (v 1)

/-- The actual syntax of a Σ-inf-1 formula: countably many disjuncts,
each a finite existential quantifier block followed by a genuine
native quantifier-free bounded formula. -/
abbrev Clause (L : Language.{0,0}) (r : ℕ) :=
  Σ k : ℕ, {φ : L.BoundedFormula (Fin r) k // φ.IsQF}

structure SigmaOne (L : Language.{0,0}) (r : ℕ) where
  clauses : Set (Clause L r)
  countable : clauses.Countable

def SigmaOne.Realize {L : Language.{0,0}} {r : ℕ} {A : Type} [L.Structure A]
    (S : SigmaOne L r) (a : Fin r→A) : Prop :=
  ∃ c∈S.clauses, ∃ b : Fin c.1→A, c.2.val.Realize a b

def SigmaOne.single {L : Language.{0,0}} {r k : ℕ} (φ : L.BoundedFormula (Fin r) k) (h : φ.IsQF) :
    SigmaOne L r := ⟨{⟨k,φ,h⟩},Set.countable_singleton _⟩

theorem SigmaOne.realize_single {L : Language.{0,0}} {r k : ℕ} {A : Type} [L.Structure A]
    (φ : L.BoundedFormula (Fin r) k) (h : φ.IsQF) (a : Fin r→A) :
    (SigmaOne.single φ h).Realize a ↔ ∃ b : Fin k→A, φ.Realize a b := by
  simp [SigmaOne.Realize,SigmaOne.single]

/-- Every native induced embedding preserves Σ-inf-1 formulas. -/
theorem SigmaOne.map {L : Language.{0,0}} {r : ℕ} {A B : Type} [L.Structure A] [L.Structure B]
    (S : SigmaOne L r) (f : A ↪[L] B) (a : Fin r→A) (h : S.Realize a) :
    S.Realize (f ∘ a) := by
  obtain ⟨c,hc,b,hb⟩ := h
  exact ⟨c,hc,f ∘ b,(c.2.property.realize_embedding f).mpr hb⟩

theorem P4Free.of_embed {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
    (hh : P4Free H) (f : A↪B) (hf : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) : P4Free G := by
  intro a b c d hab hac had hbc hbd hcd ab bc cd ac ad bd
  exact hh (f a) (f b) (f c) (f d)
    (fun he => hab (f.injective he)) (fun he => hac (f.injective he)) (fun he => had (f.injective he))
    (fun he => hbc (f.injective he)) (fun he => hbd (f.injective he)) (fun he => hcd (f.injective he))
    ((hf _ _).mpr ab) ((hf _ _).mpr bc) ((hf _ _).mpr cd)
    (fun he => ac ((hf _ _).mp he)) (fun he => ad ((hf _ _).mp he)) (fun he => bd ((hf _ _).mp he))

/-- The finite induced pattern from a finite tuple and any finite tuple
of actual witnesses includes exactly the vertices used. -/
theorem finite_pattern_for {A : Type} {r k : ℕ} (G : SimpleGraph A) (hp : P4Free G)
    (a : Fin r→A) (b : Fin k→A) :
    ∃ T : Pat r, ∃ e : Fin T.n↪A, ∃ b' : Fin k→Fin T.n,
      (∀ x y, G.Adj (e x) (e y) ↔ T.G.Adj x y) ∧ e ∘ T.root=a ∧ e ∘ b'=b := by
  let F := range a ∪ range b
  let _ : Finite ↥F := ((Set.finite_range a).union (Set.finite_range b))
  let e0 : Fin (Nat.card F) ≃ F := (Finite.equivFin F).symm
  let e : Fin (Nat.card F) ↪ A := e0.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let H : SimpleGraph (Fin (Nat.card F)) := G.comap e
  have hf (x y : Fin (Nat.card F)) : G.Adj (e x) (e y) ↔ H.Adj x y := Iff.rfl
  let a' (i : Fin r) := e0.symm ⟨a i,Or.inl (mem_range_self _)⟩
  let b' (i : Fin k) := e0.symm ⟨b i,Or.inr (mem_range_self _)⟩
  refine ⟨⟨Nat.card F,H,hp.of_embed e hf,a'⟩,e,b',hf,?_,?_⟩
  · funext i
    change (e0 (e0.symm ⟨a i,Or.inl (mem_range_self i)⟩)).val=a i
    rw [Equiv.apply_symm_apply]
  · funext i
    change (e0 (e0.symm ⟨b i,Or.inr (mem_range_self i)⟩)).val=b i
    rw [Equiv.apply_symm_apply]

/-- Exact finite-pattern semantics of every genuine Σ-inf-1 graph
formula. The proof uses actual native quantifier-free semantics. -/
theorem sigma_patterns {r : ℕ} (s : SigmaOne GL r) : ∃ S : Set (Pat r),
    ∀ (A : Type) (G : SimpleGraph A), P4Free G → ∀ a : Fin r→A,
      @SigmaOne.Realize GL r A (graphStructure G) s a ↔ ∃ T∈S,T.Realizes G a := by
  let S := {T : Pat r | @SigmaOne.Realize GL r (Fin T.n) (graphStructure T.G) s T.root}
  refine ⟨S,fun A G hg a => ?_⟩
  let _ : GL.Structure A := graphStructure G
  constructor
  · rintro ⟨c,hc,b,hb⟩
    obtain ⟨T,e,b',he,ha,hb'⟩ := finite_pattern_for G hg a b
    let _ : GL.Structure (Fin T.n) := graphStructure T.G
    let f := nativeEmb T.G G e he
    have hq := c.2.property.realize_embedding f (v:=T.root) (xs:=b')
    change c.2.val.Realize (e ∘ T.root) (e ∘ b') ↔ c.2.val.Realize T.root b' at hq
    rw [ha,hb'] at hq
    exact ⟨T,⟨c,hc,b',hq.mp hb⟩,e,he,fun i => congrFun ha i⟩
  · rintro ⟨T,ht,e,he,her⟩
    let _ : GL.Structure (Fin T.n) := graphStructure T.G
    let f := nativeEmb T.G G e he
    have h := s.map f T.root ht
    change s.Realize (e ∘ T.root) at h
    have h' : e ∘ T.root=a := funext her
    rw [h'] at h
    exact h

/-- Because the actual finite rooted graphs are WQO, every source-level
Σ-inf-1 formula is equivalent on cographs to a finite disjunction of
rooted pattern predicates. -/
theorem sigma_finite_patterns {r : ℕ} (s : SigmaOne GL r) : ∃ F : Finset (Pat r),
    ∀ (A : Type) (G : SimpleGraph A), P4Free G → ∀ a : Fin r→A,
      @SigmaOne.Realize GL r A (graphStructure G) s a ↔ ∃ T∈F,T.Realizes G a := by
  obtain ⟨S,hS⟩ := sigma_patterns s
  obtain ⟨F,_,hF⟩ := Pat.finite_basis_realizes S
  exact ⟨F,fun A G h a => (hS A G h a).trans (hF A G a)⟩

#print axioms sigma_finite_patterns
end
end CographJump
