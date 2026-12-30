import CographSyntax

open Set Function SimpleGraph FirstOrder FirstOrder.Language
open scoped FirstOrder Classical
namespace CographJump
noncomputable section

/-- Finite native conjunctions of quantifier-free formulas are
quantifier-free. -/
theorem qf_iInf {L : Language.{0,0}} {r k : ℕ} {D : Type} [Finite D]
    (f : D→L.BoundedFormula (Fin r) k) (h : ∀ i,(f i).IsQF) :
    (BoundedFormula.iInf f).IsQF := by
  have hf (l : List D) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons a l ih => exact (h a).inf ih
  exact hf ((@Finset.univ D (Fintype.ofFinite D)).toList)

def eqF {L : Language.{0,0}} {r k : ℕ} (x y : Fin r⊕Fin k) : L.BoundedFormula (Fin r) k :=
  (Term.var x).bdEqual (Term.var y)

theorem eqF_qf {L : Language.{0,0}} {r k : ℕ} (x y : Fin r⊕Fin k) :
    (eqF (L:=L) x y).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

def edgeF {r k : ℕ} (x y : Fin r⊕Fin k) : GL.BoundedFormula (Fin r) k :=
  Relations.boundedFormula GRel.edge ![Term.var x,Term.var y]

theorem edgeF_qf {r k : ℕ} (x y : Fin r⊕Fin k) : (edgeF x y).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem qf_literal {L : Language.{0,0}} {r k : ℕ} (p : Prop)
    (φ : L.BoundedFormula (Fin r) k) (h : φ.IsQF) : (if p then φ else φ.not).IsQF := by
  by_cases hp : p <;> simp [hp,h,h.not]

theorem literal_real {L : Language.{0,0}} {r k : ℕ} {A : Type} [L.Structure A]
    (p : Prop) (φ : L.BoundedFormula (Fin r) k) (a : Fin r→A) (b : Fin k→A) :
    (if p then φ else φ.not).Realize a b ↔ (φ.Realize a b ↔ p) := by
  by_cases hp : p <;> simp [hp,BoundedFormula.realize_not]

/-- The complete finite rooted atomic diagram: pairwise distinct
witnesses, all positive and negative edges, and root equalities. -/
def patternF {r : ℕ} (T : Pat r) : GL.BoundedFormula (Fin r) T.n :=
  (BoundedFormula.iInf fun xy : Fin T.n × Fin T.n =>
    if xy.1=xy.2 then ⊤ else (eqF (.inr xy.1) (.inr xy.2)).not) ⊓
  (BoundedFormula.iInf fun xy : Fin T.n × Fin T.n =>
    if T.G.Adj xy.1 xy.2 then edgeF (.inr xy.1) (.inr xy.2) else (edgeF (.inr xy.1) (.inr xy.2)).not) ⊓
  (BoundedFormula.iInf fun i : Fin r => eqF (.inr (T.root i)) (.inl i))

theorem patternF_qf {r : ℕ} (T : Pat r) : (patternF T).IsQF := by
  apply BoundedFormula.IsQF.inf
  · apply BoundedFormula.IsQF.inf
    · apply qf_iInf
      intro xy
      by_cases h : xy.1=xy.2 <;> simp [h,BoundedFormula.IsQF.top,(eqF_qf _ _).not]
    · exact qf_iInf _ (fun xy => qf_literal _ _ (edgeF_qf (.inr xy.1) (.inr xy.2)))
  · exact qf_iInf _ (fun _ => eqF_qf _ _)

theorem patternF_real {r : ℕ} {A : Type} (T : Pat r) (G : SimpleGraph A) (a : Fin r→A)
    (b : Fin T.n→A) :
    @BoundedFormula.Realize GL A (graphStructure G) (Fin r) T.n (patternF T) a b ↔
      Injective b ∧ (∀ x y, G.Adj (b x) (b y) ↔ T.G.Adj x y) ∧ ∀ i, b (T.root i)=a i := by
  let _ : GL.Structure A := graphStructure G
  change (patternF T).Realize a b ↔ _
  simp only [patternF,BoundedFormula.realize_inf,BoundedFormula.realize_iInf,Prod.forall]
  have hi : (∀ x y : Fin T.n, (if x=y then (⊤ : GL.BoundedFormula (Fin r) T.n) else
      (eqF (.inr x) (.inr y)).not).Realize a b) ↔ Injective b := by
    constructor
    · intro h x y he
      by_contra hn
      have hh := h x y
      simp [hn,eqF,BoundedFormula.realize_not,BoundedFormula.realize_bdEqual,Term.realize_var,he] at hh
    · intro h x y
      by_cases he : x=y
      · simp [he]
      · simp [he,eqF,BoundedFormula.realize_not,BoundedFormula.realize_bdEqual,Term.realize_var]; exact fun h' => he (h h')
  rw [hi]
  simp only [literal_real,eqF,edgeF,BoundedFormula.realize_bdEqual,BoundedFormula.realize_rel,Term.realize_var,
    Sum.elim_inr,Sum.elim_inl]
  -- The native relational atom is the graph adjacency by definition.
  change (Injective b ∧ (∀ x y, G.Adj (b x) (b y) ↔ T.G.Adj x y)) ∧ (∀ i, b (T.root i)=a i) ↔ _
  tauto

/-- Each rooted pattern is a genuine Σ-inf-1 formula consisting of a
single finite existential diagram. Its complement is genuine Π-inf-1. -/
def patternSigma {r : ℕ} (T : Pat r) : SigmaOne GL r := SigmaOne.single (patternF T) (patternF_qf T)

theorem patternSigma_real {r : ℕ} {A : Type} (T : Pat r) (G : SimpleGraph A) (a : Fin r→A) :
    @SigmaOne.Realize GL r A (graphStructure G) (patternSigma T) a ↔ T.Realizes G a := by
  let _ : GL.Structure A := graphStructure G
  change (patternSigma T).Realize a ↔ _
  rw [patternSigma,SigmaOne.realize_single]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨hi,he,hr⟩ := (patternF_real T G a b).mp hb
    exact ⟨⟨b,hi⟩,he,hr⟩
  · rintro ⟨e,he,hr⟩
    exact ⟨e,(patternF_real T G a e).mpr ⟨e.injective,he,hr⟩⟩

#print axioms patternSigma_real
end
end CographJump
