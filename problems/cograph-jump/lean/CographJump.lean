import CographDegenerations

open Set Function SimpleGraph FirstOrder FirstOrder.Language
open scoped FirstOrder Classical
namespace CographJump
noncomputable section

/-- The reduced, canonical family: only essential templates with
distinct marked roots and some unmarked vertex are given new predicates.
The predicate is NON-embeddability of the rooted template. -/
inductive JRel : ℕ→Type
  | edge : JRel 2
  | nonembed {r : ℕ} (T : Pat r) (hi : Injective T.root) (hn : ¬Surjective T.root) (he : T.Essential) : JRel r

abbrev JL : Language := ⟨fun _ => Empty,JRel⟩

@[instance_reducible] def jumpStructure {A : Type} (G : SimpleGraph A) : JL.Structure A where
  funMap := fun {_} f => f.elim
  RelMap := fun r v => match r with
    | .edge => G.Adj (v 0) (v 1)
    | .nonembed T _ _ _ => ¬T.Realizes G v

/-- Every added atom is uniformly Π-inf-1 in the original language. -/
theorem added_pi1 {A : Type} {r : ℕ} (G : SimpleGraph A) (T : Pat r)
    (hi : Injective T.root) (hn : ¬Surjective T.root) (he : T.Essential) (a : Fin r→A) :
    @Structure.RelMap JL A (jumpStructure G) r (.nonembed T hi hn he) a ↔
      ¬ @SigmaOne.Realize GL r A (graphStructure G) (patternSigma T) a :=
  not_congr (patternSigma_real T G a).symm

def eqJ {r : ℕ} (x y : Fin r) : JL.Formula (Fin r) := Term.equal (Term.var x) (Term.var y)

theorem eqJ_qf {r : ℕ} (x y : Fin r) : (eqJ x y).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

def edgeJ {r : ℕ} (x y : Fin r) : JL.Formula (Fin r) := Relations.formula JRel.edge ![Term.var x,Term.var y]

theorem edgeJ_qf {r : ℕ} (x y : Fin r) : (edgeJ x y).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem literal_formula_real {L : Language.{0,0}} {r : ℕ} {A : Type} [L.Structure A]
    (p : Prop) (φ : L.Formula (Fin r)) (a : Fin r→A) :
    (if p then φ else φ.not).Realize a ↔ (φ.Realize a ↔ p) := by
  exact literal_real p φ a default

theorem qf_formula_iInf {L : Language.{0,0}} {r : ℕ} {D : Type} [Finite D]
    (f : D→L.Formula (Fin r)) (h : ∀ i,(f i).IsQF) : (Formula.iInf f).IsQF := qf_iInf f h

theorem qf_relabel {L : Language.{0,0}} {r s : ℕ} (φ : L.Formula (Fin s)) (f : Fin s→Fin r)
    (h : φ.IsQF) : (φ.relabel f).IsQF := h.relabel (n:=0) (Sum.inl ∘ f)

/-- For an all-root template, its realization is quantifier-free: check
the exact equality and adjacency pattern of the free tuple. -/
def allRootF {r : ℕ} (T : Pat r) : JL.Formula (Fin r) :=
  (Formula.iInf fun ij : Fin r×Fin r =>
    if T.root ij.1=T.root ij.2 then eqJ ij.1 ij.2 else (eqJ ij.1 ij.2).not) ⊓
  (Formula.iInf fun ij : Fin r×Fin r =>
    if T.G.Adj (T.root ij.1) (T.root ij.2) then edgeJ ij.1 ij.2 else (edgeJ ij.1 ij.2).not)

theorem allRootF_qf {r : ℕ} (T : Pat r) : (allRootF T).IsQF := by
  unfold allRootF
  apply BoundedFormula.IsQF.inf
  · apply qf_formula_iInf
    intro ij
    by_cases h : T.root ij.1=T.root ij.2 <;> simp [h,eqJ_qf,(eqJ_qf _ _).not]
  · exact qf_formula_iInf _ (fun ij : Fin r×Fin r => qf_literal _ _ (edgeJ_qf ij.1 ij.2))

theorem allRootF_pattern {r : ℕ} {A : Type} (T : Pat r) (G : SimpleGraph A)
    (a : Fin r→A) :
    @Formula.Realize JL A (jumpStructure G) (Fin r) (allRootF T) a ↔
      (∀ i j, a i=a j ↔ T.root i=T.root j) ∧
      (∀ i j, G.Adj (a i) (a j) ↔ T.G.Adj (T.root i) (T.root j)) := by
  let _ : JL.Structure A := jumpStructure G
  change (allRootF T).Realize a ↔ _
  simp only [allRootF,Formula.realize_inf,Formula.realize_iInf,Prod.forall]
  apply and_congr
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    by_cases h : T.root i=T.root j <;> simp [h,eqJ]
  · exact forall_congr' (fun i => forall_congr' (fun j => literal_formula_real _ (edgeJ i j) a))

theorem allRootF_real {r : ℕ} {A : Type} (T : Pat r) (hT : Surjective T.root)
    (G : SimpleGraph A) (a : Fin r→A) :
    @Formula.Realize JL A (jumpStructure G) (Fin r) (allRootF T) a ↔ T.Realizes G a := by
  rw [allRootF_pattern]
  constructor
  · rintro ⟨he,ha⟩
    let v := surjInv hT
    have hv (x : Fin T.n) : T.root (v x)=x := rightInverse_surjInv hT x
    let f : Fin T.n↪A := ⟨a ∘ v,fun x y h => by
      have hh := (he (v x) (v y)).mp h
      simpa only [hv x,hv y] using hh⟩
    refine ⟨f,?_,?_⟩
    · intro x y
      change G.Adj (a (v x)) (a (v y)) ↔ T.G.Adj x y
      simpa only [hv x,hv y] using ha (v x) (v y)
    · intro i
      exact (he _ _).mpr (hv (T.root i))
  · rintro ⟨e,he,hr⟩
    exact ⟨fun i j => by rw [←hr i,←hr j]; exact e.injective.eq_iff,
      fun i j => by rw [←hr i,←hr j]; exact he _ _⟩

def omitF {r : ℕ} (T : Pat r) (hi : Injective T.root) (hn : ¬Surjective T.root) (he : T.Essential) :
    JL.Formula (Fin r) := (Relations.formula (JRel.nonembed T hi hn he) Term.var).not

theorem omitF_qf {r : ℕ} (T : Pat r) (hi : Injective T.root) (hn : ¬Surjective T.root) (he : T.Essential) :
    (omitF T hi hn he).IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF.not

theorem omitF_real {r : ℕ} {A : Type} (T : Pat r) (hi : Injective T.root)
    (hn : ¬Surjective T.root) (he : T.Essential) (G : SimpleGraph A) (a : Fin r→A) :
    @Formula.Realize JL A (jumpStructure G) (Fin r) (omitF T hi hn he) a ↔ T.Realizes G a := by
  let _ : JL.Structure A := jumpStructure G
  change (omitF T hi hn he).Realize a ↔ _
  simp only [omitF,Formula.realize_not,Formula.realize_rel,Term.realize_var]
  change (¬¬T.Realizes G a) ↔ _
  exact not_not

/-- Eliminate each distinct-root template by induction on the sum of its
vertex and root counts, using only the named essential templates. -/
theorem eliminate_distinct_aux (n : ℕ) :
    ∀ (r : ℕ) (T : Pat r), T.n+r≤n → Injective T.root →
      ∃ φ : JL.Formula (Fin r), φ.IsQF ∧
        ∀ (A : Type) (G : SimpleGraph A), P4Free G → ∀ a : Fin r→A,
          @Formula.Realize JL A (jumpStructure G) (Fin r) φ a ↔ T.Realizes G a := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r T hn hi
    by_cases hs : Surjective T.root
    · exact ⟨allRootF T,allRootF_qf T,fun A G _ a => allRootF_real T hs G a⟩
    by_cases he : T.Essential
    · exact ⟨omitF T hi hs he,omitF_qf T hi hs he,fun A G _ a => omitF_real T hi hs he G a⟩
    · have hd (d : T.Deg) := ih (d.pat.n+d.roots.card) (lt_of_lt_of_le d.strict hn)
        d.roots.card d.pat le_rfl (d.injective_roots hi)
      let f (d : T.Deg) : JL.Formula (Fin d.roots.card) := (hd d).choose
      have hq (d : T.Deg) := (hd d).choose_spec.1
      have hf (d : T.Deg) := (hd d).choose_spec.2
      let φ : JL.Formula (Fin r) := Formula.iInf (fun d : T.Deg => (f d).relabel d.re)
      refine ⟨φ,qf_formula_iInf _ (fun d => qf_relabel _ _ (hq d)),fun A G hg a => ?_⟩
      let _ : JL.Structure A := jumpStructure G
      change φ.Realize a ↔ _
      simp only [φ,Formula.realize_iInf,Formula.realize_relabel]
      exact (forall_congr' fun d => hf d A G hg (a ∘ d.re)).trans (Pat.nonessential_iff he hg a).symm

theorem eliminate_distinct {r : ℕ} (T : Pat r) (hi : Injective T.root) :
    ∃ φ : JL.Formula (Fin r), φ.IsQF ∧
      ∀ (A : Type) (G : SimpleGraph A), P4Free G → ∀ a : Fin r→A,
        @Formula.Realize JL A (jumpStructure G) (Fin r) φ a ↔ T.Realizes G a :=
  eliminate_distinct_aux (T.n+r) r T le_rfl hi

/-- Factor a possibly repeated root tuple through its distinct values.
The repeated coordinates are handled by explicit equality atoms. -/
theorem eliminate_pattern {r : ℕ} (T : Pat r) :
    ∃ φ : JL.Formula (Fin r), φ.IsQF ∧
      ∀ (A : Type) (G : SimpleGraph A), P4Free G → ∀ a : Fin r→A,
        @Formula.Realize JL A (jumpStructure G) (Fin r) φ a ↔ T.Realizes G a := by
  let R := range T.root
  let _ : Finite R := Set.finite_range T.root
  let k := Nat.card R
  let e : Fin k ≃ R := (Finite.equivFin R).symm
  let u (j : Fin k) : Fin T.n := (e j).val
  have hu : Injective u := Subtype.val_injective.comp e.injective
  let τ (j : Fin k) : Fin r := (e j).property.choose
  have hτ (j : Fin k) : T.root (τ j)=u j := (e j).property.choose_spec
  let σ (i : Fin r) : Fin k := e.symm ⟨T.root i,mem_range_self i⟩
  have hσ (i : Fin r) : u (σ i)=T.root i := by
    change (e (e.symm ⟨T.root i,mem_range_self i⟩)).val=T.root i
    rw [Equiv.apply_symm_apply]
  let U : Pat k := ⟨T.n,T.G,T.free,u⟩
  obtain ⟨ψ,hψ,hψr⟩ := eliminate_distinct U hu
  let η : JL.Formula (Fin r) := Formula.iInf (fun i : Fin r => eqJ i (τ (σ i)))
  refine ⟨η ⊓ ψ.relabel τ,(qf_formula_iInf _ (fun _ => eqJ_qf _ _)).inf (qf_relabel ψ τ hψ),fun A G hg a => ?_⟩
  let _ : JL.Structure A := jumpStructure G
  change (η ⊓ ψ.relabel τ).Realize a ↔ _
  simp only [Formula.realize_inf,Formula.realize_relabel,η,Formula.realize_iInf,eqJ,Formula.realize_equal,Term.realize_var]
  rw [hψr A G hg (a ∘ τ)]
  constructor
  · rintro ⟨ha,e',he',hr⟩
    refine ⟨e',he',fun i => ?_⟩
    have h := hr (σ i)
    change e' (u (σ i))=a (τ (σ i)) at h
    rw [hσ] at h
    exact h.trans (ha i).symm
  · rintro ⟨e',he',hr⟩
    refine ⟨fun i => ?_,e',he',fun j => ?_⟩
    · rw [←hr i,←hr (τ (σ i)),hτ,hσ]
    · change e' (u j)=a (τ j)
      rw [←hτ,hr]

/-- The jump of the source class: every Π-inf-1 relation (the negation
of a genuine Σ-inf-1 formula) becomes a quantifier-free formula in
the reduced canonical expansion. In particular it becomes Σ-inf-1. -/
theorem jump_quantifier_free {r : ℕ} (s : SigmaOne GL r) :
    ∃ φ : JL.Formula (Fin r), φ.IsQF ∧ ∀ (A : Type) (G : SimpleGraph A), P4Free G →
      ∀ a : Fin r→A,
      @Formula.Realize JL A (jumpStructure G) (Fin r) φ a ↔
        ¬ @SigmaOne.Realize GL r A (graphStructure G) s a := by
  obtain ⟨F,hF⟩ := sigma_finite_patterns s
  let f (T : F) : JL.Formula (Fin r) := (eliminate_pattern T.val).choose
  have hq (T : F) := (eliminate_pattern T.val).choose_spec.1
  have hf (T : F) := (eliminate_pattern T.val).choose_spec.2
  let φ : JL.Formula (Fin r) := Formula.iInf (fun T : F => (f T).not)
  refine ⟨φ,qf_formula_iInf _ (fun T => (hq T).not),fun A G hg a => ?_⟩
  let _ : JL.Structure A := jumpStructure G
  change φ.Realize a ↔ _
  simp only [φ,Formula.realize_iInf,Formula.realize_not,hF A G hg a]
  constructor
  · intro h h'
    obtain ⟨T,hT,hr⟩ := h'
    exact h ⟨T,hT⟩ ((hf ⟨T,hT⟩ A G hg a).mpr hr)
  · intro h T h'
    exact h ⟨T.val,T.property,(hf T A G hg a).mp h'⟩

theorem jump_sigma_one {r : ℕ} (s : SigmaOne GL r) : ∃ q : SigmaOne JL r,
    ∀ (A : Type) (G : SimpleGraph A), P4Free G → ∀ a : Fin r→A,
      @SigmaOne.Realize JL r A (jumpStructure G) q a ↔
        ¬ @SigmaOne.Realize GL r A (graphStructure G) s a := by
  obtain ⟨φ,hφ,hr⟩ := jump_quantifier_free s
  refine ⟨SigmaOne.single φ hφ,fun A G hg a => ?_⟩
  let _ : JL.Structure A := jumpStructure G
  change (SigmaOne.single φ hφ).Realize a ↔ _
  rw [SigmaOne.realize_single,←hr A G hg a]
  exact ⟨fun ⟨b,hb⟩ => by have he : b=default := Subsingleton.elim _ _; subst b; exact hb,
    fun h => ⟨default,h⟩⟩

#print axioms added_pi1
#print axioms jump_sigma_one
#print axioms jump_quantifier_free
end
end CographJump
