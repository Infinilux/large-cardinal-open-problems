import KimRankFormula
import Mathlib.ModelTheory.Complexity
import Mathlib.Data.Fintype.Sum
import Mathlib.ModelTheory.Ultraproducts

namespace KimStableLeastElement
open FirstOrder KimTreeInstability
open Filter
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {L : Language} {I : Type} [L.Structure I]

def QFSame {A : Type} (s t : A → I) : Prop :=
  ∀ φ : L.Formula A, φ.IsQF → (φ.Realize s ↔ φ.Realize t)

theorem qfSymm {A : Type} {s t : A → I} (h : QFSame (L := L) s t) : QFSame (L := L) t s :=
  fun φ hφ => (h φ hφ).symm

theorem qfTrans {A : Type} {s t v : A → I}
    (h : QFSame (L := L) s t) (h' : QFSame (L := L) t v) : QFSame (L := L) s v :=
  fun φ hφ => (h φ hφ).trans (h' φ hφ)

theorem qfPrecomp {A B : Type} {a b : A → I} (h : QFSame (L := L) a b)
    (g : B → A) : QFSame (L := L) (a ∘ g) (b ∘ g) := by
  intro φ hφ
  have hr : (φ.relabel g).IsQF := hφ.relabel (Sum.inl ∘ g)
  simpa only [Language.Formula.realize_relabel] using h (φ.relabel g) hr

theorem qfEmbedding {A : Type} (f : I ↪[L] I) (a : A → I) : QFSame (L := L) a (f ∘ a) := by
  intro φ hφ
  have h := hφ.realize_embedding f (v := a) (xs := (default : Fin 0 → I))
  unfold Language.Formula.Realize
  rw [Unique.eq_default (f ∘ (default : Fin 0 → I))] at h
  exact h.symm

variable {L0 : Language} {M : Type} [L0.Structure M]

/-- Actual generalized indiscernibility with arbitrary finite variable types,
equivalent to the usual finite enumeration convention. -/
def Indiscernible {d : ℕ} (a : I → Fin d → M) : Prop :=
  ∀ (A : Type) [Finite A] (s t : A → I), QFSame (L := L) s t →
    ∀ ψ : L0.Formula (A × Fin d),
      ψ.Realize (fun z => a (s z.1) z.2) ↔ ψ.Realize (fun z => a (t z.1) z.2)

/-- The exact parts of source cofinality needed in the proof: the image of
an index embedding is disjoint from the finite parameter set, qf types
there remain equal over those parameters, and every X-singleton tuple
type occurs in the image intersected with X. The source's full finite
type-equivalence in its last bullet implies this last requirement. -/
def CofinalCore {k : ℕ} (X : Set (Fin k → I)) : Prop :=
  ∀ Z : Set I, Z.Finite →
    ∃ f : I ↪[L] I,
      Disjoint (Set.range f) Z ∧
      (∀ s t : Fin k → I,
        Set.range s ⊆ Set.range f → Set.range t ⊆ Set.range f →
        QFSame (L := L) s t →
        QFSame (L := L) (Sum.elim s (fun z : Z => z.val)) (Sum.elim t (fun z : Z => z.val))) ∧
      (∀ s ∈ X, ∃ t ∈ X, Set.range t ⊆ Set.range f ∧ QFSame (L := L) s t)

def CoveredTypes {k : ℕ} (X Y : Set (Fin k → I)) : Prop :=
  ∀ y ∈ Y, ∃ x ∈ X, QFSame (L := L) y x

/-- Full finite similarity on families of ordered k-tuples, as in the
source's Def.10.1(iv) and Notation 2.12(ii): each finite subfamily has a
matching finite subfamily with the same concatenated tuple type. -/
def FiniteEmbeds {k : ℕ} (A B : Set (Fin k → I)) : Prop :=
  ∀ F : Finset (↥A), ∃ g : (↥F) → (↥B), Function.Injective g ∧
    QFSame (L := L) (fun z : (↥F) × Fin k => z.1.val.val z.2)
      (fun z : (↥F) × Fin k => (g z.1).val z.2)

def FiniteSimilar {k : ℕ} (A B : Set (Fin k → I)) : Prop :=
  FiniteEmbeds (L := L) A B ∧ FiniteEmbeds (L := L) B A

/-- A singleton tuple is a finite subfamily. -/
theorem finiteEmbeds_covered {k : ℕ} {A B : Set (Fin k → I)}
    (h : FiniteEmbeds (L := L) A B) : CoveredTypes (L := L) B A := by
  intro a ha
  let F : Finset (↥A) := {⟨a,ha⟩}
  let z : ↥F := ⟨⟨a,ha⟩,Finset.mem_singleton_self _⟩
  obtain ⟨g,_,hg⟩ := h F
  exact ⟨(g z).val,(g z).property,qfPrecomp hg (fun i => (z,i))⟩

/-- Source Def.10.1(iv) with its full finite-similarity last clause,
and with every finite tuple allowed in its second clause. -/
def SourceCofinal {k : ℕ} (X : Set (Fin k → I)) : Prop :=
  ∀ Z : Set I, Z.Finite →
    ∃ f : I ↪[L] I,
      Disjoint (Set.range f) Z ∧
      (∀ m (s t : Fin m → I),
        Set.range s ⊆ Set.range f → Set.range t ⊆ Set.range f →
        QFSame (L := L) s t →
        QFSame (L := L) (Sum.elim s (fun z : Z => z.val))
          (Sum.elim t (fun z : Z => z.val))) ∧
      FiniteSimilar (L := L) X {t ∈ X | Set.range t ⊆ Set.range f}

theorem source_cofinal_core {k : ℕ} {X : Set (Fin k → I)}
    (h : SourceCofinal (L := L) X) : CofinalCore (L := L) X := by
  intro Z hZ
  obtain ⟨f,hd,hq,hf⟩ := h Z hZ
  refine ⟨f,hd,hq k,?_⟩
  intro s hs
  obtain ⟨t,ht,he⟩ := finiteEmbeds_covered hf.1 s hs
  exact ⟨t,ht.1,ht.2,he⟩

/-- Exact relevant source Def.10.2(vii), eliminating the redundant
notation W for the union of its two disjoint parts. -/
def SourceVII {k : ℕ} (X : Set (Fin k → I))
    (Ybar : Set (Set (Fin k → I))) : Prop :=
  ∃ X' Y' Y, Y ∈ Ybar ∧ Disjoint X' Y' ∧
    FiniteSimilar (L := L) X' X ∧ FiniteSimilar (L := L) Y' Y ∧
      ∀ ν ∈ Y', FiniteSimilar (L := L) (insert ν X') X

/-- Clause (vii) alone implies both a nonempty negative family and the
needed tuple-type coverage for one negative set. Hence we need not rely
on the use of generated structures in Def.10.2(v). -/
theorem source_vii_covered_some {k : ℕ} {X : Set (Fin k → I)}
    {Ybar : Set (Set (Fin k → I))} (h : SourceVII (L := L) X Ybar) :
    ∃ Y ∈ Ybar, CoveredTypes (L := L) X Y := by
  obtain ⟨X',Y',Y,hY,_,_,hYY',hadd⟩ := h
  refine ⟨Y,hY,?_⟩
  intro y hy
  obtain ⟨y',hy',he⟩ := finiteEmbeds_covered hYY'.2 y hy
  obtain ⟨x,hx,he'⟩ := finiteEmbeds_covered (hadd y' hy').1 y' (Set.mem_insert _ _)
  exact ⟨x,hx,qfTrans he he'⟩

abbrev ParamTuple (k d : ℕ) := Fin k × Fin d

def Valuation {M : Type} {p k d : ℕ}
    (a : I → Fin d → M) (b : Fin p → M) (s : Fin k → I) :
    Fin p ⊕ ParamTuple k d → M :=
  Sum.elim b (fun z => a (s z.1) z.2)

def AllRealized {M : Type} [L0.Structure M] {p k d : ℕ}
    (φ : L0.Formula (Fin p ⊕ ParamTuple k d)) (a : I → Fin d → M)
    (X : Set (Fin k → I)) (b : Fin p → M) : Prop :=
  ∀ x ∈ X, φ.Realize (Valuation a b x)

def FinConsistent {M : Type} [L0.Structure M] {p k d : ℕ}
    (φ : L0.Formula (Fin p ⊕ ParamTuple k d)) (a : I → Fin d → M)
    (X : Set (Fin k → I)) : Prop :=
  ∀ F : Finset (↥X), ∃ b : Fin p → M, ∀ x ∈ F, φ.Realize (Valuation a b x.val)


section rank

variable {p k d : ℕ}
abbrev Param := ParamTuple k d
abbrev Row (M : Type) (p : ℕ) := Fin p → M
abbrev Col (M : Type) (k d : ℕ) := ParamTuple k d → M

def sem (φ : L0.Formula (Fin p ⊕ ParamTuple k d)) :
    Row M p → Col M k d → Prop := fun x y => φ.Realize (Sum.elim x y)

def params (a : I → Fin d → M) (s : Fin k → I) : Col M k d :=
  fun v => a (s v.1) v.2

def Version (φ : L0.Formula (Fin p ⊕ ParamTuple k d)) (a : I → Fin d → M)
    (b : Row M p) (F : Finset (Fin k → I)) : Set (Row M p) :=
  {r | ∀ s ∈ F, sem φ r (params a s) ↔ sem φ b (params a s)}

def versionFormula (φ : L0.Formula (Fin p ⊕ ParamTuple k d))
    (a : I → Fin d → M) (b : Row M p) (F : Finset (Fin k → I)) :
    L0.Formula ((↥F × ParamTuple k d) ⊕ Fin p) :=
  Language.Formula.iInf fun s : ↥F =>
    let ψ := φ.relabel (Sum.elim Sum.inr (fun j => Sum.inl (s,j)))
    if sem φ b (params a s.val) then ψ else ψ.not

def versionParams (a : I → Fin d → M) (F : Finset (Fin k → I)) :
    ↥F × ParamTuple k d → M := fun z => a (z.1.val z.2.1) z.2.2

theorem version_realize (φ : L0.Formula (Fin p ⊕ ParamTuple k d))
    (a : I → Fin d → M) (b r : Row M p) (F : Finset (Fin k → I)) :
    (versionFormula φ a b F).Realize (Sum.elim (versionParams a F) r) ↔
      r ∈ Version φ a b F := by
  unfold versionFormula Version
  simp only [Language.Formula.realize_iInf,Set.mem_ofPred_eq]
  have hs (s : ↥F) :
      Sum.elim (versionParams a F) r ∘
        Sum.elim Sum.inr (fun j => Sum.inl (s,j)) = Sum.elim r (params a s.val) := by
    funext z; cases z <;> rfl
  rw [show (∀ s ∈ F, sem φ r (params a s) ↔ sem φ b (params a s)) ↔ (∀ s : ↥F, sem φ r (params a s.val) ↔ sem φ b (params a s.val)) from ⟨fun h s => h s.val s.property,fun h s hs => h ⟨s,hs⟩⟩]
  apply forall_congr'
  intro s
  by_cases hb : sem φ b (params a s.val)
  · simp only [hb, ↓reduceIte, iff_true,Language.Formula.realize_relabel,hs]
    rfl
  · simp only [hb, ↓reduceIte, iff_false,Language.Formula.realize_not,Language.Formula.realize_relabel,hs]
    rfl

/-- Genuine finite conjunction of an indexed collection of instances. -/
def allFormula (φ : L0.Formula (Fin p ⊕ ParamTuple k d))
    (F : Finset (Fin k → I)) : L0.Formula ((↥F × ParamTuple k d) ⊕ Fin p) :=
  Language.Formula.iInf fun s : ↥F =>
    φ.relabel (Sum.elim Sum.inr (fun j => Sum.inl (s,j)))

theorem all_realize (φ : L0.Formula (Fin p ⊕ ParamTuple k d)) (a : I → Fin d → M)
    (b : Row M p) (F : Finset (Fin k → I)) :
    (allFormula φ F).Realize (Sum.elim (versionParams a F) b) ↔
      ∀ s ∈ F, sem φ b (params a s) := by
  unfold allFormula
  simp only [Language.Formula.realize_iInf,Language.Formula.realize_relabel]
  have hs (s : ↥F) :
      Sum.elim (versionParams a F) b ∘ Sum.elim Sum.inr (fun j => Sum.inl (s,j)) =
      Sum.elim b (params a s.val) := by funext z; cases z <;> rfl
  simp only [hs]
  exact Subtype.forall

/-- Embedding the whole finite negative family preserves the consistency
of the associated first-order existential conjunction. -/
theorem shifted_bad (φ : L0.Formula (Fin p ⊕ ParamTuple k d)) (a : I → Fin d → M)
    (ha : Indiscernible (L := L) (L0 := L0) a) (F : Finset (Fin k → I)) (f : I ↪[L] I)
    (h : ¬∃ b : Row M p, ∀ s ∈ F, sem φ b (params a s)) :
    ∀ b : Row M p, ∃ s ∈ F, ¬sem φ b (params a (f ∘ s)) := by
  intro b
  by_contra! hb
  let ψ := (allFormula φ F).iExs (Fin p)
  let index : ↥F × Fin k → I := fun z => z.1.val z.2
  let g : (↥F × ParamTuple k d) → ((↥F × Fin k) × Fin d) :=
    fun z => ((z.1,z.2.1),z.2.2)
  have hreal := ha (↥F × Fin k) index (f ∘ index) (qfEmbedding f index) (ψ.relabel g)
  simp only [Language.Formula.realize_relabel] at hreal
  have hp : (fun z : (↥F × Fin k) × Fin d => a (index z.1) z.2) ∘ g = versionParams a F := rfl
  have hq : (fun z : (↥F × Fin k) × Fin d => a ((f ∘ index) z.1) z.2) ∘ g =
      versionParams (a ∘ f) F := rfl
  rw [hp,hq] at hreal
  have hf : ψ.Realize (versionParams (a ∘ f) F) := by
    apply Language.Formula.realize_iExs.mpr
    exact ⟨b,(all_realize φ (a ∘ f) b F).mpr hb⟩
  obtain ⟨r,hr⟩ := Language.Formula.realize_iExs.mp (hreal.mpr hf)
  exact h ⟨r,(all_realize φ a r F).mp hr⟩

/-- Rank of the finite version space restricted by one further signed
instance is invariant under equal index type over its finite support. -/
theorem branchRank_invariant (φ : L0.Formula (Fin p ⊕ ParamTuple k d))
    (a : I → Fin d → M) (ha : Indiscernible (L := L) (L0 := L0) a) (b : Row M p)
    (F : Finset (Fin k → I)) (Z : Set I) (hZ : Z.Finite)
    (hF : ∀ s ∈ F, Set.range s ⊆ Z)
    (u v : Fin k → I)
    (h : QFSame (L := L) (Sum.elim u (fun z : Z => z.val))
       (Sum.elim v (fun z : Z => z.val))) (n : ℕ) :
    TreeRank (sem φ) n {r ∈ Version φ a b F | ¬sem φ r (params a u)} ↔
    TreeRank (sem φ) n {r ∈ Version φ a b F | ¬sem φ r (params a v)} := by
  let θ := rankFormula φ n (branchFormula φ (versionFormula φ a b F) false)
  let _ : Finite Z := hZ.to_subtype
  let _ : Fintype Z := Fintype.ofFinite Z
  let _ : Finite (Fin k ⊕ Z) := Finite.of_fintype _
  let g : ((↥F × ParamTuple k d) ⊕ ParamTuple k d) → ((Fin k ⊕ Z) × Fin d) :=
    Sum.elim (fun s => (Sum.inr ⟨s.1.val s.2.1,hF _ s.1.property ⟨_,rfl⟩⟩,s.2.2))
      (fun t => (Sum.inl t.1,t.2))
  have hh := ha _ _ _ h (θ.relabel g)
  rw [Language.Formula.realize_relabel,Language.Formula.realize_relabel] at hh
  have e₁ (w : Fin k → I) :
      (fun z : (Fin k ⊕ Z) × Fin d =>
        a ((Sum.elim w (fun z : Z => z.val)) z.1) z.2) ∘ g =
        Sum.elim (versionParams a F) (params a w) := by
    funext t; cases t <;> rfl
  rw [e₁ u,e₁ v] at hh
  have e₂ (w : Fin k → I) :
      θ.Realize (Sum.elim (versionParams a F) (params a w)) ↔
      TreeRank (sem φ) n {r ∈ Version φ a b F | ¬sem φ r (params a w)} := by
    rw [rank_realize]
    have hs : {r : Row M p | (branchFormula φ (versionFormula φ a b F) false).Realize
      (Sum.elim (Sum.elim (versionParams a F) (params a w)) r)} =
      {r ∈ Version φ a b F | ¬sem φ r (params a w)} := by
      ext r
      simp [branch_realize,version_realize,sem]
    rw [hs]; rfl
  exact (e₂ u).symm.trans (hh.trans (e₂ v))

/-- Failure of the positive/negative consistency configuration forces
unbounded binary rank of the *actual* witnessing formula. -/
theorem bad_configuration_unbounded_rank (φ : L0.Formula (Fin p ⊕ ParamTuple k d))
    (a : I → Fin d → M) (ha : Indiscernible (L := L) (L0 := L0) a)
    (X Y : Set (Fin k → I)) (hc : CofinalCore (L := L) X) (hcov : CoveredTypes (L := L) X Y)
    (b : Row M p) (hb : ∀ s ∈ X, sem φ b (params a s))
    (hy : ¬ FinConsistent φ a Y) :
    ∀ n, TreeRank (sem (M := M) φ) n Set.univ := by
  classical
  by_contra! hf
  obtain ⟨n,hn⟩ := hf
  have he : ∃ n, ∃ F : Finset (Fin k → I), ¬TreeRank (sem (M := M) φ) n (Version φ a b F) :=
    ⟨n,∅,fun hr => hn (treeRank_mono _ _ (Set.subset_univ _) hr)⟩
  let m := Nat.find he
  obtain ⟨F,hF⟩ := Nat.find_spec he
  change ¬TreeRank (sem φ) m (Version φ a b F) at hF
  have hm : m ≠ 0 := by
    intro hm
    rw [hm] at hF
    exact hF ⟨b,fun _ _ => Iff.rfl⟩
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hall : ∀ A : Finset (Fin k → I), TreeRank (sem (M := M) φ) l (Version φ a b A) := by
    intro A
    by_contra hn
    exact Nat.find_min he (by omega) ⟨A,hn⟩
  let Z : Set I := Set.range (fun z : ↥F × Fin k => z.1.val z.2)
  have hz : Z.Finite := Set.finite_range _
  have hs : ∀ s ∈ F, Set.range s ⊆ Z := by
    rintro s hs _ ⟨i,rfl⟩; exact ⟨(⟨s,hs⟩,i),rfl⟩
  obtain ⟨f,_,hf,hX⟩ := hc Z hz
  have hy' : ∃ F : Finset (Fin k → I), (↑F : Set (Fin k → I)) ⊆ Y ∧
      ¬∃ b : Row M p, ∀ s ∈ F, sem φ b (params a s) := by
    unfold FinConsistent at hy
    push Not at hy
    obtain ⟨G,hG⟩ := hy
    let G' := G.map ⟨Subtype.val,Subtype.val_injective⟩
    refine ⟨G',?_,?_⟩
    · intro s h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp h
      exact z.property
    · push Not
      intro c
      obtain ⟨z,hz,hn⟩ := hG c
      exact ⟨z.val,Finset.mem_map.mpr ⟨z,hz,rfl⟩,hn⟩
  obtain ⟨G,hGY,hG⟩ := hy'
  obtain ⟨s,hGmem,hsneg⟩ := shifted_bad φ a ha G f hG b
  obtain ⟨t,ht,hst⟩ := hcov s (hGY hGmem)
  obtain ⟨u,hu,hur,hst'⟩ := hX t ht
  let v := f ∘ s
  have hv : Set.range v ⊆ Set.range f := by
    rintro _ ⟨i,rfl⟩; exact ⟨s i,rfl⟩
  have huv : QFSame (L := L) u v :=
    qfTrans (qfSymm hst') (qfTrans (qfSymm hst) (qfEmbedding f s))
  have heq := hf u v hur hv huv
  have haPos : TreeRank (sem φ) l {r ∈ Version φ a b F | sem φ r (params a u)} := by
    apply treeRank_mono _ _ _ (hall (insert u F))
    intro r hr
    exact ⟨fun s hs => hr s (Finset.mem_insert_of_mem hs),
      (hr u (Finset.mem_insert_self _ _)).mpr (hb u hu)⟩
  have haNeg : TreeRank (sem φ) l {r ∈ Version φ a b F | ¬sem φ r (params a v)} := by
    apply treeRank_mono _ _ _ (hall (insert v F))
    intro r hr
    exact ⟨fun s hs => hr s (Finset.mem_insert_of_mem hs),
      fun hp => hsneg ((hr v (Finset.mem_insert_self _ _)).mp hp)⟩
  have hzNeg := (branchRank_invariant φ a ha b F Z hz hs u v heq l).mpr haNeg
  apply hF
  rw [hl]
  exact ⟨params a u,haPos,hzNeg⟩

#print axioms bad_configuration_unbounded_rank
end rank
end
end KimStableLeastElement
