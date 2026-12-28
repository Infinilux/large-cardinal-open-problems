import KYOriginal33TarskiHierarchy

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS GroundDischarge ZFSyntax InternalSeed InternalLos InternalOmega
open TarskiCertificate (Expr)
open UltrapowerSentence (boundedEx boundedAll)
open TarskiSyntax (doubleAt unaryAt binaryAt localSyntaxAt closedSyntaxAt validSyntaxAt syntaxNodesAt
  unaryDeclarationAt binaryDeclarationAt unaryTableAt binaryTableAt declarationBookAt)
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

noncomputable def node (τ : Fin 5 → A) : Expr → A
  | .eq i j => pair R M (τ 0) (pair R M (numeral R M i) (numeral R M j))
  | .mem i j => pair R M (τ 1) (pair R M (numeral R M i) (numeral R M j))
  | .neg a => pair R M (τ 2) (node τ a)
  | .conj a b => pair R M (τ 3) (pair R M (node τ a) (node τ b))
  | .ex a => pair R M (τ 4) (node τ a)

theorem realize_native_double {n} (p a b c : Fin n) (ρ : Fin n → A) :
    realize R (doubleAt p a b c) ρ ↔ ρ p = pair R M (ρ a) (pair R M (ρ b) (ρ c)) := by
  simp only [doubleAt,realize,realize_pairAt_any R M]
  change (∃ x, x = pair R M (ρ b) (ρ c) ∧ ρ p = pair R M (ρ a) x) ↔ _
  exact ⟨fun ⟨x,hx,he⟩ => hx ▸ he,fun h => ⟨_,rfl,h⟩⟩

def Unary (f B t : A) : Prop := ∃ a, R a B ∧ f=pair R M t a
def Binary (f B t : A) : Prop := ∃ a, R a B ∧ ∃ b, R b B ∧ f=pair R M t (pair R M a b)
def Local (f Ω B : A) (τ : Fin 5 → A) : Prop :=
  Binary R M f Ω (τ 0) ∨ Binary R M f Ω (τ 1) ∨ Unary R M f B (τ 2) ∨
    Binary R M f B (τ 3) ∨ Unary R M f B (τ 4)

def Closed (B Ω : A) (τ : Fin 5 → A) : Prop := ∀ f, R f B → Local R M f Ω B τ

theorem realize_native_unary {n} (f B t : Fin n) (ρ : Fin n → A) :
    realize R (unaryAt f B t) ρ ↔ Unary R M (ρ f) (ρ B) (ρ t) := by
  simp only [unaryAt,Unary,boundedEx,realize,realize_pairAt_any R M]
  rfl

theorem realize_native_binary {n} (f B t : Fin n) (ρ : Fin n → A) :
    realize R (binaryAt f B t) ρ ↔ Binary R M (ρ f) (ρ B) (ρ t) := by
  simp only [binaryAt,Binary,boundedEx,realize,realize_native_double R M]
  rfl

theorem realize_native_local {n} (f Ω B : Fin n) (τ : Fin 5 → Fin n) (ρ : Fin n → A) :
    realize R (localSyntaxAt f Ω B τ) ρ ↔ Local R M (ρ f) (ρ Ω) (ρ B) (ρ ∘ τ) := by
  simp only [localSyntaxAt,Local,Axioms.realize_disj,realize_native_unary R M,realize_native_binary R M]
  rfl

theorem realize_native_valid {n} (f Ω : Fin n) (τ : Fin 5 → Fin n) (ρ : Fin n → A) :
    realize R (validSyntaxAt f Ω τ) ρ ↔ ∃ B, R (ρ f) B ∧ Closed R M B (ρ Ω) (ρ ∘ τ) := by
  simp only [validSyntaxAt,closedSyntaxAt,Closed,boundedAll,realize,Axioms.realize_all,
    Axioms.realize_imp,realize_native_local R M]
  rfl

theorem local_mono {f Ω B B' : A} {τ : Fin 5 → A} (s : sub R B B')
    (h : Local R M f Ω B τ) : Local R M f Ω B' τ := by
  rcases h with h|h|⟨a,ha,he⟩|⟨a,ha,b,hb,he⟩|⟨a,ha,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨a,s _ ha,he⟩))
  · exact .inr (.inr (.inr (.inl ⟨a,s _ ha,b,s _ hb,he⟩)))
  · exact .inr (.inr (.inr (.inr ⟨a,s _ ha,he⟩)))

theorem closed_extend {f B Ω : A} {τ : Fin 5 → A}
    (hB : Closed R M B Ω τ) (hf : Local R M f Ω B τ) :
    R f (union R M (single R M f) B) ∧ Closed R M (union R M (single R M f) B) Ω τ := by
  refine ⟨(mem_union R M _ _ _).2 (.inl ((mem_single R M _ _).2 rfl)),?_⟩
  intro s hs
  have inc : sub R B (union R M (single R M f) B) :=
    fun _ hx => (mem_union R M _ _ _).2 (.inr hx)
  rcases (mem_union R M _ _ _).1 hs with hs|hs
  · have he := (mem_single R M f s).1 hs
    subst s
    exact local_mono R M inc hf
  · exact local_mono R M inc (hB s hs)

theorem closed_union {B₁ B₂ Ω : A} {τ : Fin 5 → A}
    (h₁ : Closed R M B₁ Ω τ) (h₂ : Closed R M B₂ Ω τ) :
    Closed R M (union R M B₁ B₂) Ω τ := by
  intro a ha
  rcases (mem_union R M _ _ _).1 ha with ha|ha
  · exact local_mono R M (fun _ hx => (mem_union R M _ _ _).2 (.inl hx)) (h₁ a ha)
  · exact local_mono R M (fun _ hx => (mem_union R M _ _ _).2 (.inr hx)) (h₂ a ha)

theorem node_valid (τ : Fin 5 → A) (a : Expr) :
    ∃ B, R (node R M τ a) B ∧ Closed R M B (omega R M) τ := by
  induction a with
  | eq i j =>
    exact ⟨_,closed_extend R M (B:=zero R M)
      (fun t ht => (not_mem_zero R M t ht).elim)
      (.inl ⟨_,numeral_mem_omega R M i,_,numeral_mem_omega R M j,rfl⟩)⟩
  | mem i j =>
    exact ⟨_,closed_extend R M (B:=zero R M)
      (fun t ht => (not_mem_zero R M t ht).elim)
      (.inr (.inl ⟨_,numeral_mem_omega R M i,_,numeral_mem_omega R M j,rfl⟩))⟩
  | neg a ih =>
    obtain ⟨B,hb,hB⟩ := ih
    exact ⟨_,closed_extend R M hB (.inr (.inr (.inl ⟨_,hb,rfl⟩)))⟩
  | conj a b iha ihb =>
    obtain ⟨B₁,ha,h₁⟩ := iha
    obtain ⟨B₂,hb,h₂⟩ := ihb
    exact ⟨_,closed_extend R M (closed_union R M h₁ h₂)
      (.inr (.inr (.inr (.inl ⟨_,(mem_union R M _ _ _).2 (.inl ha),
        _,(mem_union R M _ _ _).2 (.inr hb),rfl⟩))))⟩
  | ex a ih =>
    obtain ⟨B,hb,hB⟩ := ih
    exact ⟨_,closed_extend R M hB (.inr (.inr (.inr (.inr ⟨_,hb,rfl⟩))))⟩

theorem node_finiteStage {f : A} (h : LiteralHistory R M (omega R M) f)
    (τ : Fin 5 → A) (ht : ∀ i, τ i=numeral R M i.val) (a : Expr) :
    ∃ n, R (node R M τ a) (finiteStage R M h n) := by
  have hp {x y : A} (hx : ∃ n, R x (finiteStage R M h n)) (hy : ∃ n, R y (finiteStage R M h n)) :
      ∃ n, R (pair R M x y) (finiteStage R M h n) := by
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    exact ⟨max n m+2,pair_mem_finiteStage R M h
      (finiteStage_mono R M h (Nat.le_max_left _ _) x hn)
      (finiteStage_mono R M h (Nat.le_max_right _ _) y hm)⟩
  have hn (n : ℕ) : ∃ n', R (numeral R M n) (finiteStage R M h n') :=
    ⟨_,numeral_mem_finiteStage R M h n⟩
  have hτ (i : Fin 5) : ∃ n, R (τ i) (finiteStage R M h n) := ht i ▸ hn i.val
  induction a with
  | eq i j => exact hp (hτ 0) (hp (hn i) (hn j))
  | mem i j => exact hp (hτ 1) (hp (hn i) (hn j))
  | neg a ih => exact hp (hτ 2) ih
  | conj a b iha ihb => exact hp (hτ 3) (hp iha ihb)
  | ex a ih => exact hp (hτ 4) ih

theorem node_mem_of_book {n} (Ω H S : Fin n) (τ : Fin 5 → Fin n) (ρ : Fin n → A)
    (hω : ρ Ω=omega R M) (htags : ∀ i, ρ (τ i)=numeral R M i.val)
    (hH : realize R (TarskiSyntax.hierarchyValueAt Ω H) ρ)
    (hS : realize R (syntaxNodesAt Ω H S τ) ρ) (a : Expr) :
    R (node R M (ρ ∘ τ) a) (ρ S) := by
  obtain ⟨f,hf,hF⟩ := hierarchy_value_of_realize R M Ω H ρ hH
  rw [hω] at hf hF
  obtain ⟨k,hk⟩ := node_finiteStage R M hf (ρ ∘ τ) htags a
  simp only [syntaxNodesAt,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_native_valid R M] at hS
  apply (hS (node R M (ρ ∘ τ) a)).2
  refine ⟨finiteStage_sub_history_omega R M hf hF k _ hk,?_⟩
  change ∃ B, R (node R M (ρ ∘ τ) a) B ∧ Closed R M B (ρ Ω) (ρ ∘ τ)
  rw [hω]
  exact node_valid R M (ρ ∘ τ) a

theorem unary_decl_of_table {n} (D S B t : Fin n) (ρ : Fin n → A)
    (h : realize R (unaryTableAt D S B t) ρ)
    {f a : A} (hf : R f (ρ S)) (ha : R a (ρ B)) (he : f=pair R M (ρ t) a) :
    Edge R M (ρ D) f a := by
  simp only [unaryTableAt,unaryDeclarationAt,Axioms.realize_all,Axioms.realize_equiv,
    boundedEx,realize,realize_pairAt_any R M] at h
  exact (h _).2 ⟨f,hf,a,ha,rfl,he⟩

theorem binary_decl_of_table {n} (D S B t : Fin n) (ρ : Fin n → A)
    (h : realize R (binaryTableAt D S B t) ρ)
    {f a b : A} (hf : R f (ρ S)) (ha : R a (ρ B)) (hb : R b (ρ B))
    (he : f=pair R M (ρ t) (pair R M a b)) : Triple R M (ρ D) f a b := by
  simp only [binaryTableAt,binaryDeclarationAt,Axioms.realize_all,Axioms.realize_equiv,
    boundedEx,realize,realize_native_double R M] at h
  exact (h _).2 ⟨f,hf,a,ha,b,hb,rfl,he⟩

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
