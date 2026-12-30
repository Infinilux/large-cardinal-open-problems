import KYPortableMeasureWF

set_option Elab.async false
set_option maxHeartbeats 700000

/-! The least unbounded comparison is selected from an internally
defined set, not from an externally well-founded germ order. -/
namespace KYGroundModel.PortableMeasure
open KaragilaYuan.InternalLos
open KaragilaYuan.SyntacticForcingModel
open InternalZF InternalOmega
open ZFSyntax GroundDischarge GroundHS CriticalSentenceParts UltrapowerSentence
open scoped Classical
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def Above (F b i : A) : Prop := ∃ y, edge R M F i y ∧ R b y
def Unbounded (K U F : A) : Prop := ∀ b, R b K → Large R K U (Above R M F b)

def aboveAt {n : ℕ} (i b f : Fin n) : Formula n :=
  .ex ((pairMemAt f.succ i.succ 0).and (.mem b.succ 0))

theorem realize_aboveAt {n : ℕ} (i b f : Fin n) (env : Fin n → A) :
    realize R (aboveAt i b f) env ↔ Above R M (env f) (env b) (env i) := by
  simp only [aboveAt,Above,edge,realize,realize_pairMemAt_any R M]
  rfl

def unboundedAt {n : ℕ} (K U f : Fin n) : Formula n :=
  boundedAll K (boundedEx U.succ (traceAt K.succ.succ 0 (aboveAt 0 2 f.succ.succ.succ)))

theorem realize_unboundedAt {n : ℕ} (K U f : Fin n) (env : Fin n → A) :
    realize R (unboundedAt K U f) env ↔ Unbounded R M (env K) (env U) (env f) := by
  simp only [unboundedAt,Unbounded,Large,realize_bAll,realize_bEx,realize_trace,realize_aboveAt R M]
  rfl

theorem measure_tail {K U b : A} (hK : CodedOrdinal R K)
    (hU : CompleteMeasure R M K U) (hb : R b K) :
    Large R K U (fun i => R b i) := by
  have h₁ : Large R K U (fun i => ∀ j, R j b → i≠j) := by
    apply large_bounded_all R M hU hb (Formula.not (.eq 0 1)) emptyEnv
    exact fun j hj => hU.nonprincipal j (hK.1 j b hj hb)
  have h₂ := hU.nonprincipal b hb
  obtain ⟨S,hS⟩ := exists_trace R M K (.mem 1 0) (extend b emptyEnv)
  apply large_mono R M hU (large_and R M hU h₁ h₂) hS
  rintro i hi ⟨avoid,ne⟩
  change R b i
  rcases hK.2 i b hi hb with eq|lt|gt
  · exact (ne eq).elim
  · exact (avoid i lt rfl).elim
  · exact gt

theorem identity_graph (K : A) :
    ∃ F, Graph R M F K K ∧ ∀ x y, edge R M F x y ↔ R x K ∧ x=y := by
  let F := sep R M (product R M K K)
    (show Def R (fun p => ∃ x, p = pair R M x x) from
      ⟨0,.ex (pairAt 1 0 0),emptyEnv,fun p => by
        simp only [realize,realize_pairAt_any R M]; rfl⟩)
  have rd (x y : A) : edge R M F x y ↔ R x K ∧ x=y := by
    change R (pair R M x y) F ↔ _
    rw [mem_sep R M,pair_mem_product R M]
    constructor
    · rintro ⟨⟨hx,_⟩,z,he⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M he
      exact ⟨hx,rfl⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨⟨hx,hx⟩,_,rfl⟩
  refine ⟨F,⟨?_,?_,?_⟩,rd⟩
  · intro x hx
    exact ⟨x,hx,(rd _ _).2 ⟨hx,rfl⟩⟩
  · intro p hp
    exact (mem_product R M _ _ _).1 ((mem_sep R M _ _ _).1 hp).1
  · intro x y z hy hz
    exact ((rd x y).1 hy).2.symm.trans ((rd x z).1 hz).2

theorem least_unbounded (AC : NamedChoice R M) {K U : A}
    (hωK : R (omega R M) K) (hK : CodedOrdinal R K)
    (hU : CompleteMeasure R M K U) :
    ∃ F, Graph R M F K K ∧ Unbounded R M K U F ∧
      ∀ G, Graph R M G K K → LargeMem R M K U G F → ¬ Unbounded R M K U G := by
  obtain ⟨D,L,hD,hL,hWF⟩ := weak_reduced_measure_wf R M AC hωK hU
  obtain ⟨I,hI,hId⟩ := identity_graph R M K
  have hu : Unbounded R M K U I := by
    intro b hb
    refine large_congr R (measure_tail R M hK hU hb) (fun i hi => ?_)
    exact ⟨fun h => ⟨i,(hId i i).2 ⟨hi,rfl⟩,h⟩,fun ⟨y,hy,h⟩ => ((hId i y).1 hy).2.symm ▸ h⟩
  let B := sep R M D (show Def R (Unbounded R M K U) from
    ⟨2,unboundedAt 1 2 0,vec2 K U,fun f => realize_unboundedAt R M 1 2 0 (vec3 f K U)⟩)
  have read (f : A) : R f B ↔ R f D ∧ Unbounded R M K U f := mem_sep R M _ _ _
  obtain ⟨F,hF,hMin⟩ := hWF B (fun f hf => ((read f).1 hf).1) ⟨I,(read I).2 ⟨(hD I).2 hI,hu⟩⟩
  obtain ⟨hFD,hUF⟩ := (read F).1 hF
  refine ⟨F,(hD F).1 hFD,hUF,?_⟩
  intro G hG hCmp hg
  exact hMin G ((read G).2 ⟨(hD G).2 hG,hg⟩) ((hL G F).2 ⟨⟨(hD G).2 hG,hFD⟩,hCmp⟩)

theorem bounded_constant {K U F : A}
    (hK : CodedOrdinal R K) (hU : CompleteMeasure R M K U)
    (hF : Graph R M F K K) (hn : ¬ Unbounded R M K U F) :
    ∃ y, R y K ∧ Large R K U (fun i => edge R M F i y) := by
  unfold Unbounded at hn
  push Not at hn
  obtain ⟨b,hb,hn⟩ := hn
  by_contra! hConst
  obtain ⟨S,hS⟩ := exists_trace R M K (aboveAt 0 1 2) (vec2 b F)
  have hS' : IsTrace R K S (Above R M F b) :=
    fun i => (hS i).trans (Iff.rfl.and (realize_aboveAt R M 0 1 2 (vec3 i b F)))
  have avoidAbove := large_not R M hU hS' hn
  have avoid (y : A) (hy : R y K) : Large R K U (fun i => ¬ edge R M F i y) := by
    obtain ⟨T,hT⟩ := exists_trace R M K (pairMemAt 2 0 1) (vec2 y F)
    have hT' : IsTrace R K T (fun i => edge R M F i y) := fun i =>
      (hT i).trans (Iff.rfl.and (realize_pairMemAt_any R M 2 0 1 (vec3 i y F)))
    exact large_not R M hU hT' (hConst y hy)
  have low : Large R K U (fun i => ∀ y, R y b → ¬ edge R M F i y) := by
    refine large_congr R (large_bounded_all R M hU hb (Formula.not (pairMemAt 2 0 1))
      (extend F emptyEnv) (fun y hy => large_congr R (avoid y (hK.1 y b hy hb))
      (fun i _ => not_congr (realize_pairMemAt_any R M 2 0 1 (vec3 i y F)).symm))) ?_
    intro i _
    exact forall_congr' (fun y => imp_congr_right (fun _ =>
      not_congr (realize_pairMemAt_any R M 2 0 1 (vec3 i y F))))
  refine no_large_empty R M hU (large_and R M hU avoidAbove (large_and R M hU low (avoid b hb))) ?_
  rintro i hi ⟨hAbove,hlow,heq⟩
  obtain ⟨y,hy,he⟩ := hF.total i hi
  rcases hK.2 y b hy hb with rfl|h|h
  · exact heq he
  · exact hlow y h he
  · exact hAbove ⟨y,he,h⟩

#print axioms least_unbounded
#print axioms bounded_constant
end KYGroundModel.PortableMeasure

