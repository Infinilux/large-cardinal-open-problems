import KYPortableGroundUltraActual

/-! The actual portable ground ultrapower diagonal as a Mathlib
elementary embedding. The existing translation from pure Mathlib
membership formulas is verified for arbitrary relation structures,
rather than just subtypes of a transitive ZFSet universe. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open FirstOrder InternalLos KYGroundModel Q42Theory ZFSyntax
open KYFinalRank (memLanguage memRel)
open KYFinalRank.MembershipLanguage (Slots nextSlots translateBounded translateFormula)
open KYGroundModel.PortableMeasure (CompleteMeasure NamedChoice)
open scoped Classical FirstOrder
set_option Elab.async false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1300000
universe u v w
variable {A : Type u} {α : Type w} (R : A → A → Prop)

private theorem nextSlots_read {n m : ℕ} (c : Slots α n m)
    (v : α → A) (xs : Fin n → A) (env : Fin m → A)
    (h : ∀ i, env (c i) = Sum.elim v xs i) (a : A) :
    ∀ i, InternalLos.extend a env (nextSlots c i) = Sum.elim v (Fin.snoc xs a) i := by
  rintro (x | i)
  · exact h (Sum.inl x)
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · change InternalLos.extend a env (Fin.lastCases 0 _ (Fin.last n)) =
        (@Fin.snoc n (fun _ => A) xs a) (Fin.last n)
      rw [Fin.lastCases_last,Fin.snoc_last]
      rfl
    · change InternalLos.extend a env (Fin.lastCases 0 _ j.castSucc) =
        (@Fin.snoc n (fun _ => A) xs a) j.castSucc
      rw [Fin.lastCases_castSucc,Fin.snoc_castSucc]
      exact h (Sum.inr j)

theorem portable_realize_translateBounded {n m : ℕ}
    (φ : memLanguage.BoundedFormula α n) (c : Slots α n m)
    (v : α → A) (xs : Fin n → A) (env : Fin m → A)
    (h : ∀ i, env (c i) = Sum.elim v xs i) :
    InternalLos.realize R (translateBounded φ c) env ↔
      @Language.BoundedFormula.Realize memLanguage A (membershipStructure R) α n φ v xs := by
  letI : memLanguage.Structure A := membershipStructure R
  change _ ↔ φ.Realize v xs
  induction φ generalizing m with
  | falsum =>
    simp [translateBounded, InternalLos.realize, Language.BoundedFormula.Realize]
  | equal t s =>
    cases t with
    | func f _ => exact Empty.elim f
    | var i =>
      cases s with
      | func f _ => exact Empty.elim f
      | var j =>
        change env (c i)=env (c j) ↔ Sum.elim v xs i=Sum.elim v xs j
        rw [h i,h j]
  | @rel n l lR ts =>
    have hr : l=2 := lR.down
    subst l
    have eq : lR=memRel := by cases lR; rfl
    subst lR
    cases he : ts 0 with
    | func f _ => exact Empty.elim f
    | var i =>
      cases hf : ts 1 with
      | func f _ => exact Empty.elim f
      | var j =>
        simp only [translateBounded,Language.BoundedFormula.Realize]
        change InternalLos.realize R _ env ↔
          R ((ts 0).realize (Sum.elim v xs)) ((ts 1).realize (Sum.elim v xs))
        simp only [Fin.cast_eq_self,he,hf]
        change R (env (c i)) (env (c j)) ↔ R (Sum.elim v xs i) (Sum.elim v xs j)
        rw [h i,h j]
  | imp φ ψ ihφ ihψ =>
    simp only [translateBounded, InternalLos.realize, Language.BoundedFormula.Realize]
    rw [ihφ c xs env h,ihψ c xs env h]
    exact ⟨fun h hp => Classical.byContradiction (fun hq => h ⟨hp,hq⟩),
      fun h hp => hp.2 (h hp.1)⟩
  | all φ ih =>
    simp only [translateBounded,InternalLos.realize,Language.BoundedFormula.Realize]
    push Not
    exact forall_congr' (fun a => ih (nextSlots c) (Fin.snoc xs a) (InternalLos.extend a env)
      (nextSlots_read c v xs env h a))

theorem portable_realize_translateFormula {n}
    (φ : memLanguage.Formula (Fin n)) (ρ : Fin n → A) :
    InternalLos.realize R (translateFormula φ) ρ ↔
      @Language.Formula.Realize memLanguage A (membershipStructure R) (Fin n) φ ρ := by
  letI : memLanguage.Structure A := membershipStructure R
  change _ ↔ Language.BoundedFormula.Realize φ ρ default
  apply portable_realize_translateBounded
  rintro (i|i)
  · rfl
  · exact Fin.elim0 i

variable {B : Type v} (S : B → B → Prop)

def portableMembershipEmbedding (f : A → B)
    (elem : ∀ {n} (φ : Formula n) (ρ : Fin n → A),
      InternalLos.realize S φ (f ∘ ρ) ↔ InternalLos.realize R φ ρ) :
    @Language.ElementaryEmbedding memLanguage A B (membershipStructure R) (membershipStructure S) := by
  letI : memLanguage.Structure A := membershipStructure R
  letI : memLanguage.Structure B := membershipStructure S
  refine ⟨f,?_⟩
  intro n φ ρ
  exact (portable_realize_translateFormula S φ (f ∘ ρ)).symm.trans
    ((elem (translateFormula φ) ρ).trans (portable_realize_translateFormula R φ ρ))

variable (M : WModelOfZF R) (K : A) {U : A}
variable (hU : CompleteMeasure R M K U)

def actualGroundElementaryEmbedding (AC : NamedChoice R M) :
    @Language.ElementaryEmbedding memLanguage A (ActualReduced R M K hU)
      (membershipStructure R) (membershipStructure (actualMem R M K hU)) :=
  portableMembershipEmbedding R (actualMem R M K hU) (actualDiagonal R M K hU)
    (actual_diagonal_elementary R M K hU AC)

theorem actual_mathlib_reduced_ZFC (AC : NamedChoice R M) :
    @Language.Theory.Model memLanguage (ActualReduced R M K hU)
      (membershipStructure (actualMem R M K hU)) (mathlibTheory zfcTheory) := by
  let V := actualMem R M K hU
  let P := ActualReduced R M K hU
  letI : memLanguage.Structure P := membershipStructure V
  apply (mathlibTheory_models_iff zfcTheory).2
  have h := actual_reduced_ZFC R M K hU AC
  exact (realizes_insert _ zfTheory KYGroundModel.PriorGroundWellOrderTransfer.groundWellOrderingSentence).2 h

#print axioms actualGroundElementaryEmbedding
#print axioms actual_mathlib_reduced_ZFC
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

