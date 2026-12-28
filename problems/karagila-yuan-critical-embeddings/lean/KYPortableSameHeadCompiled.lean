import KYPortableSameHeadReindex

/-! The existing fixed standard-forcing compiler transports the whole
forcing language along the actual ground elementary map. Here both
conditions and supported names are actual target objects given by j. -/

set_option Elab.async false
set_option maxHeartbeats 1850000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalSeed
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

universe u v w
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (S : B → B → Prop) (j : A → B)
variable {k : ℕ} (L : CodeLanguage k) (d : Fin k → A) (e : Fin k → B)
variable (jd : j ∘ d = e) (elementary : InternalSeed.Elementary R S j)

private theorem map_extend {C D : Type*} {n : ℕ} (f : C → D) (c : C) (ρ : Fin n → C) :
    f ∘ extend c ρ = extend (f c) (f ∘ ρ) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

def imageCondition (p : Cond R L d) : Cond S L e :=
  ⟨j p.val,by
    have h := (elementary L.condition (extend p.val d)).mpr p.property
    rw [map_extend,jd] at h
    exact h⟩

def imageHS (a : HSCode R L d) : HSCode S L e :=
  ⟨j a.val,by
    have h := (elementary L.hs (extend a.val d)).mpr a.property
    rw [map_extend,jd] at h
    exact h⟩

variable [head : Fact (CodeLaws R L d)] [target : Fact (CodeLaws S L e)]
local notation "headLaws" => head.out
local notation "targetLaws" => target.out
local instance : Preorder (Cond R L d) := codePreorder R L d headLaws
local instance : Preorder (Cond S L e) := codePreorder S L e targetLaws

include jd elementary in
theorem compiled_forcing_image_iff {n : ℕ} (φ : Formula n) (p : Cond R L d) (ρ : Fin n → HSCode R L d) :
    Force (codeFrame R L d headLaws) φ p ρ ↔
      Force (codeFrame S L e targetLaws) φ (imageCondition R S j L d e jd elementary p)
        (imageHS R S j L d e jd elementary ∘ ρ) := by
  let nameVars (i : Fin n) : Fin (n+k+1) := (i.castAdd k).succ
  let paramVars (i : Fin k) : Fin (n+k+1) := (i.natAdd n).succ
  let χ := compile L φ 0 nameVars paramVars
  let σ : Fin (n+k+1) → A := extend p.val (Fin.append (fun i => (ρ i).val) d)
  have params : σ ∘ paramVars=d := by
    funext i
    exact Fin.append_right (fun i => (ρ i).val) d i
  have names (i : Fin n) : σ (nameVars i)=(ρ i).val :=
    Fin.append_left (fun i => (ρ i).val) d i
  have params' : (j ∘ σ) ∘ paramVars=e := by
    change j ∘ (σ ∘ paramVars)=e
    rw [params,jd]
  have names' (i : Fin n) :
      (j ∘ σ) (nameVars i)=((imageHS R S j L d e jd elementary ∘ ρ) i).val :=
    congrArg j (names i)
  exact (compile_correct R L d headLaws φ 0 nameVars paramVars σ params p rfl ρ names).symm.trans
    ((elementary χ σ).symm.trans
      (compile_correct S L e targetLaws φ 0 nameVars paramVars (j ∘ σ) params'
        (imageCondition R S j L d e jd elementary p) rfl
        (imageHS R S j L d e jd elementary ∘ ρ) names'))

variable {T : Type w} [Preorder T]

/-- The name map of the actual lift is literally j on the same compiled
context, once its condition map is the first-factor inclusion. -/
def pairedCompiledLift (F : Set (Cond R L d)) (H : Set T) (top : T) (htop : top∈H)
    (factor : Cond R L d × T ≃o Cond S L e)
    (condition_image : ∀ p, imageCondition R S j L d e jd elementary p=factor (p,top)) :
    SameHeadLift (codeFrame R L d headLaws) (reindexFrame (codeFrame S L e targetLaws) factor) F H where
  tailOne := top
  tailOneIn := htop
  names := imageHS R S j L d e jd elementary
  mapsForcing := by
    intro n φ p ρ hf
    apply (force_reindex (codeFrame S L e targetLaws) factor φ _ _).mpr
    rw [← condition_image p]
    exact (compiled_forcing_image_iff R S j L d e jd elementary φ p ρ).mp hf

#print axioms compiled_forcing_image_iff
#print axioms pairedCompiledLift
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

