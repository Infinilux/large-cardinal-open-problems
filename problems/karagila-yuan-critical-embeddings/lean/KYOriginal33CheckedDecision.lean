import KYPortableOrdinaryChoice
import KYStandardGroundForcing

/-! Exact pure forcing predicate for a graph edge whose two coordinates
are the check names of actual ground objects. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 780000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def checkEdgeForceAt {n} (q i b f top : Fin n) (vars : Fin 9 → Fin n) : Formula n :=
  .ex (.ex ((checkAt top.succ.succ i.succ.succ 1).and
    ((checkAt top.succ.succ b.succ.succ 0).and
      (compile nativeLanguage (pairMemAt (0 : Fin 3) 1 2) q.succ.succ
        ![f.succ.succ,1,0] (fun j => (vars j).succ.succ)))))

variable (Q G I Inc Act top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) := ⟨Laws⟩
variable (ht : R top Q) (j₀ : A) (hj₀ : R j₀ I)
variable (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ fixedTop

theorem realize_checkEdgeForceAt {n} (q i b f t : Fin n) (vars : Fin 9 → Fin n) (ρ : Fin n → A)
    (hvars : ρ ∘ vars=d) (p : P₀) (hp : ρ q=p.val)
    (a : A₀) (ha : ρ f=a.val) (htop : ρ t=top) :
    realize R (checkEdgeForceAt q i b f t vars) ρ ↔
      Force B₀ (pairMemAt (0 : Fin 3) 1 2) p ![a,ck (ρ i),ck (ρ b)] := by
  simp only [checkEdgeForceAt,realize_checkAt R,realize]
  change (∃ x y, Check R (ρ t) (ρ i) x ∧ Check R (ρ t) (ρ b) y ∧
    realize R (compile nativeLanguage (pairMemAt (0 : Fin 3) 1 2) q.succ.succ
      ![f.succ.succ,1,0] (fun j => (vars j).succ.succ)) (extend y (extend x ρ))) ↔ _
  rw [htop]
  have hci := literalCheck_exact R M Q G I Inc Act top ht j₀ hj₀ fixedTop (ρ i)
  have hcb := literalCheck_exact R M Q G I Inc Act top ht j₀ hj₀ fixedTop (ρ b)
  have dec := compile_correct R nativeLanguage d Laws
    (pairMemAt (0 : Fin 3) 1 2) q.succ.succ ![f.succ.succ,1,0]
    (fun j => (vars j).succ.succ) (extend (ck (ρ b)).val (extend (ck (ρ i)).val ρ))
    hvars p hp (![a,ck (ρ i),ck (ρ b)] : Fin 3 → A₀)
    (by intro k; fin_cases k; exact ha; rfl; rfl)
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    rw [check_unique R M hx hci,check_unique R M hy hcb] at h
    exact dec.1 h
  · intro h
    exact ⟨_,_,hci,hcb,dec.2 h⟩

#print axioms realize_checkEdgeForceAt
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
