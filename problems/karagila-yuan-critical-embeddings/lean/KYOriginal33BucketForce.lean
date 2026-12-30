import KYOriginal33FiniteBucketDecisionSyntax
import KYStandardGroundForcing
import KYOriginal33DecidingCardinal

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
abbrev bucketDecision : Formula 6 := bucketValueAt 0 1 2 3 4 5

def forceBucketAt {n} (q a D G F i b top : Fin n) (vs : Fin 9 → Fin n) : Formula n :=
  .ex (.ex ((checkAt top.succ.succ i.succ.succ 1).and
    ((checkAt top.succ.succ b.succ.succ 0).and
      (compile nativeLanguage bucketDecision q.succ.succ
        ![a.succ.succ,D.succ.succ,G.succ.succ,F.succ.succ,1,0]
        (fun j => (vs j).succ.succ)))))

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

theorem realize_forceBucketAt {n} (q a D g F i b t : Fin n) (vs : Fin 9 → Fin n) (ρ : Fin n → A)
    (hv : ρ ∘ vs=d) (p : P₀) (hp : ρ q=p.val)
    (aa dd gg ff : A₀)
    (ha : ρ a=aa.val) (hd : ρ D=dd.val) (hg : ρ g=gg.val) (hf : ρ F=ff.val) (htop : ρ t=top) :
    realize R (forceBucketAt q a D g F i b t vs) ρ ↔
      Force B₀ bucketDecision p ![aa,dd,gg,ff,ck (ρ i),ck (ρ b)] := by
  simp only [forceBucketAt,realize_checkAt R,realize]
  change (∃ x y, Check R (ρ t) (ρ i) x ∧ Check R (ρ t) (ρ b) y ∧
    realize R (compile nativeLanguage bucketDecision q.succ.succ
      ![a.succ.succ,D.succ.succ,g.succ.succ,F.succ.succ,1,0] (fun j => (vs j).succ.succ))
      (extend y (extend x ρ))) ↔ _
  rw [htop]
  have hci := literalCheck_exact R M Q G I Inc Act top ht j₀ hj₀ fixedTop (ρ i)
  have hcb := literalCheck_exact R M Q G I Inc Act top ht j₀ hj₀ fixedTop (ρ b)
  have dec := compile_correct R nativeLanguage d Laws bucketDecision q.succ.succ
    ![a.succ.succ,D.succ.succ,g.succ.succ,F.succ.succ,1,0]
    (fun j => (vs j).succ.succ) (extend (ck (ρ b)).val (extend (ck (ρ i)).val ρ))
    hv p hp (![aa,dd,gg,ff,ck (ρ i),ck (ρ b)] : Fin 6 → A₀)
    (by intro k; fin_cases k; exact ha; exact hd; exact hg; exact hf; rfl; rfl)
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    rw [check_unique R M hx hci,check_unique R M hy hcb] at h
    exact dec.1 h
  · intro h
    exact ⟨_,_,hci,hcb,dec.2 h⟩

#print axioms realize_forceBucketAt
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
