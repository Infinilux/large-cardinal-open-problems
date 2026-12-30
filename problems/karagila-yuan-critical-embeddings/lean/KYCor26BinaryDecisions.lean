import KYCor26CheckedPartition

/-! Exact pure forcing predicate where two inputs are checks. Used to code all candidate ground
refinements of small sequences of measure-one sets. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 780000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def checkedBinaryForceAt {n} (φ : Formula 3) (q i b f top : Fin n) (vars : Fin 9 → Fin n) : Formula n :=
  .ex (.ex ((checkAt top.succ.succ i.succ.succ 1).and
    ((checkAt top.succ.succ b.succ.succ 0).and
      (compile nativeLanguage φ q.succ.succ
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

theorem realize_checkedBinaryForceAt {n} (φ : Formula 3) (q i b f t : Fin n) (vars : Fin 9 → Fin n) (ρ : Fin n → A)
    (hvars : ρ ∘ vars=d) (p : P₀) (hp : ρ q=p.val)
    (a : A₀) (ha : ρ f=a.val) (htop : ρ t=top) :
    realize R (checkedBinaryForceAt φ q i b f t vars) ρ ↔
      Force B₀ φ p ![a,ck (ρ i),ck (ρ b)] := by
  simp only [checkedBinaryForceAt,realize_checkAt R,realize]
  change (∃ x y, Check R (ρ t) (ρ i) x ∧ Check R (ρ t) (ρ b) y ∧
    realize R (compile nativeLanguage φ q.succ.succ
      ![f.succ.succ,1,0] (fun j => (vars j).succ.succ)) (extend y (extend x ρ))) ↔ _
  rw [htop]
  have hci := literalCheck_exact R M Q G I Inc Act top ht j₀ hj₀ fixedTop (ρ i)
  have hcb := literalCheck_exact R M Q G I Inc Act top ht j₀ hj₀ fixedTop (ρ b)
  have dec := compile_correct R nativeLanguage d Laws
    φ q.succ.succ ![f.succ.succ,1,0]
    (fun j => (vars j).succ.succ) (extend (ck (ρ b)).val (extend (ck (ρ i)).val ρ))
    hvars p hp (![a,ck (ρ i),ck (ρ b)] : Fin 3 → A₀)
    (by intro k; fin_cases k; exact ha; rfl; rfl)
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    rw [check_unique R M hx hci,check_unique R M hy hcb] at h
    exact dec.1 h
  · intro h
    exact ⟨_,_,hci,hcb,dec.2 h⟩

def checkedBinaryDecisionAt {n} (φ : Formula 3) (u b f t p₀ : Fin n) (vs : Fin 9 → Fin n) : Formula n :=
  .ex (.ex ((pairAt u.succ.succ 1 0).and (
    (condAt nativeLanguage 1 (fun i => (vs i).succ.succ)).and
    ((orderAt nativeLanguage 1 p₀.succ.succ (fun i => (vs i).succ.succ)).and
      (checkedBinaryForceAt φ 1 0 b.succ.succ f.succ.succ t.succ.succ (fun i => (vs i).succ.succ))))))

theorem realize_checkedBinaryDecisionAt {n} (φ : Formula 3) (u b f t p₀ : Fin n) (vs : Fin 9 → Fin n) (ρ : Fin n → A)
    (hv : ρ ∘ vs=d) (p : P₀) (hp : ρ p₀=p.val)
    (a : A₀) (ha : ρ f=a.val) (htp : ρ t=top) :
    realize R (checkedBinaryDecisionAt φ u b f t p₀ vs) ρ ↔
      ∃ q : P₀, ∃ i, ρ u=pair R M q.val i ∧ q≤p ∧
        Force B₀ φ q ![a,ck i,ck (ρ b)] := by
  simp only [checkedBinaryDecisionAt,realize,realize_pairAt_any R M,realize_condAt,realize_orderAt]
  change (∃ q i, ρ u=pair R M q i ∧ realize R nativeLanguage.condition (extend q (ρ ∘ vs)) ∧
    realize R nativeLanguage.below (extend q (extend (ρ p₀) (ρ ∘ vs))) ∧
    realize R (checkedBinaryForceAt φ 1 0 b.succ.succ f.succ.succ t.succ.succ
      (fun j => (vs j).succ.succ)) (extend i (extend q ρ))) ↔ _
  rw [hv,hp]
  constructor
  · rintro ⟨q,i,he,hq,hq',h⟩
    let q' : P₀ := ⟨q,hq⟩
    exact ⟨q',i,he,hq',(realize_checkedBinaryForceAt R M Q G I Inc Act top ht j₀ hj₀ fixedTop
      φ 1 0 b.succ.succ f.succ.succ t.succ.succ (fun j => (vs j).succ.succ)
        (extend i (extend q ρ)) hv q' rfl a ha htp).1 h⟩
  · rintro ⟨q,i,he,hq,h⟩
    exact ⟨q.val,i,he,q.property,hq,(realize_checkedBinaryForceAt R M Q G I Inc Act top ht j₀ hj₀ fixedTop
      φ 1 0 b.succ.succ f.succ.succ t.succ.succ (fun j => (vs j).succ.succ)
        (extend i (extend q.val ρ)) hv q rfl a ha htp).2 h⟩

theorem owned_binary_decisions (φ : Formula 3) (K B : A) (p₀ : P₀) (a : A₀) :
    ∃ H, (∀ q : P₀, ∀ i b,
      ordEdge R M H (pair R M q.val i) b ↔
        R i K ∧ R b B ∧ q≤p₀ ∧ Force B₀ φ q ![a,ck i,ck b]) ∧
      (∀ u b, ordEdge R M H u b → ∃ q : P₀, ∃ i, u=pair R M q.val i) ∧
      sub R H (product R M (product R M Q K) B) := by
  let ν : Fin 12 → A := extend a.val (extend top (extend p₀.val d))
  let vs : Fin 9 → Fin 15 := fun j => ⟨j.val+6,by omega⟩
  let P (u b : A) := ∃ q : P₀, ∃ i, u=pair R M q.val i ∧ q≤p₀ ∧
    Force B₀ φ q ![a,ck i,ck b]
  let syntaxCode : Def R (fun p => ∃ u b, p=pair R M u b ∧ P u b) :=
    ⟨12,.ex (.ex ((pairAt 2 1 0).and (checkedBinaryDecisionAt φ 1 0 3 4 5 vs))),ν,fun p => by
      simp only [realize,realize_pairAt_any R M]
      exact exists_congr (fun u => exists_congr (fun b => and_congr_right (fun _ => by
        exact realize_checkedBinaryDecisionAt R M Q G I Inc Act top ht j₀ hj₀ fixedTop φ 1 0 3 4 5 vs
          (extend b (extend u (extend p ν))) (by funext j; fin_cases j <;> rfl)
          p₀ rfl a rfl rfl)))⟩
  obtain ⟨H,hH,hEnt⟩ := owned_graph_trace R M (product R M Q K) B P syntaxCode
  refine ⟨H,(fun q i b => ?_),(fun u b hb => ?_),?_⟩
  rotate_left 2
  · intro w hw
    obtain ⟨u,b,hu,hb,rfl⟩ := hEnt w hw
    exact (pair_mem_product R M _ _ _ _).2 ⟨hu,hb⟩
  swap
  · obtain ⟨_,_,q,i,h,_,_⟩ := (hH u b).1 hb
    exact ⟨q,i,h⟩
  rw [hH,pair_mem_product R M]
  constructor
  · rintro ⟨⟨_,hi⟩,hb,p,j,he,hp,h⟩
    obtain ⟨e₁,e₂⟩ := pair_inj R M he
    have eq : q=p := Subtype.ext e₁
    subst p j
    exact ⟨hi,hb,hp,h⟩
  · rintro ⟨hi,hb,hq,h⟩
    exact ⟨⟨q.property,hi⟩,hb,q,i,rfl,hq,h⟩

#print axioms owned_binary_decisions
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
