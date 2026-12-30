import KYCor26HomogeneousConditions
import KYOriginal33CheckedDecision

/-! Native forcing for a fixed formula with one checked ground input.
Both signs give actual sets of condition/input pairs in the ground. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩
variable (ht : R top Q) (j₀ : A) (hj₀ : R j₀ I)
variable (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ fixedTop

def checkedUnaryForceAt {n} (φ : Formula 2)
    (q x a t : Fin n) (v : Fin 9 → Fin n) : Formula n :=
  .ex ((checkAt t.succ x.succ 0).and
    (compile nativeLanguage φ q.succ ![a.succ,0] (fun j => (v j).succ)))

theorem realize_checkedUnaryForceAt {n} (φ : Formula 2)
    (q x a t : Fin n) (v : Fin 9 → Fin n) (ρ : Fin n → A)
    (hv : ρ ∘ v=d) (p : P₀) (hp : ρ q=p.val) (b : A₀) (hb : ρ a=b.val) (hT : ρ t=top) :
    realize R (checkedUnaryForceAt φ q x a t v) ρ ↔ Force B₀ φ p ![b,ck (ρ x)] := by
  simp only [checkedUnaryForceAt,realize,realize_checkAt R]
  change (∃ y, Check R (ρ t) (ρ x) y ∧
    realize R (compile nativeLanguage φ q.succ ![a.succ,0] (fun j => (v j).succ)) (extend y ρ)) ↔ _
  rw [hT]
  have hcx := literalCheck_exact R M Q G I Inc Act top ht j₀ hj₀ fixedTop (ρ x)
  have dec := compile_correct R nativeLanguage d Laws φ q.succ ![a.succ,0]
    (fun j => (v j).succ) (extend (ck (ρ x)).val ρ) hv p hp (![b,ck (ρ x)] : Fin 2 → A₀)
    (by intro k; fin_cases k; exact hb; rfl)
  constructor
  · rintro ⟨y,hy,h⟩
    rw [check_unique R M hy hcx] at h
    exact dec.1 h
  · intro h
    exact ⟨_,hcx,dec.2 h⟩

theorem owned_unary_decisions (K : A) (φ : Formula 2) (a : A₀) :
    ∃ T, ∀ (p : P₀) (x : A),
      ordEdge R M T p.val x ↔ R x K ∧ Force B₀ φ p ![a,ck x] := by
  let ν : Fin 11 → A := extend a.val (extend top d)
  let v : Fin 9 → Fin 14 := fun j => ⟨j.val+5,by omega⟩
  let holds (q x : A) : Prop := ∃ p : P₀, q=p.val ∧ Force B₀ φ p ![a,ck x]
  let ψ : Def R (fun s => ∃ q x, s=pair R M q x ∧ holds q x) :=
    ⟨11,.ex (.ex ((pairAt 2 1 0).and ((condAt nativeLanguage 1 v).and
      (checkedUnaryForceAt φ 1 0 3 4 v)))),ν,fun s => by
      simp only [realize,realize_pairAt_any R M,realize_condAt]
      refine exists_congr fun q => exists_congr fun x => and_congr_right fun _ => ?_
      change ((realize R nativeLanguage.condition (extend q ((extend x (extend q (extend s ν))) ∘ v))) ∧
        realize R (checkedUnaryForceAt φ 1 0 3 4 v) (extend x (extend q (extend s ν)))) ↔ holds q x
      have e : extend x (extend q (extend s ν)) ∘ v=d := by
        funext j; fin_cases j <;> rfl
      rw [e]
      constructor
      · rintro ⟨hq,h⟩
        let p : P₀ := ⟨q,hq⟩
        exact ⟨p,rfl,(realize_checkedUnaryForceAt R M Q G I Inc Act top ht j₀ hj₀ fixedTop
          φ 1 0 3 4 v _ e p rfl a rfl rfl).1 h⟩
      · rintro ⟨p,rfl,h⟩
        exact ⟨p.property,(realize_checkedUnaryForceAt R M Q G I Inc Act top ht j₀ hj₀ fixedTop
          φ 1 0 3 4 v _ (by funext j; fin_cases j <;> rfl) p rfl a rfl rfl).2 h⟩⟩
  obtain ⟨T,hT,_⟩ := owned_graph_trace R M Q K holds ψ
  refine ⟨T,fun p x => (hT p.val x).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,hx,p',he,h⟩
    exact ⟨hx,(show p'=p from Subtype.ext he.symm) ▸ h⟩
  · rintro ⟨hx,h⟩
    exact ⟨p.property,hx,p,rfl,h⟩

theorem small_native_decides_on_old_large {K U b J : A}
    (hU : PortableMeasure.CompleteMeasure R M K U) (hb : R b K)
    (num : CodedInjection R M Q b J)
    (φ : Formula 2) (a : A₀)
    (F : Set P₀) (f : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y) :
    ∃ S, R S U ∧
      ((∀ i, R i S → realize (genericMem B₀ F f) φ (classOf B₀ F f ∘ ![a,ck i])) ∨
       (∀ i, R i S → ¬ realize (genericMem B₀ F f) φ (classOf B₀ F f ∘ ![a,ck i]))) := by
  obtain ⟨P,hP⟩ := owned_unary_decisions R M Q G I Inc Act top ht j₀ hj₀ fixedTop K φ a
  obtain ⟨N,hN⟩ := owned_unary_decisions R M Q G I Inc Act top ht j₀ hj₀ fixedTop K (.not φ) a
  have dec (q : A) (hq : R q Q) (i : A) (hi : R i K) :
      ∃ p, R p Q ∧ sub R q p ∧
        (PortableMeasure.edge R M P p i ∨ PortableMeasure.edge R M N p i) := by
    let q' : P₀ := ⟨q,hq⟩
    obtain ⟨p,hpq,h⟩ := decision_dense B₀ φ ![a,ck i] q' q' le_rfl
    refine ⟨p.val,p.property,(realize_subAt R 1 0 _).1 hpq,?_⟩
    exact h.elim (fun h => .inl ((hP p i).2 ⟨hi,h⟩)) (fun h => .inr ((hN p i).2 ⟨hi,h⟩))
  obtain ⟨D,hD,dense⟩ := PortableMeasure.small_owned_homogeneous_dense R M hU hb num dec
  obtain ⟨p,hp,hpD⟩ := meet D (fun q => by
    obtain ⟨r,hr,hrq,hrD⟩ := dense q.val q.property
    exact ⟨⟨r,hr⟩,(realize_subAt R 1 0 _).2 hrq,hrD⟩)
  obtain ⟨S,hS,h⟩ := ((hD p.val).1 hpD).2
  exact ⟨S,hS,h.elim
    (fun h => .inl (fun i hi => (truth B₀ F f φ ![a,ck i]).1 ⟨p,hp,((hP p i).1 (h i hi)).2⟩))
    (fun h => .inr (fun i hi => (truth B₀ F f (.not φ) ![a,ck i]).1 ⟨p,hp,((hN p i).1 (h i hi)).2⟩))⟩

#print axioms owned_unary_decisions
#print axioms small_native_decides_on_old_large
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
