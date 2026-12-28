import KYSyntacticReplacementPool

/-! Replacement value semantics. A bounded output-name pool supplies
actual force-density witnesses. Separation of the corresponding
admitted covering name gives the complete functional range. -/
namespace KaragilaYuan.SyntacticForcingModel
open InternalLos KYGroundModel.GroundOrbit
set_option Elab.async false
set_option maxHeartbeats 490000

universe u v
variable {P : Type u} {H : Type v} [Preorder P] (B : Frame P H)

theorem force_relabel {n m : ℕ} (f : Fin n → Fin m) (φ : Formula n) (p : P) (ρ : Fin m → H) :
    Force B (relabel f φ) p ρ ↔ Force B φ p (ρ ∘ f) := by
  induction φ generalizing m p with
  | eq i j => rfl
  | mem i j => rfl
  | and φ ψ h1 h2 => exact (h1 f p ρ).and (h2 f p ρ)
  | not ψ ih =>
    exact forall_congr' (fun q => imp_congr Iff.rfl (not_congr (ih f q ρ)))
  | ex ψ ih =>
    have env (x : H) : extend x ρ ∘ liftRename f = extend x (ρ ∘ f) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    constructor <;> intro hp q hqp <;> obtain ⟨s,hs,x,hx⟩ := hp q hqp
    · exact ⟨s,hs,x,env x ▸ (ih (liftRename f) s (extend x ρ)).1 hx⟩
    · exact ⟨s,hs,x,(ih (liftRename f) s (extend x ρ)).2 ((env x).symm ▸ hx)⟩

#print axioms force_relabel
end KaragilaYuan.SyntacticForcingModel

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.GroundOrbit (relabel realize_relabel)
open KYForcingNames.Atomic (GenericOver)
open Set
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 580000
set_option linter.style.haveILetI false

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {k : ℕ} (hs : Formula (k+5)) (Q : A) (Z : Tags (A:=A)) (η : Fin k → A)
variable (cov : ChildCover R M Q)
local notation "S" => (codeLanguage hs)
local notation "V" => (codeValues Q Z η)
local notation "Laws" => (code_laws R M hs Q Z η cov)
local notation "P" => (Cond R S V)
local notation "H" => (HSCode R S V)
local notation "B" => (codeFrame R S V Laws)

def coverVars (n : ℕ) : Fin (n+2) → Fin (n+3) := extend 0 (extend 1 (fun i => i.succ.succ.succ))

def outputInside {n : ℕ} (φ : Formula (n+2)) : Formula (n+2) :=
  .ex ((Formula.mem 0 2).and (relabel (coverVars n) φ))

theorem outputInside_iff {X : Type u} (r : X → X → Prop) {n : ℕ} (φ : Formula (n+2))
    (ρ : Fin n → X) (x O : X) :
    realize r (outputInside φ) (extend x (extend O ρ)) ↔
      ∃ y, r y O ∧ realize r φ (extend y (extend x ρ)) := by
  simp only [outputInside,realize,realize_relabel]
  have env (y : X) : extend y (extend x (extend O ρ)) ∘ coverVars n = extend y (extend x ρ) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun _ => rfl) j
  simp only [env]
  rfl

theorem force_outputInside (closed : DescClosed R M hs Q Z η) {n : ℕ} (φ : Formula (n+2))
    (ρ : Fin n → H) (a O : H) (Y : A) (pool : OwnedReplacementPool R M hs Q Z η cov φ ρ a Y)
    (cover : ∀ p : P, ∀ z : H, R z.val Y → MemAtom R S V p z O)
    (p : P) (x : H) (hm : MemAtom R S V p x a) :
    letI := codePreorder R S V Laws
    Force B (.ex φ) p (extend x ρ) → Force B (outputInside φ) p (extend x (extend O ρ)) := by
  letI := codePreorder R S V Laws
  let ll := code_below R hs Q Z η
  let ee := code_eq R M hs Q Z η
  let mm := code_mem R M hs Q Z η
  intro h q hqp
  obtain ⟨s,hs',hsq,r,hr,y,hy,_,he⟩ :=
    (atom_membership_unfold R M Q Z cov p.property).1 ((mm p x a).1 hm) q.val q.property ((ll q p).1 hqp)
  let s' : P := ⟨s,hs'⟩
  have hsq' : s'≤q := (ll s' q).2 hsq
  have hyc : child R M Q y a.val := ⟨r,hr,hy⟩
  let y' : H := ⟨y,closed a y hyc⟩
  have e : EqAtom R S V s' x y' := (ee s' x y').2 he
  have ex : Force B (.ex φ) s' (extend y' ρ) :=
    (force_respect_first B (.ex φ) s' ρ e).1 (force_mono B (.ex φ) _ (hsq'.trans hqp) h)
  obtain ⟨w,hws,z₀,hz₀⟩ := ex s' le_rfl
  obtain ⟨u,z,hz,hus,hφ⟩ := pool s' y' hyc ⟨w,z₀,hws,hz₀⟩
  have eu := (Laws).eqMono u s' x y' hus e
  have env₁ (i : Fin (n+2)) : (B).eqF u ((extend z (extend x ρ)) i) ((extend z (extend y' ρ)) i) := by
    refine Fin.cases ((Laws).eqRefl u z) (fun j => ?_) i
    exact Fin.cases eu (fun j' => (Laws).eqRefl u (ρ j')) j
  have env₂ : extend z (extend x (extend O ρ)) ∘ coverVars n = extend z (extend x ρ) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun _ => rfl) j
  refine ⟨u,hus.trans hsq',z,cover u z hz,?_⟩
  apply (force_relabel B (coverVars n) φ u _).2
  rw [env₂]
  exact (force_respect_env B φ u env₁).2 hφ

def rangeFormula {n : ℕ} (φ : Formula (n+2)) : Formula (n+2) :=
  .ex ((Formula.mem 0 2).and
    (relabel (extend 1 (extend 0 (fun i : Fin n => i.succ.succ.succ))) φ))

theorem rangeFormula_iff {X : Type u} (r : X → X → Prop) {n : ℕ} (φ : Formula (n+2))
    (ρ : Fin n → X) (z a : X) :
    realize r (rangeFormula φ) (extend z (extend a ρ)) ↔
      ∃ y, r y a ∧ realize r φ (extend z (extend y ρ)) := by
  simp only [rangeFormula,realize,realize_relabel]
  have env (y : X) : extend y (extend z (extend a ρ)) ∘
      extend 1 (extend 0 (fun i : Fin n => i.succ.succ.succ)) = extend z (extend y ρ) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun _ => rfl) j
  simp only [env]
  rfl

theorem generic_replacement_of_collected_covers (closed : DescClosed R M hs Q Z η)
    (F : Set P) (hF : @GenericOver P (codePreorder R S V Laws) (@obligations P H (codePreorder R S V Laws) B) F)
    {n : ℕ} (φ : Formula (n+2)) (ρ : Fin n → H)
    (pools : ∀ a : H, ∃ Y, ∃ O : H, OwnedReplacementPool R M hs Q Z η cov φ ρ a Y ∧
      ∀ p : P, ∀ z : H, R z.val Y → MemAtom R S V p z O)
    (separate : ∀ a : H,
      letI := codePreorder R S V Laws
      realize (genericMem B F hF) (ZFSyntax.axSeparation (rangeFormula φ))
        (classOf B F hF ∘ extend a ρ)) :
    letI := codePreorder R S V Laws
    realize (genericMem B F hF) (ZFSyntax.axReplacement φ) (classOf B F hF ∘ ρ) := by
  letI := codePreorder R S V Laws
  let mem := genericMem B F hF
  let cl := classOf B F hF
  let τ := cl ∘ ρ
  have env₁ (x : H) : cl ∘ extend x ρ = extend (cl x) τ :=
    funext (fun i => Fin.cases rfl (fun _ => rfl) i)
  have env₂ (x O : H) : cl ∘ extend x (extend O ρ) = extend (cl x) (extend (cl O) τ) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun _ => rfl) j
  apply (realize_axReplacement mem φ τ).2
  intro a'
  refine Quotient.inductionOn a' (fun a => ?_)
  intro unique
  obtain ⟨Y,O,pool,cover⟩ := pools a
  have hSep := (realize_axSeparation mem (rangeFormula φ) (cl ∘ extend a ρ)).1 (separate a) (cl O)
  rw [env₁ a] at hSep
  obtain ⟨t,ht⟩ := hSep
  refine ⟨t,fun z => ?_⟩
  refine (ht z).trans ⟨fun h => (rangeFormula_iff mem φ τ z (cl a)).1 h.2,?_⟩
  rintro ⟨x,hx,hz⟩
  have hOut : mem z (cl O) := by
    revert hx hz
    refine Quotient.inductionOn x (fun x hx hz => ?_)
    obtain ⟨p,hp,hm⟩ := (class_mem B F hF x a).1 hx
    have his : realize mem (.ex φ) (cl ∘ extend x ρ) := by
      rw [env₁ x]
      exact ⟨z,hz⟩
    obtain ⟨q,hq,hh⟩ := (truth B F hF (.ex φ) _).2 his
    obtain ⟨s,hsF,hsp,hsq⟩ := hF.directed hp hq
    have hIn := force_outputInside R M hs Q Z η cov closed φ ρ a O Y pool cover s x
      ((Laws).memMono s p x a hsp hm) (force_mono B (.ex φ) _ hsq hh)
    have r := (truth B F hF (outputInside φ) (extend x (extend O ρ))).1 ⟨s,hsF,hIn⟩
    rw [env₂ x O] at r
    obtain ⟨y,hy,hv⟩ := (outputInside_iff mem φ τ (cl x) (cl O)).1 r
    obtain ⟨z₀,_,hz₀⟩ := unique (cl x) hx
    exact ((hz₀ z hz).trans (hz₀ y hv).symm).symm ▸ hy
  exact ⟨hOut,(rangeFormula_iff mem φ τ z (cl a)).2 ⟨x,hx,hz⟩⟩

#print axioms force_outputInside
#print axioms generic_replacement_of_collected_covers
end KaragilaYuan.SyntacticForcingModel.InternalAtomic
