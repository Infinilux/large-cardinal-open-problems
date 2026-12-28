import KYSyntacticAtomEquivariance

/-! Standard formula equivariance follows from actual atom equivariance,
not an assumed forcing symmetry axiom. The two sides can be related
without choosing a particular representative of a moved name. -/
namespace KaragilaYuan.SyntacticForcingModel
open InternalLos
set_option Elab.async false
set_option maxHeartbeats 600000

universe u v
variable {P : Type u} {H : Type v} [Preorder P] (B : Frame P H)

structure RelatedAction (cp : P → P → Prop) (nm : H → H → Prop) : Prop where
  send : ∀ p, ∃ p', cp p p'
  receive : ∀ p', ∃ p, cp p p'
  below : ∀ p p' q q', cp p p' → cp q q' → (p≤q ↔ p'≤q')
  sendName : ∀ x, ∃ x', nm x x'
  receiveName : ∀ x', ∃ x, nm x x'
  eq : ∀ p p' a a' b b', cp p p' → nm a a' → nm b b' → (B.eqF p a b ↔ B.eqF p' a' b')
  mem : ∀ p p' a a' b b', cp p p' → nm a a' → nm b b' → (B.memF p a b ↔ B.memF p' a' b')

theorem force_related {cp : P → P → Prop} {nm : H → H → Prop} (h : RelatedAction B cp nm)
    {n : ℕ} (φ : Formula n) (p p' : P) (hp : cp p p') (ρ σ : Fin n → H)
    (hm : ∀ i, nm (ρ i) (σ i)) : Force B φ p ρ ↔ Force B φ p' σ := by
  induction φ generalizing p p' with
  | eq i j => exact h.eq p p' _ _ _ _ hp (hm i) (hm j)
  | mem i j => exact h.mem p p' _ _ _ _ hp (hm i) (hm j)
  | and φ ψ ih₁ ih₂ => exact (ih₁ p p' hp ρ σ hm).and (ih₂ p p' hp ρ σ hm)
  | not ψ ih =>
    constructor
    · intro hf q' hq' hF
      obtain ⟨q,hq⟩ := h.receive q'
      exact hf q ((h.below q q' p p' hq hp).2 hq') ((ih q q' hq ρ σ hm).2 hF)
    · intro hf q hq hF
      obtain ⟨q',hq'⟩ := h.send q
      exact hf q' ((h.below q q' p p' hq' hp).1 hq) ((ih q q' hq' ρ σ hm).1 hF)
  | ex ψ ih =>
    constructor
    · intro hf q' hq'
      obtain ⟨q,hq⟩ := h.receive q'
      obtain ⟨r,hr,x,hF⟩ := hf q ((h.below q q' p p' hq hp).2 hq')
      obtain ⟨r',hr'⟩ := h.send r
      obtain ⟨x',hx⟩ := h.sendName x
      exact ⟨r',(h.below r r' q q' hr' hq).1 hr,x',
        (ih r r' hr' (extend x ρ) (extend x' σ) (Fin.cases hx hm)).1 hF⟩
    · intro hf q hq
      obtain ⟨q',hq'⟩ := h.send q
      obtain ⟨r',hr',x',hF⟩ := hf q' ((h.below q q' p p' hq' hp).1 hq)
      obtain ⟨r,hr⟩ := h.receive r'
      obtain ⟨x,hx⟩ := h.receiveName x'
      exact ⟨r,(h.below r r' q q' hr hq').2 hr',x,
        (ih r r' hr (extend x ρ) (extend x' σ) (Fin.cases hx hm)).2 hF⟩

#print axioms force_related
end KaragilaYuan.SyntacticForcingModel

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
open InternalLos KYGroundModel ZFSyntax
set_option Elab.async false
set_option maxHeartbeats 650000
set_option linter.style.haveILetI false

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {k : ℕ} (hs : Formula (k+5)) (Q : A) (Z : Tags (A:=A)) (η : Fin k → A)
variable (cov : ChildCover R M Q) (Act g z : A)
local notation "S" => (codeLanguage hs)
local notation "V" => (codeValues Q Z η)
local notation "Laws" => (code_laws R M hs Q Z η cov)
local notation "P" => (Cond R S V)
local notation "H" => (HSCode R S V)
local notation "B" => (codeFrame R S V Laws)

/-- A source move must act bijectively on the precise guard (for the
native guard this comes from support conjugation and inverse moves). -/
structure ActsOnCodes : Prop where
  send : ∀ x : H, ∃ y : H, Moves R M Q Act g z x.val y.val
  receive : ∀ y : H, ∃ x : H, Moves R M Q Act g z x.val y.val

theorem actual_related_action (I : ConditionIso R M Q Act g)
    (J : ActsOnCodes R M hs Q Z η Act g z) :
    letI := codePreorder R S V Laws
    RelatedAction B (fun p q : P => CondMove R M Act g p.val q.val)
      (fun x y : H => Moves R M Q Act g z x.val y.val) := by
  letI := codePreorder R S V Laws
  let ll := code_below R hs Q Z η
  let ee := code_eq R M hs Q Z η
  let mm := code_mem R M hs Q Z η
  refine ⟨?_,?_,?_,J.send,J.receive,?_,?_⟩
  · intro p
    obtain ⟨q,hq,h⟩ := I.send p.val p.property
    exact ⟨⟨q,hq⟩,h⟩
  · intro q
    obtain ⟨p,hp,h⟩ := I.receive q.val q.property
    exact ⟨⟨p,hp⟩,h⟩
  · intro p p' q q' hp hq
    exact (ll p q).trans ((I.order p.val p'.val q.val q'.val p.property p'.property
      q.property q'.property hp hq).trans (ll p' q').symm)
  · intro p p' a a' b b' hp ha hb
    exact (ee p a b).trans ((atom_equivariant_native R M Q Act g z Z cov I a.val b.val
      a'.val b'.val p.val p'.val p.property p'.property hp ha hb).1.trans (ee p' a' b').symm)
  · intro p p' a a' b b' hp ha hb
    exact (mm p a b).trans ((atom_equivariant_native R M Q Act g z Z cov I a.val b.val
      a'.val b'.val p.val p'.val p.property p'.property hp ha hb).2.1.trans (mm p' a' b').symm)

theorem actual_force_equivariant (I : ConditionIso R M Q Act g)
    (J : ActsOnCodes R M hs Q Z η Act g z)
    {n : ℕ} (φ : Formula n) (p p' : P) (hp : CondMove R M Act g p.val p'.val)
    (ρ σ : Fin n → H) (hn : ∀ i, Moves R M Q Act g z (ρ i).val (σ i).val) :
    letI := codePreorder R S V Laws
    Force B φ p ρ ↔ Force B φ p' σ := by
  letI := codePreorder R S V Laws
  exact force_related B (actual_related_action R M hs Q Z η cov Act g z I J) φ p p' hp ρ σ hn

#print axioms actual_force_equivariant
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
