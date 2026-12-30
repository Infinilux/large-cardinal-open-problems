import KYSyntacticSeparationRoot

/-! Semantics of a literal strengthened Separation root. Only membership
in the already fixed name pool has to be checked for the constructed
root. Correctness uses ordinary logical density, not an additional
genericity premise for arbitrary external families. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax InternalFoundation
open InternalZF
open KYForcingNames.Atomic (DenseBelow GenericOver)
open Set
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 350000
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

theorem force_separation_membership (closed : DescClosed R M hs Q Z η)
    {n : ℕ} (φ : Formula (n+1)) (ρ : Fin n → H) (a t : H)
    (ht : ∀ u, R u t.val ↔ SeparationCell R M hs Q Z η cov φ ρ a u) (p : P) (x : H) :
    letI := codePreorder R S V Laws
    MemAtom R S V p x t ↔ MemAtom R S V p x a ∧ Force B φ p (extend x ρ) := by
  letI := codePreorder R S V Laws
  let ee := code_eq R M hs Q Z η
  let mm := code_mem R M hs Q Z η
  let ll := code_below R hs Q Z η
  let reg := code_atomicRegular R M Q Z cov hs η
  constructor
  · intro hp
    have D : DenseBelow {q : P | MemAtom R S V q x a ∧ Force B φ q (extend x ρ)} p := by
      intro q hqp
      obtain ⟨s,hs',hsq,r,hr,y,hy,hsr,he⟩ :=
        (atom_membership_unfold R M Q Z cov p.property).1 ((mm p x t).1 hp) q.val q.property ((ll q p).1 hqp)
      let s' : P := ⟨s,hs'⟩
      let r' : P := ⟨r,hr⟩
      let y' : H := ⟨y,closed t y ⟨r,hr,hy⟩⟩
      obtain ⟨v,hv,hrv,hf⟩ := (separation_root_entries R M hs Q Z η cov φ ρ a ht r' y').1 hy
      have hsr' : s'≤r' := (ll s' r').2 hsr
      have hsv : s'≤v := hsr'.trans hrv
      have hm : MemAtom R S V s' y' a := (mm s' y' a).2
        (edge_forces_mem R M Q Z cov v.property hs' ((ll s' v).1 hsv) hv)
      have he' : EqAtom R S V s' x y' := (ee s' x y').2 he
      exact ⟨s',(ll s' q).2 hsq,
        (Laws).memRespect s' y' x a a ((Laws).eqSymm s' x y' he') ((Laws).eqRefl s' a) hm,
        (force_respect_first B φ s' ρ he').2 (force_mono B φ _ hsr' hf)⟩
    exact ⟨reg.mem p x a (fun q hq => by
        obtain ⟨s,hs,hm,_⟩ := D q hq
        exact ⟨s,hs,hm⟩),
      force_regular B reg φ p _ (fun q hq => by
        obtain ⟨s,hs,_,hf⟩ := D q hq
        exact ⟨s,hs,hf⟩)⟩
  · rintro ⟨hm,hf⟩
    apply reg.mem p x t
    intro q hqp
    obtain ⟨s,hs',hsq,r,hr,y,hy,hsr,he⟩ :=
      (atom_membership_unfold R M Q Z cov p.property).1 ((mm p x a).1 hm) q.val q.property ((ll q p).1 hqp)
    let s' : P := ⟨s,hs'⟩
    let r' : P := ⟨r,hr⟩
    let y' : H := ⟨y,closed a y ⟨r,hr,hy⟩⟩
    have hsq' : s'≤q := (ll s' q).2 hsq
    have he' : EqAtom R S V s' x y' := (ee s' x y').2 he
    have hf' := (force_respect_first B φ s' ρ he').1 (force_mono B φ _ (hsq'.trans hqp) hf)
    have ht' := (separation_root_entries R M hs Q Z η cov φ ρ a ht s' y').2
      ⟨r',hy,(ll s' r').2 hsr,hf'⟩
    have hmy : MemAtom R S V s' y' t := (mm s' y' t).2
      (edge_forces_mem R M Q Z cov hs' hs' (fun _ hz => hz) ht')
    exact ⟨s',hsq',(Laws).memRespect s' y' x t t ((Laws).eqSymm s' x y' he') ((Laws).eqRefl s' t) hmy⟩

theorem generic_separation_of_admitted_roots (closed : DescClosed R M hs Q Z η)
    (F : Set P) (hF : @GenericOver P (codePreorder R S V Laws) (@obligations P H (codePreorder R S V Laws) B) F)
    {n : ℕ} (φ : Formula (n+1)) (ρ : Fin n → H)
    (root : ∀ a : H, ∃ t : H, ∀ u, R u t.val ↔ SeparationCell R M hs Q Z η cov φ ρ a u) :
    letI := codePreorder R S V Laws
    realize (genericMem B F hF) (ZFSyntax.axSeparation φ) (classOf B F hF ∘ ρ) := by
  letI := codePreorder R S V Laws
  apply (ZFSyntax.realize_axSeparation _ _ _).2
  intro a'
  refine Quotient.inductionOn a' (fun a => ?_)
  obtain ⟨t,ht⟩ := root a
  refine ⟨classOf B F hF t,fun x' => Quotient.inductionOn x' (fun x => ?_)⟩
  change genericMem B F hF (classOf B F hF x) (classOf B F hF t) ↔
    genericMem B F hF (classOf B F hF x) (classOf B F hF a) ∧
    realize (genericMem B F hF) φ (extend (classOf B F hF x) (classOf B F hF ∘ ρ))
  have env : classOf B F hF ∘ extend x ρ = extend (classOf B F hF x) (classOf B F hF ∘ ρ) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [← env,← truth B F hF, class_mem, class_mem]
  constructor
  · rintro ⟨p,hp,h⟩
    have hh := (force_separation_membership R M hs Q Z η cov closed φ ρ a t ht p x).1 h
    exact ⟨⟨p,hp,hh.1⟩,⟨p,hp,hh.2⟩⟩
  · rintro ⟨⟨p,hp,hm⟩,⟨q,hq,hφ⟩⟩
    obtain ⟨s,hsF,hsp,hsq⟩ := hF.directed hp hq
    exact ⟨s,hsF,(force_separation_membership R M hs Q Z η cov closed φ ρ a t ht s x).2
      ⟨(Laws).memMono s p x a hsp hm,force_mono B φ _ hsq hφ⟩⟩

#print axioms force_separation_membership
#print axioms generic_separation_of_admitted_roots
end KaragilaYuan.SyntacticForcingModel.InternalAtomic
