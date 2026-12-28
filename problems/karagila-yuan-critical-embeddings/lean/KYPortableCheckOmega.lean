import KYPortableCheckFaithful

set_option Elab.async false
set_option maxHeartbeats 2300000

/-! The original §5 index set is the whole internal ω, including
nonstandard indices. The literal check name for ω is exactly the
symmetric model's ω, not merely its externally standard cut. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundDischarge
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem omega_zero_or_succ (a : A) (ha : R a (InternalOmega.omega R M)) :
    a=InternalOmega.zero R M ∨ ∃ b, R b (InternalOmega.omega R M) ∧
      a=InternalOmega.succ R M b := by
  let φ : InternalZF.Def R (fun a => a=InternalOmega.zero R M ∨
      ∃ b, R b (InternalOmega.omega R M) ∧ a=InternalOmega.succ R M b) :=
    ⟨2,Axioms.disj (.eq 0 1) (.ex ((Formula.mem 0 3).and (InternalOmega.successorAt 0 1))),
      ![InternalOmega.zero R M,InternalOmega.omega R M],fun a => by
      simp only [Axioms.realize_disj,realize,InternalOmega.realize_successorAt R M]; rfl⟩
  exact InternalOmega.induction_def R M φ (.inl rfl) (fun b hb _ => .inr ⟨b,hb,rfl⟩) a ha

theorem omega_agrees_of_exact_members {B : Type u} (S : B → B → Prop) (N : WModelOfZF S)
    (j : A → B) (cover : ∀ x y, S y (j x) ↔ ∃ b, R b x ∧ y=j b) :
    j (InternalOmega.omega R M)=InternalOmega.omega S N := by
  let z := InternalOmega.zero R M
  let O := InternalOmega.omega R M
  let W := InternalOmega.omega S N
  have jZero : j z=InternalOmega.zero S N := by
    apply ext S N
    intro x
    exact ((cover z x).trans ⟨by rintro ⟨b,hb,_⟩; exact (InternalOmega.not_mem_zero R M b hb).elim,
      fun h => (InternalOmega.not_mem_zero S N x h).elim⟩)
  have jSucc (a : A) : j (InternalOmega.succ R M a)=InternalOmega.succ S N (j a) := by
    apply ext S N
    intro x
    rw [cover,InternalOmega.mem_succ S N]
    constructor
    · rintro ⟨b,hb,rfl⟩
      rcases (InternalOmega.mem_succ R M a b).mp hb with e|h
      · exact .inl (congrArg j e)
      · exact .inr ((cover a (j b)).mpr ⟨b,h,rfl⟩)
    · rintro (rfl|h)
      · exact ⟨a,(InternalOmega.mem_succ R M a a).mpr (.inl rfl),rfl⟩
      · obtain ⟨b,hb,e⟩ := (cover a x).mp h
        exact ⟨b,(InternalOmega.mem_succ R M a b).mpr (.inr hb),e⟩
  have hInd : InternalOmega.Inductive S N (j O) := by
    refine ⟨jZero ▸ (cover O (j z)).mpr ⟨z,(InternalOmega.omega_inductive R M).1,rfl⟩,?_⟩
    intro x hx
    obtain ⟨b,hb,rfl⟩ := (cover O x).mp hx
    exact jSucc b ▸ (cover O (j (InternalOmega.succ R M b))).mpr
      ⟨InternalOmega.succ R M b,(InternalOmega.omega_inductive R M).2 b hb,rfl⟩
  apply ext S N
  intro y
  refine ⟨?_,fun h => (InternalOmega.mem_omega S N y).mp h _ hInd⟩
  intro hy
  by_contra hn
  let ψ : InternalZF.Def S (fun u => ¬ S u W) :=
    ⟨1,.not (.mem 0 1),fun _ => W,fun _ => Iff.rfl⟩
  let D := InternalZF.sep S N (j O) ψ
  have d (u : B) : S u D ↔ S u (j O) ∧ ¬ S u W := mem_sep S N (j O) ψ u
  obtain ⟨u,hu,hmin⟩ := (Axioms.realize_axFoundation S).mp (N _ .foundation) D ⟨y,(d y).mpr ⟨hy,hn⟩⟩
  obtain ⟨huO,huW⟩ := (d u).mp hu
  obtain ⟨a,ha,rfl⟩ := (cover O u).mp huO
  rcases omega_zero_or_succ R M a ha with he|⟨b,hb,he⟩
  · exact huW ((congrArg j he).trans jZero ▸ (InternalOmega.omega_inductive S N).1)
  · have hba : S (j b) (j a) := (cover a (j b)).mpr
      ⟨b,he.symm ▸ (InternalOmega.mem_succ R M b b).mpr (.inl rfl),rfl⟩
    have hbo : S (j b) (j O) := (cover O (j b)).mpr ⟨b,hb,rfl⟩
    have hbW : S (j b) W := by
      by_contra nh
      exact hmin (j b) hba ((d (j b)).mpr ⟨hbo,nh⟩)
    have ja : j a=InternalOmega.succ S N (j b) := (congrArg j he).trans (jSucc b)
    exact huW (ja.symm ▸ (InternalOmega.omega_inductive S N).2 (j b) hbW)

variable (Q G I Inc Act top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)

theorem literalCheck_eval_injective (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
    (i : A) (hi : R i I) (hg : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F) :
    Function.Injective (fun x => classOf B₀ F hF (literalCheck R M Q G I Inc Act top ht i hi hg x)) := by
  intro a b he
  let ck := literalCheck R M Q G I Inc Act top ht i hi hg
  obtain ⟨p,_,hp⟩ := (classOf_eq B₀ F hF (ck a) (ck b)).mp he
  exact atom_eq_check R M (canonicalTags R M) ht htop
    (literalCheck_exact R M Q G I Inc Act top ht i hi hg a)
    (literalCheck_exact R M Q G I Inc Act top ht i hi hg b) p.property
    ((code_eq R M nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,z₀] p (ck a) (ck b)).mp hp)

theorem literalCheck_omega_index (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
    (i : A) (hi : R i I) (hg : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (N : WModelOfZF (genericMem B₀ F hF)) :
    ∃ E : {a : A // R a (InternalOmega.omega R M)} ≃
      Index (genericMem B₀ F hF) (InternalOmega.omega (genericMem B₀ F hF) N),
      ∀ a, (E a).val=classOf B₀ F hF (literalCheck R M Q G I Inc Act top ht i hi hg a.val) := by
  let j (a : A) := classOf B₀ F hF (literalCheck R M Q G I Inc Act top ht i hi hg a)
  have cover := literalCheck_eval_members R M Q G I Inc Act top ht htop i hi hg F hF meet
  have omegaEq := omega_agrees_of_exact_members R M (genericMem B₀ F hF) N j cover
  let f (a : {a : A // R a (InternalOmega.omega R M)}) :
      Index (genericMem B₀ F hF) (InternalOmega.omega (genericMem B₀ F hF) N) :=
    ⟨j a.val,omegaEq ▸ (cover (InternalOmega.omega R M) (j a.val)).mpr ⟨a.val,a.property,rfl⟩⟩
  have inj := literalCheck_eval_injective R M Q G I Inc Act top ht htop i hi hg F hF
  have hInj : Function.Injective f := fun a b h => Subtype.ext (inj (congrArg Subtype.val h))
  have hSurj : Function.Surjective f := by
    intro b
    have hb : genericMem B₀ F hF b.val (j (InternalOmega.omega R M)) := omegaEq.symm ▸ b.property
    obtain ⟨a,ha,he⟩ := (cover (InternalOmega.omega R M) b.val).mp hb
    exact ⟨⟨a,ha⟩,Subtype.ext he.symm⟩
  exact ⟨Equiv.ofBijective f ⟨hInj,hSurj⟩,fun _ => rfl⟩

#print axioms literalCheck_omega_index
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
