import KYFiniteOrbitNameGuard
import KYStandardGroundDense

set_option Elab.async false
set_option maxHeartbeats 1500000

/-! Evaluate the actual top-labelled orbit root in the same term
quotient as the rest of §5. All additional equality witness sets are
internally coded, so no further generic filter is assumed. -/

namespace KaragilaYuan.SyntacticForcingModel

open InternalLos KYGroundModel GroundDischarge GroundHS
open GroundOrbit (relabel realize_relabel)
open KYForcingNames.Atomic (DenseBelow GenericOver globalize)
open scoped Classical

universe u
variable {P : Type u} {A : Type u} [Preorder P]

def orbitEqWitness (B : Frame P A) (child : A → Prop) (a : A) : Set P :=
  {p | ∃ b, child b ∧ B.eqF p a b}

theorem top_root_quotient_eval (B : Frame P A) (F : Set P) (hF : GenericOver (obligations B) F)
    (x : A) (child : A → Prop)
    (hDense : ∀ p a, B.memF p a x ↔ DenseBelow (orbitEqWitness B child a) p)
    (hChildF : GenericOver (Set.range (orbitEqWitness B child)) F)
    (z : GenericModel B F hF) :
    genericMem B F hF z (classOf B F hF x) ↔
      ∃ b, child b ∧ z=classOf B F hF b := by
  refine Quotient.inductionOn z ?_
  intro a
  change genericMem B F hF (classOf B F hF a) (classOf B F hF x) ↔ _
  rw [class_mem]
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨q,hq,_,b,hb,hQ⟩ := hChildF.meet p hp (orbitEqWitness B child a)
      ⟨a,rfl⟩ ((hDense p a).mp hm)
    exact ⟨b,hb,(classOf_eq B F hF a b).mpr ⟨q,hq,hQ⟩⟩
  · rintro ⟨b,hb,hEq⟩
    obtain ⟨q,hq,he⟩ := (classOf_eq B F hF a b).mp hEq
    exact ⟨q,hq,(hDense q a).mpr (fun r hr => ⟨r,le_rfl,b,hb,B.eqMono hr he⟩)⟩

section Ground
variable {W : Type u} (R : W → W → Prop) {k : ℕ} (L : CodeLanguage k) (d : Fin k → W)
variable [hL : Fact (CodeLaws R L d)]
local notation "P₀" => Cond R L d
local notation "A₀" => HSCode R L d
local notation "B₀" => codeFrame R L d hL.out
local instance : Preorder P₀ := codePreorder R L d hL.out

theorem groundDef_orbitEqWitness {n : ℕ} (φ : Formula (n+1)) (ρ : Fin n → W)
    (a : A₀) :
    GroundDef R L d (orbitEqWitness B₀ (fun b => realize R φ (extend b.val ρ)) a) := by
  let σ := Fin.append (extend a.val ρ) d
  let vars (i : Fin k) : Fin ((n+1)+k+2) := (i.natAdd (n+1)).succ.succ
  let w (i : Fin n) : Fin ((n+1)+k+2) := (i.succ.castAdd k).succ.succ
  let apos : Fin ((n+1)+k+2) := ((0 : Fin (n+1)).castAdd k).succ.succ
  let ψ : Formula ((n+1)+k+1) :=
    .ex ((hsAt L 0 vars).and ((relabel (extend 0 w) φ).and (eqAt L 1 apos 0 vars)))
  refine ⟨(n+1)+k,ψ,σ,fun p => ?_⟩
  have hv (b : W) : extend b (extend p.val σ) ∘ vars=d := by
    funext j
    change σ (j.natAdd (n+1))=d j
    exact Fin.append_right (extend a.val ρ) d j
  have ha (b : W) : extend b (extend p.val σ) apos=a.val := by
    change σ ((0 : Fin (n+1)).castAdd k)=a.val
    exact Fin.append_left (extend a.val ρ) d _
  have he (b : W) : extend b (extend p.val σ) ∘ extend 0 w=extend b ρ := by
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    change σ (i.succ.castAdd k)=ρ i
    exact Fin.append_left (extend a.val ρ) d i.succ
  change (∃ b : A₀, realize R φ (extend b.val ρ) ∧ EqAtom R L d p a b) ↔
    realize R ψ (extend p.val σ)
  simp only [ψ,realize,realize_hsAt,realize_relabel,realize_eqAt]
  constructor
  · rintro ⟨b,hb,heq⟩
    refine ⟨b.val,?_,?_,?_⟩
    · rw [hv]
      exact b.property
    · rwa [he]
    · rwa [hv,ha]
  · rintro ⟨b,hb,hφ,heq⟩
    rw [hv] at hb
    rw [he] at hφ
    rw [hv,ha] at heq
    exact ⟨⟨b,hb⟩,hφ,heq⟩

theorem top_root_eval_of_code_ground {n : ℕ}
    (ZF : ZFSyntax.WModelOfZF R) (Q : W) (complete : ∀ p : P₀, R p.val Q)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : W, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (x : A₀) (φ : Formula (n+1)) (ρ : Fin n → W)
    (hDense : ∀ p a, (B₀).memF p a x ↔
      DenseBelow (orbitEqWitness B₀ (fun b => realize R φ (extend b.val ρ)) a) p)
    (z : GenericModel B₀ F hF) :
    genericMem B₀ F hF z (classOf B₀ F hF x) ↔
      ∃ b, realize R φ (extend b.val ρ) ∧ z=classOf B₀ F hF b := by
  apply top_root_quotient_eval B₀ F hF x (fun b => realize R φ (extend b.val ρ)) hDense _ z
  apply GenericOver.of_globalMeeting (C:=Set.range (groundDecode R L d)) hF.nonempty hF.up hF.directed
  · rintro _ ⟨a,rfl⟩ p
    exact range_groundDecode_of_groundDef R L d ZF Q complete _
      (groundDef_globalize R L d (groundDef_orbitEqWitness R L d φ ρ a) p)
  · rintro _ ⟨y,rfl⟩ hd
    exact meet y hd
end Ground

namespace InternalAtomic

open InternalZF InternalFoundation
variable {W : Type u} (R : W → W → Prop) (M : ZFSyntax.WModelOfZF R)
variable {k : ℕ} (hs : Formula (k+5)) (Q : W) (Z : Tags (A:=W)) (η : Fin k → W)
local notation "L" => codeLanguage hs
local notation "d" => codeValues Q Z η
local notation "P₀" => Cond R L d
local notation "A₀" => HSCode R L d

/-- The unbounded atom query has the same membership clause as an
actual bounded table; its child equality tests use that same table. -/
theorem orbit_atom_mem_unfold {p a b : W} (hp : R p Q) :
    Atom R M Q Z p a b Z.mem ↔
    ∀ q, R q Q → le R q p → ∃ s, R s Q ∧ le R s q ∧ ∃ r, R r Q ∧ ∃ y,
      R (pair R M r y) b ∧ le R s r ∧ Atom R M Q Z s a y Z.eq := by
  obtain ⟨D,hD,ha,hb⟩ := childCover_of_ZF R M Q a b
  obtain ⟨T,hT⟩ := exists_atomic_table R M Q D Z hD
  have tagM := (mem_tagSet R M Z Z.mem).mpr (.inr (.inl rfl))
  have tagE := (mem_tagSet R M Z Z.eq).mpr (.inl rfl)
  rw [atom_read R M Q D Z hD hT ha hb hp tagM, membership_unfold R M Q D Z hT ha hb hp]
  constructor <;> intro h q hq hqp <;> obtain ⟨s,hs₀,hsq,r,hr,y,hy,hsr,he⟩ := h q hq hqp
  · exact ⟨s,hs₀,hsq,r,hr,y,hy,hsr,
      (atom_read R M Q D Z hD hT ha (hD b hb y ⟨r,hr,hy⟩) hs₀ tagE).mpr he⟩
  · exact ⟨s,hs₀,hsq,r,hr,y,hy,hsr,
      (atom_read R M Q D Z hD hT ha (hD b hb y ⟨r,hr,hy⟩) hs₀ tagE).mp he⟩

variable [laws : Fact (CodeLaws R (codeLanguage hs) (codeValues Q Z η))]
local notation "B₀" => codeFrame R L d laws.out
local instance : Preorder (Cond R (codeLanguage hs) (codeValues Q Z η)) :=
  codePreorder R (codeLanguage hs) (codeValues Q Z η) laws.out

theorem top_root_mem_dense (x : A₀)
    (top : W) (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
    (label : ∀ r y, R (pair R M r y) x.val → r=top)
    (childHS : ∀ y, R (pair R M top y) x.val → realize R hs (extend y d)) :
    ∀ p a, (B₀).memF p a x ↔
      DenseBelow (orbitEqWitness B₀ (fun b => R (pair R M top b.val) x.val) a) p := by
  intro p a
  have hp : R p.val Q := p.property
  constructor
  · intro hm q hq
    obtain ⟨s,hS,hSQ,r,_,y,hry,_,hEq⟩ :=
      (orbit_atom_mem_unfold R M Q Z hp).mp ((code_mem R M hs Q Z η p a x).mp hm)
        q.val q.property ((code_below R hs Q Z η q p).mp hq)
    have hy : R (pair R M top y) x.val := label r y hry ▸ hry
    let b : A₀ := ⟨y,childHS y hy⟩
    let s' : P₀ := ⟨s,hS⟩
    exact ⟨s',(code_below R hs Q Z η s' q).mpr hSQ,b,hy,
      (code_eq R M hs Q Z η s' a b).mpr hEq⟩
  · intro hm
    apply (code_mem R M hs Q Z η p a x).mpr
    apply (orbit_atom_mem_unfold R M Q Z hp).mpr
    intro q hQ hQP
    let q' : P₀ := ⟨q,hQ⟩
    obtain ⟨s,hSQ,b,hb,hEq⟩ := hm q' ((code_below R hs Q Z η q' p).mpr hQP)
    exact ⟨s.val,s.property,(code_below R hs Q Z η s q').mp hSQ,top,ht,b.val,
      hb,htop s.val s.property,(code_eq R M hs Q Z η s a b).mp hEq⟩

theorem top_root_eval_atomic_ground (x : A₀)
    (top : W) (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
    (label : ∀ r y, R (pair R M r y) x.val → r=top)
    (childHS : ∀ y, R (pair R M top y) x.val → realize R hs (extend y d))
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : W, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (z : GenericModel B₀ F hF) :
    genericMem B₀ F hF z (classOf B₀ F hF x) ↔
      ∃ b : A₀, R (pair R M top b.val) x.val ∧ z=classOf B₀ F hF b := by
  let φ := pairMemAt (n:=3) 1 2 0
  let ρ : Fin 2 → W := ![x.val,top]
  have hChild (y : A₀) : realize R φ (extend y.val ρ) ↔ R (pair R M top y.val) x.val :=
    realize_pairMemAt_any R M 1 2 0 _
  have hm := top_root_mem_dense R M hs Q Z η x top ht htop label childHS
  have hDense (p : P₀) (a : A₀) : (B₀).memF p a x ↔
      DenseBelow (orbitEqWitness B₀ (fun b => realize R φ (extend b.val ρ)) a) p := by
    have he : (fun b : A₀ => realize R φ (extend b.val ρ)) =
        (fun b : A₀ => R (pair R M top b.val) x.val) :=
      funext fun b => propext (hChild b)
    rw [he]
    exact hm p a
  exact (top_root_eval_of_code_ground R L d M Q (fun p => p.property)
    F hF meet x φ ρ hDense z).trans (exists_congr (fun b => (hChild b).and Iff.rfl))

#print axioms top_root_eval_atomic_ground
end InternalAtomic
end KaragilaYuan.SyntacticForcingModel
