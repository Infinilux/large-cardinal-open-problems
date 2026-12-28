import KYSyntacticSeparationRoot

/-! An actual set of normalized names for Power Set, entirely owned by
the arbitrary source model. Candidates are all guarded subcodes of the
single strengthened-root bound; no rank-based external collection. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos InternalZF KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 260000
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
local notation "Sep" => (SeparationCell R M hs Q Z η cov)

def allEdges : Formula 1 := .eq 0 0

def StrengthenedRoot (a : H) (E : A) : Prop :=
  letI := codePreorder R S V Laws
  ∀ u, R u E ↔
    ∃ p r : P, ∃ y : H, u=pair R M p.val y.val ∧ R (pair R M r.val y.val) a.val ∧ p≤r

theorem strengthened_iff_sep (a : H) (E : A) :
    StrengthenedRoot R M hs Q Z η cov a E ↔
      ∀ u, R u E ↔ Sep allEdges Fin.elim0 a u := by
  letI := codePreorder R S V Laws
  have truth (u : A) :
      (∃ p r : P, ∃ y : H, u=pair R M p.val y.val ∧ R (pair R M r.val y.val) a.val ∧ p≤r) ↔
        Sep allEdges Fin.elim0 a u := by
    constructor
    · rintro ⟨p,r,y,he,hm,hpr⟩
      exact ⟨p,r,y,he,hm,hpr,(Laws).eqRefl p y⟩
    · rintro ⟨p,r,y,he,hm,hpr,_⟩
      exact ⟨p,r,y,he,hm,hpr⟩
  exact ⟨fun h u => (h u).trans (truth u),fun h u => (h u).trans (truth u).symm⟩

theorem exists_strengthenedRoot (a : H) :
    ∃ E, StrengthenedRoot R M hs Q Z η cov a E := by
  obtain ⟨E,hE⟩ := exists_separation_root R M hs Q Z η cov allEdges Fin.elim0 a
  exact ⟨E,(strengthened_iff_sep R M hs Q Z η cov a E).2 hE⟩

theorem separation_root_subset_bound {n : ℕ} (φ : Formula (n+1)) (ρ : Fin n → H)
    (a : H) {E t : A} (hE : StrengthenedRoot R M hs Q Z η cov a E)
    (ht : ∀ u, R u t ↔ Sep φ ρ a u) : sub R t E := by
  letI := codePreorder R S V Laws
  intro u hu
  obtain ⟨p,r,y,he,hm,hpr,_⟩ := (ht u).1 hu
  exact (hE u).2 ⟨p,r,y,he,hm,hpr⟩

def PowerCandidates (E D : A) : Prop :=
  ∀ u, R u D ↔ sub R u E ∧ realize R hs (extend u V)

include M in
theorem exists_power_candidates (E : A) : ∃ D, PowerCandidates R hs Q Z η E D := by
  let d : Def R (fun u => realize R hs (extend u V)) :=
    ⟨k+4,hs,V,fun _ => Iff.rfl⟩
  exact ⟨InternalZF.sep R M (power R M E) d,fun u =>
    (mem_sep R M (power R M E) d u).trans ((mem_power R M E u).and Iff.rfl)⟩

def PowerRoot (E top b : A) : Prop :=
  ∀ u, R u b ↔ ∃ y, sub R y E ∧ realize R hs (extend y V) ∧ u=pair R M top y

/-- The new root is the owned Replacement image of the candidate set,
carrying no unguarded child codes. -/
theorem exists_power_root (E top : A) : ∃ b, PowerRoot R M hs Q Z η E top b := by
  obtain ⟨D,hD⟩ := exists_power_candidates R M hs Q Z η E
  let f : Formula 3 := pairAt 0 2 1
  let ρ : Fin 1 → A := fun _ => top
  have exact_ρ (x y : A) : realize R f (extend y (extend x ρ)) ↔ y=pair R M top x :=
    realize_pairAt_any R M 0 2 1 (extend y (extend x ρ))
  have axi := (realize_allClose R _).1 (M _ (.replacement f)) ρ
  obtain ⟨b,hb⟩ := (realize_axReplacement R f ρ).1 axi D (fun x _ =>
    ⟨pair R M top x,(exact_ρ x _).2 rfl,fun y hy => (exact_ρ x y).1 hy⟩)
  exact ⟨b,fun u => (hb u).trans (exists_congr (fun y => ((hD y).and (exact_ρ y u)).trans and_assoc))⟩

/-- Every guarded code contained in E forces its interpreted value
to be a subset of the original name. -/
theorem subcode_forces_subset (a b : H) {E : A} (hE : StrengthenedRoot R M hs Q Z η cov a E)
    (hsub : sub R b.val E) (p : P) (x : H) :
    MemAtom R S V p x b → MemAtom R S V p x a := by
  letI := codePreorder R S V Laws
  let ll := code_below R hs Q Z η
  let mm := code_mem R M hs Q Z η
  intro hm
  apply (mm p x a).2
  apply (atom_membership_unfold R M Q Z cov p.property).2
  intro q hq hqp
  obtain ⟨s,hs',hsq,r,hr,y,hy,hsr,he⟩ :=
    (atom_membership_unfold R M Q Z cov p.property).1 ((mm p x b).1 hm) q hq hqp
  obtain ⟨r',u,y',e,hu,hru⟩ := (hE _).1 (hsub _ hy)
  obtain ⟨h₁,h₂⟩ := pair_inj R M e
  refine ⟨s,hs',hsq,u.val,u.property,y'.val,hu,?_ , ?_⟩
  · exact le_trans R (h₁ ▸ hsr) ((ll r' u).1 hru)
  · exact h₂ ▸ he

#print axioms exists_power_root
#print axioms subcode_forces_subset
end KaragilaYuan.SyntacticForcingModel.InternalAtomic
