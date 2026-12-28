import KYSyntacticAtomicFrame
import KYStandardForcingReflection

/-! The global atomic queries unfold directly in the arbitrary source model.
Both density laws here are derived from the literal recursion tables. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open InternalZF InternalTables InternalFoundation
open scoped Classical

set_option Elab.async false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q : A) (Z : Tags (A:=A)) (cov : ChildCover R M Q)

local notation "E" => (fun p a b => Atom R M Q Z p a b Z.eq)
local notation "L" => (fun p a b => Atom R M Q Z p a b Z.mem)

include cov in
theorem atom_membership_unfold {p a b : A} (hp : R p Q) :
    L p a b ↔ ∀ q, R q Q → le R q p →
      ∃ s, R s Q ∧ le R s q ∧ ∃ r, R r Q ∧ ∃ y, R (pair R M r y) b ∧ le R s r ∧ E s a y := by
  obtain ⟨d,hd,ha,hb⟩ := cov a b
  obtain ⟨T,ht⟩ := exists_atomic_table R M Q d Z hd
  have eTag := (mem_tagSet R M Z Z.eq).2 (.inl rfl)
  have mTag := (mem_tagSet R M Z Z.mem).2 (.inr (.inl rfl))
  beta_reduce
  rw [atom_read R M Q d Z hd ht ha hb hp mTag,membership_unfold R M Q d Z ht ha hb hp]
  constructor <;> intro h q hq hqp <;> obtain ⟨s,hs,hsq,r,hr,y,hy,hsr,he⟩ := h q hq hqp
  · exact ⟨s,hs,hsq,r,hr,y,hy,hsr,(atom_read R M Q d Z hd ht ha (hd b hb y ⟨r,hr,hy⟩) hs eTag).2 he⟩
  · exact ⟨s,hs,hsq,r,hr,y,hy,hsr,(atom_read R M Q d Z hd ht ha (hd b hb y ⟨r,hr,hy⟩) hs eTag).1 he⟩

include cov in
theorem atom_equality_unfold {p a b : A} (hp : R p Q) :
    E p a b ↔
    (∀ r, R r Q → ∀ y, R (pair R M r y) a → ∀ q, R q Q → le R q p → le R q r → L q y b) ∧
    (∀ r, R r Q → ∀ y, R (pair R M r y) b → ∀ q, R q Q → le R q p → le R q r → L q y a) := by
  obtain ⟨d,hd,ha,hb⟩ := cov a b
  obtain ⟨T,ht⟩ := exists_atomic_table R M Q d Z hd
  have eTag := (mem_tagSet R M Z Z.eq).2 (.inl rfl)
  have mTag := (mem_tagSet R M Z Z.mem).2 (.inr (.inl rfl))
  beta_reduce
  rw [atom_read R M Q d Z hd ht ha hb hp eTag,equality_unfold R M Q d Z ht ha hb hp]
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · intro r hr' y hy q hq hqp hqr
      exact (atom_read R M Q d Z hd ht (hd a ha y ⟨r,hr',hy⟩) hb hq mTag).2 (hl r hr' y hy q hq hqp hqr)
    · intro r hr' y hy q hq hqp hqr
      have hy' := hd b hb y ⟨r,hr',hy⟩
      exact (atom_read R M Q d Z hd ht hy' ha hq mTag).2
        ((atlas_symmetry R M Q d Z T ht hd a ha y hy' q hq).2.2.1 (hr r hr' y hy q hq hqp hqr))
  · rintro ⟨hl,hr⟩
    constructor
    · intro r hr' y hy q hq hqp hqr
      exact (atom_read R M Q d Z hd ht (hd a ha y ⟨r,hr',hy⟩) hb hq mTag).1 (hl r hr' y hy q hq hqp hqr)
    · intro r hr' y hy q hq hqp hqr
      have hy' := hd b hb y ⟨r,hr',hy⟩
      exact (atlas_symmetry R M Q d Z T ht hd a ha y hy' q hq).2.2.2
        ((atom_read R M Q d Z hd ht hy' ha hq mTag).1 (hr r hr' y hy q hq hqp hqr))

def DenseAt (f : A → Prop) (p : A) := ∀ q, R q Q → le R q p → ∃ s, R s Q ∧ le R s q ∧ f s

include cov in
theorem atom_membership_regular {p a b : A} (hp : R p Q)
    (h : DenseAt R Q (fun q => L q a b) p) : L p a b := by
  apply (atom_membership_unfold R M Q Z cov hp).2
  intro q hq hpq
  obtain ⟨s,hs,hsq,hm⟩ := h q hq hpq
  obtain ⟨t,ht,hts,r,hr,y,hy,htr,he⟩ :=
    (atom_membership_unfold R M Q Z cov hs).1 hm s hs (fun _ g => g)
  exact ⟨t,ht,le_trans R hts hsq,r,hr,y,hy,htr,he⟩

include cov in
theorem atom_equality_regular {p a b : A} (hp : R p Q)
    (h : DenseAt R Q (fun q => E q a b) p) : E p a b := by
  apply (atom_equality_unfold R M Q Z cov hp).2
  constructor <;> intro r hr y hy q hq hqp hqr <;>
    apply atom_membership_regular R M Q Z cov hq <;> intro s hs hsq <;>
    obtain ⟨t,ht,hts,he⟩ := h s hs (le_trans R hsq hqp) <;>
    have htr := le_trans R hts (le_trans R hsq hqr)
  · exact ⟨t,ht,hts,((atom_equality_unfold R M Q Z cov ht).1 he).1 r hr y hy t ht (fun _ g => g) htr⟩
  · exact ⟨t,ht,hts,((atom_equality_unfold R M Q Z cov ht).1 he).2 r hr y hy t ht (fun _ g => g) htr⟩

include cov in
theorem atom_eq_refl (p a : A) (hp : R p Q) : E p a a := by
  obtain ⟨d,hd,ha,_⟩ := cov a a
  obtain ⟨T,ht⟩ := exists_atomic_table R M Q d Z hd
  exact ⟨d,T,hd,ha,ha,ht,eq_refl R M Q d Z T ht hd a ha p hp⟩

include cov in
theorem edge_forces_mem {r q a b : A} (hr : R r Q) (hq : R q Q)
    (hqr : le R q r) (h : R (pair R M r a) b) : L q a b := by
  apply (atom_membership_unfold R M Q Z cov hq).2
  intro s hs hsq
  exact ⟨s,hs,(fun _ h => h),r,hr,a,h,le_trans R hsq hqr,atom_eq_refl R M Q Z cov s a hs⟩

include cov in
theorem atom_apart {p a b : A} (hp : R p Q) (hne : ¬ E p a b) :
    ∃ q, R q Q ∧ le R q p ∧ ∃ x, (child R M Q x a ∨ child R M Q x b) ∧
      ((L q x a ∧ ∀ r, R r Q → le R r q → ¬ L r x b) ∨
       (L q x b ∧ ∀ r, R r Q → le R r q → ¬ L r x a)) := by
  let badEdge (a b : A) := ∃ u, R u Q ∧ ∃ x, R (pair R M u x) a ∧
    ∃ p', R p' Q ∧ le R p' p ∧ le R p' u ∧ ¬ L p' x b
  have select (a b : A) (h : badEdge a b) :
      ∃ q, R q Q ∧ le R q p ∧ ∃ x, child R M Q x a ∧
        L q x a ∧ ∀ r, R r Q → le R r q → ¬ L r x b := by
    obtain ⟨u,hu,x,hx,p',hp',hp'p,hp'u,hn⟩ := h
    have hnd : ¬ DenseAt R Q (fun q => L q x b) p' := fun hd =>
      hn (atom_membership_regular R M Q Z cov hp' hd)
    unfold DenseAt at hnd
    push Not at hnd
    obtain ⟨q,hq,hqp,hn⟩ := hnd
    exact ⟨q,hq,le_trans R hqp hp'p,x,⟨u,hu,hx⟩,
      edge_forces_mem R M Q Z cov hu hq (le_trans R hqp hp'u) hx,hn⟩
  have h := fun he => hne ((atom_equality_unfold R M Q Z cov hp).2 he)
  change ¬ (_ ∧ _) at h
  rw [not_and_or] at h
  push Not at h
  rcases h with h|h
  · obtain ⟨q,hq,hqp,x,hx,hm,hn⟩ := select a b h
    exact ⟨q,hq,hqp,x,.inl hx,.inl ⟨hm,hn⟩⟩
  · obtain ⟨q,hq,hqp,x,hx,hm,hn⟩ := select b a h
    exact ⟨q,hq,hqp,x,.inr hx,.inr ⟨hm,hn⟩⟩

theorem code_atomicRegular {k : ℕ} (hs : Formula (k+5)) (η : Fin k → A) :
    @AtomicRegular (Cond R (codeLanguage hs) (codeValues Q Z η))
      (HSCode R (codeLanguage hs) (codeValues Q Z η))
      (codePreorder R (codeLanguage hs) (codeValues Q Z η) (code_laws R M hs Q Z η cov))
      (codeFrame R (codeLanguage hs) (codeValues Q Z η) (code_laws R M hs Q Z η cov)) := by
  letI := codePreorder R (codeLanguage hs) (codeValues Q Z η) (code_laws R M hs Q Z η cov)
  let ll := code_below R hs Q Z η
  let ee := code_eq R M hs Q Z η
  let mm := code_mem R M hs Q Z η
  refine AtomicRegular.mk ?_ ?_
  · intro p a b h
    apply (ee p a b).2 (atom_equality_regular R M Q Z cov p.property ?_)
    intro q hq hqp
    let q' : Cond R (codeLanguage hs) (codeValues Q Z η) := ⟨q,hq⟩
    obtain ⟨s,hs,he⟩ := h q' ((ll q' p).2 hqp)
    exact ⟨s.val,s.property,(ll s q').1 hs,(ee s a b).1 he⟩
  · intro p a b h
    apply (mm p a b).2 (atom_membership_regular R M Q Z cov p.property ?_)
    intro q hq hqp
    let q' : Cond R (codeLanguage hs) (codeValues Q Z η) := ⟨q,hq⟩
    obtain ⟨s,hs,he⟩ := h q' ((ll q' p).2 hqp)
    exact ⟨s.val,s.property,(ll s q').1 hs,(mm s a b).1 he⟩

#print axioms atom_membership_unfold
#print axioms atom_apart
#print axioms code_atomicRegular
end KaragilaYuan.SyntacticForcingModel.InternalAtomic
