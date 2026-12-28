import KYPortableSameHeadLift

/-! A literal factor order isomorphism transports the target's forcing
and genericity to the already chosen head × high filter without
introducing a new generic. -/

set_option Elab.async false
set_option maxHeartbeats 1700000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos
open KYForcingNames.Atomic (GenericOver DenseBelow)
open scoped Classical

universe u v w
variable {P : Type u} {Q : Type v} {A : Type w} [Preorder P] [Preorder Q]

def reindexFrame (B : Frame Q A) (i : P ≃o Q) : Frame P A where
  eqF := fun p => B.eqF (i p)
  memF := fun p => B.memF (i p)
  eqMono := fun h => B.eqMono (i.monotone h)
  memMono := fun h => B.memMono (i.monotone h)
  eqRefl := fun p => B.eqRefl (i p)
  eqSymm := B.eqSymm
  eqTrans := B.eqTrans
  memRespect := B.memRespect

theorem force_reindex (B : Frame Q A) (i : P ≃o Q) {n : ℕ} (φ : Formula n)
    (p : P) (ρ : Fin n → A) :
    Force (reindexFrame B i) φ p ρ ↔ Force B φ (i p) ρ := by
  induction φ generalizing p with
  | eq => rfl
  | mem => rfl
  | and φ ψ ih₁ ih₂ => exact (ih₁ (p:=p) ρ).and (ih₂ (p:=p) ρ)
  | not φ ih =>
    constructor
    · intro h q hq hq'
      have hqn : i.symm q ≤ p := i.le_iff_le.mp (by simpa using hq)
      exact h (i.symm q) hqn ((ih (p:=i.symm q) ρ).mpr (by simpa using hq'))
    · intro h q hq hq'
      exact h (i q) (i.monotone hq) ((ih (p:=q) ρ).mp hq')
  | ex φ ih =>
    constructor
    · intro h q hq
      have hqn : i.symm q ≤ p := i.le_iff_le.mp (by simpa using hq)
      obtain ⟨r,hr,a,ha⟩ := h (i.symm q) hqn
      exact ⟨i r,by simpa using i.monotone hr,a,(ih (p:=r) (extend a ρ)).mp ha⟩
    · intro h q hq
      obtain ⟨r,hr,a,ha⟩ := h (i q) (i.monotone hq)
      have hrn : i.symm r ≤ q := i.le_iff_le.mp (by simpa using hr)
      exact ⟨i.symm r,hrn,a,(ih (p:=i.symm r) (extend a ρ)).mpr (by simpa using ha)⟩

theorem obligations_reindex (B : Frame Q A) (i : P ≃o Q)
    (E : Set P) (hE : E∈obligations (reindexFrame B i)) :
    ∃ D∈obligations B, ∀ q, q∈D ↔ i.symm q∈E := by
  rcases hE with ⟨n,φ,ρ,rfl⟩|⟨n,φ,ρ,rfl⟩
  · refine ⟨decision B φ ρ,.inl ⟨n,φ,ρ,rfl⟩,fun q => ?_⟩
    change (Force B φ q ρ ∨ Force B (.not φ) q ρ) ↔
      Force (reindexFrame B i) φ (i.symm q) ρ ∨ Force (reindexFrame B i) (.not φ) (i.symm q) ρ
    rw [force_reindex,force_reindex,i.apply_symm_apply]
  · refine ⟨witness B φ ρ,.inr ⟨n,φ,ρ,rfl⟩,fun q => ?_⟩
    change (∃ a, Force B φ q (extend a ρ)) ↔
      ∃ a, Force (reindexFrame B i) φ (i.symm q) (extend a ρ)
    exact exists_congr (fun a => by rw [force_reindex,i.apply_symm_apply])

theorem generic_reindex_same_filter (B : Frame Q A) (i : P ≃o Q) (F : Set P)
    (g : GenericOver (obligations B) (i '' F)) : GenericOver (obligations (reindexFrame B i)) F := by
  have eligible (q : Q) : q∈i '' F ↔ i.symm q∈F := by
    constructor
    · rintro ⟨p,hp,rfl⟩
      simpa using hp
    · intro h
      exact ⟨i.symm q,h,i.apply_symm_apply q⟩
  have image (p : P) : i p∈i '' F ↔ p∈F := by rw [eligible,i.symm_apply_apply]
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨p,hp⟩ := g.nonempty
    exact ⟨i.symm p,(eligible p).mp hp⟩
  · intro p q hp hpq
    exact (image q).mp (g.up ((image p).mpr hp) (i.monotone hpq))
  · intro p q hp hq
    obtain ⟨r,hr,hrp,hrq⟩ := g.directed ((image p).mpr hp) ((image q).mpr hq)
    exact ⟨i.symm r,(eligible r).mp hr,i.le_iff_le.mp (by simpa using hrp),
      i.le_iff_le.mp (by simpa using hrq)⟩
  · intro p hp E hE hd
    obtain ⟨D,hD,read⟩ := obligations_reindex B i E hE
    have hDense : DenseBelow D (i p) := by
      intro q hq
      obtain ⟨r,hr,hE'⟩ := hd (i.symm q) (i.le_iff_le.mp (by simpa using hq))
      exact ⟨i r,by simpa using i.monotone hr,(read (i r)).mpr (by simpa using hE')⟩
    obtain ⟨q,hq,hqp,hqD⟩ := g.meet (i p) ((image p).mpr hp) D hD hDense
    exact ⟨i.symm q,(eligible q).mp hq,i.le_iff_le.mp (by simpa using hqp),(read q).mp hqD⟩

#print axioms force_reindex
#print axioms generic_reindex_same_filter
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

