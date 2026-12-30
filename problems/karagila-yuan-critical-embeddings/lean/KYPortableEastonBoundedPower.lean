import KYSyntacticLiteralEastonStagePacks
import KYPortableSameHeadFixedConditions

/-! Every condition inside an old bounded five-coordinate box belongs
to an explicitly finite iterate of the *old* powerset. Below the
actual strong limit, that entire box therefore injects into a smaller
ordinal in the source itself. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS InternalZF
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

noncomputable def finitePower : Nat → A → A
  | 0, a => a
  | n+1, a => power R M (finitePower n a)

def finitePowerAt : (m : Nat) → {n : Nat} → Fin n → Fin n → Formula n
  | 0, _, a, y => .eq y a
  | m+1, _, a, y => .ex
      ((finitePowerAt m a.succ 0).and (PriorEastonStages.internalPowerAt 0 y.succ))

theorem realize_finitePowerAt (m : Nat) {n} (a y : Fin n) (ρ : Fin n → A) :
    realize R (finitePowerAt m a y) ρ ↔ ρ y=finitePower R M m (ρ a) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [finitePowerAt,realize,finitePower,ih,realize_internal_power R M]
    constructor
    · rintro ⟨p,hp,h⟩
      change p=finitePower R M m (ρ a) at hp
      change ρ y=power R M p at h
      exact h.trans (congrArg (power R M) hp)
    · intro h
      exact ⟨_,rfl,h⟩

theorem finitePower_transitive (n : Nat) {a : A} (ha : InternalTransitive R a) :
    InternalTransitive R (finitePower R M n a) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    intro x y hxy hy
    have hx := (mem_power R M _ y).1 hy x hxy
    exact (mem_power R M _ x).2 (fun z hz => ih z x hz hx)

theorem atom_mem_finitePower (n : Nat) {a x : A} (ha : InternalTransitive R a) (hx : R x a) :
    R x (finitePower R M n a) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact (mem_power R M _ x).2 (fun z hz => finitePower_transitive R M n ha z x hz ih)

theorem pair_mem_doublePower {a x y : A} (hx : R x a) (hy : R y a) :
    R (pair R M x y) (power R M (power R M a)) := by
  apply (mem_power R M _ _).2
  intro u hu
  change R u (upair R M (single R M x) (upair R M x y)) at hu
  rcases (mem_upair R M _ _ _).1 hu with rfl|rfl
  · exact (mem_power R M a _).2 (fun z hz => (mem_single R M x z).1 hz ▸ hx)
  · apply (mem_power R M a _).2
    intro z hz
    rcases (mem_upair R M x y z).1 hz with rfl|rfl
    · exact hx
    · exact hy

theorem tuple_mem_finitePower {a d e f g h : A} (ha : InternalTransitive R a)
    (hd : R d a) (he : R e a) (hf : R f a) (hg : R g a) (hh : R h a) :
    R (PortableCohen.tuple R M d e f g h) (finitePower R M 8 a) :=
  pair_mem_doublePower R M (atom_mem_finitePower R M 6 ha hd)
    (pair_mem_doublePower R M (atom_mem_finitePower R M 4 ha he)
      (pair_mem_doublePower R M (atom_mem_finitePower R M 2 ha hf)
        (pair_mem_doublePower R M hg hh)))

theorem condition_in_finitePower {p β : A} (hβ : CodedOrdinal R β)
    (hP : TupleBound R M p β) : R p (finitePower R M 9 β) := by
  apply (mem_power R M _ p).2
  intro t ht
  obtain ⟨a,n,i,d,b,ha,hn,hi,hd,hb,rfl⟩ := hP t ht
  exact tuple_mem_finitePower R M hβ.1 ha hn hi hd hb

theorem finitePower_injects_below_strongLimit (n : Nat) {β K : A}
    (hK : CodedStrongLimit R M K) (hβ : R β K) :
    ∃ γ I, R γ K ∧ CodedInjection R M (finitePower R M n β) γ I := by
  induction n with
  | zero =>
    obtain ⟨I,hI⟩ := coded_inclusion R M (d:=β) (b:=β) (fun _ h => h)
    exact ⟨β,I,hβ,hI⟩
  | succ n ih =>
    obtain ⟨γ,I,hγ,hI⟩ := ih
    obtain ⟨J,hJ⟩ := power_injection_of_coded R M hI
    obtain ⟨δ,L,hδ,hL⟩ := hK γ hγ
    obtain ⟨F,hF⟩ := coded_compose R M hJ hL
    exact ⟨δ,F,hδ,hF⟩

#print axioms condition_in_finitePower
#print axioms finitePower_injects_below_strongLimit
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
