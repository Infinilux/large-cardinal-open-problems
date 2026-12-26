import Goldberg.QuotientImage
import YesMetaZFC.SetTheory.InnerModel.Separation.Formula

set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u

variable {M : Structure.{u}} {S T : M.Domain}
variable {s : Nonempty {a : M.Domain // M.mem a S}}
variable {t : Nonempty {a : M.Domain // M.mem a T}}

/-- Lift the original parameter environment to one actual internal
transitive segment, retaining both its bound and its free parameters. -/
noncomputable def liftEnv {n : Nat} (ρ : Env M n)
    (hb : ∀ i, M.mem (ρ.bound i) S) (hf : ∀ i, M.mem (ρ.free i) S) :
    Env (rt_model_l S s) n :=
  ⟨fun i => ⟨ρ.bound i,hb i⟩,fun i => ⟨ρ.free i,hf i⟩⟩

/-- The map between the two actual model sets obtained by restricting j. -/
noncomputable def segmentMap (j : M.Domain → M.Domain) (maps : ∀ a, M.mem a S → M.mem (j a) T) :
    (rt_model_l S s).Domain → (rt_model_l T t).Domain :=
  fun a => ⟨j a.val,maps a.val a.property⟩

def SegmentElementary (j : M.Domain → M.Domain)
    (maps : ∀ a, M.mem a S → M.mem (j a) T) : Prop :=
  ∀ {n : Nat} (φ : Formula 1 n) (ρ : Env (rt_model_l S s) n),
    Formula.satisfies ρ φ ↔ Formula.satisfies
      (image_env_l (segmentMap (s := s) (t := t) j maps) ρ) φ

/-- Bounded ambient truth transfers across an elementary map between two
transitive segments. Surjectivity on the segments is not required. -/
theorem bounded_of_segments (trS : M.TransitiveSet S) (trT : M.TransitiveSet T)
    (j : M.Domain → M.Domain) (maps : ∀ a, M.mem a S → M.mem (j a) T)
    (elementary : SegmentElementary (s := s) (t := t) j maps)
    {n : Nat} (φ : Formula 1 n) (hφ : Formula.IsDelta0 φ) (ρ : Env M n)
    (hb : ∀ i, M.mem (ρ.bound i) S) (hf : ∀ i, M.mem (ρ.free i) S) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l j ρ) φ := by
  let σ := liftEnv (s := s) ρ hb hf
  have lo := rt_model_delta_l trS s hφ σ
  have hi := rt_model_delta_l trT t hφ (image_env_l (segmentMap (s := s) (t := t) j maps) σ)
  cases ρ
  exact lo.symm.trans ((elementary φ σ).trans hi)

theorem local_mem_segment (trS : M.TransitiveSet S)
    {E P U a : M.Domain} (e : M.mem E S) (p : M.mem P S) (u : M.mem U S)
    (ha : Local M E P U a) : M.mem a S := by
  rcases ha with rfl | rfl | rfl | h | h | h
  · exact e
  · exact p
  · exact u
  · exact trS E e a h
  · exact trS P p a h
  · exact trS U u a h

theorem image_triple (j : M.Domain → M.Domain) (a b c : M.Domain) :
    image_env_l j (triple M a b c) = triple M (j a) (j b) (j c) := by
  unfold triple
  rw [image_env_push_l,image_env_push_l,image_env_push_l]
  congr 3
  rw [Env.mk.injEq]
  exact ⟨funext (fun i => Fin.elim0 i), rfl⟩

/-- The precise bounded-elementarity field expected by Frame. It follows
from the elementary segment map once the filter and the two powersets
are in the lower rank segment. -/
theorem frame_bounded_of_segments (trS : M.TransitiveSet S) (trT : M.TransitiveSet T)
    (j : M.Domain → M.Domain) (maps : ∀ a, M.mem a S → M.mem (j a) T)
    (elementary : SegmentElementary (s := s) (t := t) j maps)
    {E P U : M.Domain} (e : M.mem E S) (p : M.mem P S) (u : M.mem U S)
    (a b c : M.Domain) (ha : Local M E P U a) (hb : Local M E P U b)
    (hc : Local M E P U c) (φ : Formula 1 3) (hφ : Formula.IsDelta0 φ) :
    Formula.satisfies (triple M a b c) φ ↔ Formula.satisfies (triple M (j a) (j b) (j c)) φ := by
  have sa := local_mem_segment trS e p u ha
  have sb := local_mem_segment trS e p u hb
  have sc := local_mem_segment trS e p u hc
  have hbound : ∀ i, M.mem ((triple M a b c).bound i) S :=
    Fin.cases sa (Fin.cases sb (Fin.cases sc (fun i => Fin.elim0 i)))
  have hfree : ∀ i, M.mem ((triple M a b c).free i) S := fun _ => sa
  rw [← image_triple]
  exact bounded_of_segments trS trT j maps elementary φ hφ (triple M a b c) hbound hfree

end Goldberg.Internal
