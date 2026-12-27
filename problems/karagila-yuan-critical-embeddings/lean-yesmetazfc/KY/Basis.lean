import KY.Hereditary

/-! A descending basis such as the uniform block stabilizers gives
the abstract support rule. The group and its action on conditions are
coded in the ground. The basis may be indexed by nonstandard naturals. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel
universe u
variable {M : Structure.{u}} {K : Guard} {P : Order M}
variable (A : Pool K P) {G : M.Domain → Prop} (Z : M.Models ZF)
  (g : Generic_d M P.B P.R P.z G)
local_alias "W" => model A G

universe v
variable {D : Type v} {H : M.Domain}

def ProductGraph (M : Structure.{u}) (F J L : M.Domain) : Prop :=
  ∀ b c, Entry_d M b c L ↔ ∃ a, Entry_d M b a F ∧ Entry_d M a c J

structure Basis (K : Guard) (P : Order M) (H : M.Domain) (D : Type v) where
  act : ∀ F, M.mem F H → Aut_d M P.B P.R P.z F
  ident : ∃ F, M.mem F H ∧ ∀ b c, Entry_d M b c F ↔ M.mem b P.B ∧ c = b
  inverse : ∀ F, M.mem F H → ∃ J, M.mem J H ∧ ∀ b c, Entry_d M b c J ↔ Entry_d M c b F
  compose : ∀ F, M.mem F H → ∀ J, M.mem J H → ∃ L, M.mem L H ∧ ProductGraph M F J L
  top : ∃ b : P.Pos, (∀ p : P.Pos, P.pre.le p b) ∧ ∀ F, M.mem F H → Entry_d M b.val b.val F
  level : D → M.Domain → Prop
  inhabited : Nonempty D
  refines : ∀ d e, ∃ f, ∀ F, M.mem F H → level f F → level d F ∧ level e F
  conjugate : ∀ F, M.mem F H → ∀ d, ∃ e, ∀ J, M.mem J H → level e J →
    ∃ G L, M.mem G H ∧ level d G ∧ ProductGraph M G F L ∧ ProductGraph M F J L
  read : ∀ t, Name_d M P.B t → (Allowed K P t ↔
    ∃ d, ∀ F, M.mem F H → level d F → Nmap_d M F t t)

namespace Basis
variable (b : Basis K P H D)
include Z b
theorem transport {F x y} (hf : M.mem F H) (ax : Allowed K P x)
    (xy : Nmap_d M F x y) : Allowed K P y := by
  have ny : Name_d M P.B y := nmap_name_l M Z (fun p q pq => ((b.act F hf).domain p q pq).2) xy
  obtain ⟨d,fix⟩ := (b.read x ax.1).mp ax
  obtain ⟨e,conj⟩ := b.conjugate F hf d
  apply (b.read y ny).mpr
  refine ⟨e,fun J hj j => ?_⟩
  obtain ⟨G,L,hg,k,gf,fj⟩ := conj J hj j
  obtain ⟨z,yz⟩ := nmap_exists_l M Z J y
  have eq := nmap_unique_l M Z.1 (check_ind_l M Z) L x z y
    (nmap_comp_l Z fj xy yz) (nmap_comp_l Z gf (fix G hg k) xy)
  exact eq ▸ yz

theorem acts {F} (hf : M.mem F H) : Symmetry K P F := by
  refine ⟨b.act F hf,fun {x y} nx xy => ⟨fun ax => b.transport Z hf ax xy,fun ay => ?_⟩⟩
  obtain ⟨G,hg,inv⟩ := b.inverse F hf
  exact b.transport Z hg ay (aut_nmap_inverse_l Z (b.act F hf) inv nx xy)

omit Z in
theorem common {n} (v : Fin n → M.Domain) (a : ∀ i, Allowed K P (v i)) :
    ∃ d, ∀ F, M.mem F H → b.level d F → ∀ i, Nmap_d M F (v i) (v i) := by
  induction n with
  | zero =>
    obtain ⟨d⟩ := b.inhabited
    exact ⟨d,fun _ _ _ i => i.elim0⟩
  | succ _ ih =>
    obtain ⟨d,hd⟩ := (b.read _ (a 0).1).mp (a 0)
    obtain ⟨e,he⟩ := ih (fun i => v i.succ) (fun i => a i.succ)
    obtain ⟨f,hf⟩ := b.refines d e
    refine ⟨f,fun F h k => ?_⟩
    exact Fin.cases (hd F h (hf F h k).1) (he F h (hf F h k).2)

theorem system : System (hsGuard K) P H := by
  refine ⟨?_,b.ident,b.inverse,b.compose,b.top,?_⟩
  · intro F hf
    refine ⟨b.act F hf,fun {x y} nx xy => ⟨fun ax => hsMap Z (b.acts Z hf) ax xy,fun ay => ?_⟩⟩
    obtain ⟨G,hg,inv⟩ := b.inverse F hf
    exact hsMap Z (b.acts Z hg) ay (aut_nmap_inverse_l Z (b.act F hf) inv nx xy)
  · intro n v adm t nt kids fix
    obtain ⟨d,common⟩ := b.common v (fun i => hsRoot Z (adm i))
    exact hsBuild Z ((b.read t nt).mpr ⟨d,fun F hf k => fix F hf (common F hf k)⟩) kids

theorem pool : Pool (hsGuard K) P := by
  obtain ⟨p,_,checks⟩ := (b.system Z).checks Z
  obtain ⟨t,ht,_⟩ := zf_check_l M Z p.property.1 p.val
  exact ⟨⟨t,checks _ _ ht⟩,fun ht edge => hsChild Z ht edge⟩

include g in
theorem zf : (model (b.pool Z) G).Models ZF := (b.system Z).zf Z g (b.pool Z)

theorem forcesZF (e : Nat → M.Domain) (he : Function.Surjective e) (p : P.Pos) :
    ∀ σ, ZF σ → forcesSentence (hsGuard K) P σ p.val :=
  (b.system Z).forcesZF Z (b.pool Z) e he p

end Basis
end KY.Guarded
