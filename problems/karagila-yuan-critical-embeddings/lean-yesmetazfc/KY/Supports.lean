import KY.Symmetry

/-! A finite list of admitted names may support a new name. This is the
usual finite-intersection property for supports, expressed using point
stabilizers. Everything acts on names and condition graphs. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel
universe u
variable {M : Structure.{u}} {K : Guard} {P : Order M}
variable (A : Pool K P) {G : M.Domain → Prop} (Z : M.Models ZF)
  (g : Generic_d M P.B P.R P.z G)
local_alias "W" => model A G

structure System (K : Guard) (P : Order M) (H : M.Domain) : Prop where
  acts : ∀ F, M.mem F H → Symmetry K P F
  ident : ∃ F, M.mem F H ∧ ∀ b c, Entry_d M b c F ↔ M.mem b P.B ∧ c = b
  inverse : ∀ F, M.mem F H → ∃ J, M.mem J H ∧ ∀ b c, Entry_d M b c J ↔ Entry_d M c b F
  compose : ∀ F, M.mem F H → ∀ J, M.mem J H →
    ∃ L, M.mem L H ∧ ∀ b c, Entry_d M b c L ↔ ∃ a, Entry_d M b a F ∧ Entry_d M a c J
  top : ∃ b : P.Pos, (∀ p : P.Pos, P.pre.le p b) ∧ ∀ F, M.mem F H → Entry_d M b.val b.val F
  supported : ∀ {n} (v : Fin n → M.Domain), (∀ i, Allowed K P (v i)) →
    ∀ t, Name_d M P.B t → (∀ a p, Entry_d M a p t → Allowed K P a) →
    (∀ F, M.mem F H → (∀ i, Nmap_d M F (v i) (v i)) → Nmap_d M F t t) → Allowed K P t

namespace System
variable {H : M.Domain} (sys : System K P H)

def Invariant (F t : M.Domain) : Prop :=
  ∀ a p b q, Entry_d M a p t → Nmap_d M F a b → Entry_d M p q F → Entry_d M b q t

include Z sys
theorem byRows {n} (v : Fin n → M.Domain) (adm : ∀ i, Allowed K P (v i))
    {t} (nt : Name_d M P.B t) (kids : ∀ a p, Entry_d M a p t → Allowed K P a)
    (rows : ∀ F, M.mem F H → (∀ i, Nmap_d M F (v i) (v i)) → Invariant (M := M) F t) :
    Allowed K P t := by
  apply sys.supported v adm t nt kids
  intro F hf fix
  have h := (sys.acts F hf).aut
  obtain ⟨J,hj,inv⟩ := sys.inverse F hf
  have rev := rows J hj (fun i => aut_nmap_inverse_l Z h inv (adm i).1 (fix i))
  obtain ⟨u,tu⟩ := nmap_exists_l M Z F t
  have nu : Name_d M P.B u := nmap_name_l M Z (fun p q pq => (h.domain _ _ pq).2) tu
  have read := nmap_entry_l M Z.1 (check_ind_l M Z) (KP.exists_pair (ZF.modelsKP Z)) tu
  have eq (b q) : Entry_d M b q u ↔ Entry_d M b q t := by
    constructor
    · intro bq
      obtain ⟨a,p,ap,ab,pq⟩ := (read b q).mp bq
      exact rows F hf fix _ _ _ _ ap ab pq
    · intro bq
      obtain ⟨a,na,ab⟩ := aut_nmap_onto_l Z h (kids b q bq).1
      obtain ⟨p,pq⟩ := h.onto q (name_entry_l M nt bq).2
      have ba := aut_nmap_inverse_l Z h inv na ab
      exact (read b q).mpr ⟨a,p,rev b q a p bq ba ((inv q p).mpr pq),ab,pq⟩
  have same : u = t := by
    apply Z.1.eq_of_same_members
    intro z
    constructor
    · intro hz
      obtain ⟨a,p,pair,_⟩ := (name_unfold_l M (name_ops_l M Z) _ _).mp nu z hz
      obtain ⟨w,pair',hw⟩ := (eq a p).mp ⟨z,pair,hz⟩
      exact (kp_pair_l (ZF.modelsKP Z)).unique pair' pair ▸ hw
    · intro hz
      obtain ⟨a,p,pair,_⟩ := (name_unfold_l M (name_ops_l M Z) _ _).mp nt z hz
      obtain ⟨w,pair',hw⟩ := (eq a p).mpr ⟨z,pair,hz⟩
      exact (kp_pair_l (ZF.modelsKP Z)).unique pair' pair ▸ hw
  exact same ▸ tu

theorem stable (A : Pool K P) : CutStable K P := by
  intro n φ fc ρ adm t ht u nu spec
  have kid a p (ap : Entry_d M a p u) : Allowed K P a := by
    obtain ⟨_,⟨_,edge,_⟩,_⟩ := (spec a p).mp ap
    exact A.child ht edge
  apply sys.byRows Z (Fin.cases t ρ.bound) (Fin.cases ht adm) nu kid
  intro F hf fix a p b q ap ab pq
  have aut := (sys.acts F hf).aut
  obtain ⟨_,⟨r,ar,pr⟩,force⟩ := (spec a p).mp ap
  obtain ⟨s,rs⟩ := aut.total r (name_entry_l M ht.1 ar).2
  have bs := (nmap_entry_l M Z.1 (check_ind_l M Z) (KP.exists_pair (ZF.modelsKP Z))
    (fix 0) b s).mpr ⟨a,r,ar,ab,rs⟩
  refine (spec b q).mpr ⟨(aut.domain p q pq).2,⟨s,bs,(aut.order _ _ _ _ pq rs).mp pr⟩,?_⟩
  exact (symmetry Z (sys.acts F hf) φ fc (ρ.push a) (ρ.push b)
    (Fin.cases (kid _ _ ap) adm) (Fin.cases ab (fun i => fix i.succ)) t ht pq).mp force
end System
end KY.Guarded
