import KY.Cuts

/-! Pairing, union and power set from the same two syntactic guard
checks as collection and separation. The bound in the power-set
proof depends on a source support and not on the proposed subset. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel
universe u
variable {M : Structure.{u}} {K : Guard} {P : Order M}
variable (A : Pool K P) {G : M.Domain → Prop} (Z : M.Models ZF)
  (g : Generic_d M P.B P.R P.z G)
local_alias "W" => model A G

variable (cover : Covers K P) (stable : CutStable K P)
include Z g

theorem foundation (X : W.Domain) (ne : ∃ x, W.mem x X) :
    ∃ x, W.mem x X ∧ ∀ y, W.mem y X → ¬ W.mem y x := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb,minimal⟩ := internal_foundation_l P.laws Z g X.val ⟨a.val,ha⟩
  obtain ⟨x,rfl⟩ := transitive A Z g X hb
  exact ⟨x,hb,fun y hy => minimal y.val hy⟩

include stable in
theorem empty : ∃ e : W.Domain, ∀ y, ¬ W.mem y e := by
  obtain ⟨x⟩ := W.nonempty
  obtain ⟨e,h⟩ := separation A Z g stable (n := 0) .falsum True.intro
    ⟨Fin.elim0,fun _ => x⟩ x
  exact ⟨e,fun y hy => ((h y).mp hy).2⟩

include cover stable
theorem pairing (x y : W.Domain) :
    ∃ t : W.Domain, ∀ a, W.mem a t ↔ a = x ∨ a = y := by
  obtain ⟨s,hx⟩ := representative A x
  obtain ⟨u,hy⟩ := representative A y
  obtainₛ S,hS := ⟪{s,u}⟫
  obtain ⟨T,hit⟩ := coverValue A Z g cover S
  let φ : Formula 1 3 := .disj (Formula.extensionalEq .newest (.bound 1))
    (Formula.extensionalEq .newest (.bound 2))
  let η : Env W 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
  obtain ⟨t,ht⟩ := separation A Z g stable φ (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]) η T
  refine ⟨t,fun a => ?_⟩
  have h := ht a
  simp only [φ,Formula.satisfies_disj_iff,Formula.satisfies_extensionalEq_iff_eq (ext A Z g)] at h
  refine h.trans ⟨And.right,fun ha => ⟨?_,ha⟩⟩
  rcases ha with rfl | rfl
  · exact hit s ((hS s).mpr (.inl rfl)) _ hx
  · exact hit u ((hS u).mpr (.inr rfl)) _ hy

theorem unions (X : W.Domain) :
    ∃ t : W.Domain, ∀ a, W.mem a t ↔ ∃ y, W.mem y X ∧ W.mem a y := by
  obtain ⟨u,hx⟩ := representative A X
  obtain ⟨S,hs,supp⟩ := hx.1.1
  obtain ⟨T,hit⟩ := coverValue A Z g cover S
  let φ : Formula 1 2 := .existsE (.conj (.mem .newest (.bound 2)) (.mem (.bound 1) .newest))
  let η : Env W 1 := ⟨fun _ => X,fun _ => X⟩
  obtain ⟨t,ht⟩ := separation A Z g stable φ (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]) η T
  refine ⟨t,fun a => ?_⟩
  have h := ht a
  simp only [φ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff] at h
  refine h.trans ⟨And.right,fun ha => ⟨?_,ha⟩⟩
  obtain ⟨y,hy,ay⟩ := ha
  obtain ⟨b,p,bp,_,vb⟩ := (qval_mem_l P.laws Z g hx.2).mp hy
  obtain ⟨c,r,cr,_,vc⟩ := (qval_mem_l P.laws Z g vb).mp ay
  exact hit c (supp_entry_l M supp (supp_entry_l M supp hs bp).1 cr).1 a
    ⟨A.child (A.child hx.1 bp) cr,vc⟩

theorem power (X : W.Domain) :
    ∃ t : W.Domain, ∀ Y, W.mem Y t ↔ ∀ x, W.mem x Y → W.mem x X := by
  obtain ⟨u,hx⟩ := representative A X
  obtain ⟨S,hs,supp⟩ := hx.1.1
  let I := kp_pair_l (ZF.modelsKP Z)
  let B := P.B
  obtainₛ R,hR := ⟪S × B⟫ using I
  obtainₛ D,hD := ⟪𝒫(R)⟫
  obtain ⟨T,hit⟩ := coverValue A Z g cover D
  let η : Env W 1 := ⟨fun _ => X,fun _ => X⟩
  let φ : Formula 1 2 := Formula.subset .newest (.bound 1)
  obtain ⟨t,ht⟩ := separation A Z g stable φ (by simp -implicitDefEqProofs [φ]) η T
  refine ⟨t,fun Y => ?_⟩
  have h := ht Y
  simp only [φ,Formula.satisfies_subset_iff] at h
  refine h.trans ⟨And.right,fun sub => ⟨?_,sub⟩⟩
  let e : Env W 1 := ⟨fun _ => Y,fun _ => Y⟩
  let ψ : Formula 1 2 := .mem .newest (.bound 1)
  obtain ⟨q,Y',vy,raw,hy⟩ := cut A Z g stable ψ (by simp -implicitDefEqProofs [ψ,Definitional.Formula.FreeClosed]) e hx hs supp
  have small : M.mem q D := by
    apply (hD q).mpr
    intro r hr
    obtain ⟨a,p,ha,hp,pair⟩ := raw r hr
    exact (hR r).mpr ⟨a,ha,p,hp,pair⟩
  have same : Y' = Y := by
    apply (ext A Z g).eq_of_same_members
    intro x
    have eq := hy x
    simp only [ψ,Formula.satisfies_mem_iff] at eq
    exact eq.trans ⟨And.right,fun h => ⟨sub x h,h⟩⟩
  exact same ▸ hit q small Y' vy
end KY.Guarded
