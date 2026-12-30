import ClubBerkeleySmallSyntax
import RankedTruthRenaming

/-!
The pointwise image renaming itself is an actual internal bijection,
not a host function. Finite tuple components and finite tags are
transported by native elementarity. At an infinitary constituent set the
small-index lemma makes the image exactly pointwise. These lemmas give
the structural part of renaming independently of satisfaction.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theoremₛ cb_image_bijection_l {ω c N j X}
    (map : Smap_d I ω c c N N j) (hX : M.MemberSubset X N) :
    ∃ F Y, M.IsSetBijectionFromTo I F X Y ∧ M.MemberSubset Y N ∧
      (∀ x y, Rd_entry_d x y F ↔ M.mem x X ∧ Rd_entry_d x y j) ∧
      (∀ y, M.mem y Y ↔ ∃ x, M.mem x X ∧ Rd_entry_d x y j) := by
  obtain_dep ⟨F,hF⟩ := ZF.exists_restriction Z I j X
  have fn := hF.isSetFunctionFromTo map.1.1 hX
  obtain_dep ⟨Y,hY⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have read (x y : M.Domain) := hF.2 x y
  have yr (y : M.Domain) : M.mem y Y ↔ ∃ x, M.mem x X ∧ Rd_entry_d x y j :=
    (hY y).trans ⟨fun ⟨x,h⟩ => ⟨x,(read x y).mp h⟩,fun ⟨x,h⟩ => ⟨x,(read x y).mpr h⟩⟩
  have fny : M.IsSetFunctionFromTo I F X Y := by
    refine ⟨fn.1,fn.2.1,fun x hx => ?_⟩
    obtain_dep ⟨y,_,hxy⟩ := fn.2.2 x hx
    exact ⟨y,(hY y).mpr ⟨x,hxy⟩,hxy⟩
  refine ⟨F,Y,⟨⟨fny,?_⟩,?_⟩,?_,read,yr⟩
  · intro x y z hx hy
    exact map.1.2 x y z ((read x z).mp hx).2 ((read y z).mp hy).2
  · intro y hy
    obtain_dep ⟨x,hxy⟩ := (hY y).mp hy
    exact ⟨x,fn.input_mem_of_pairMember hxy,hxy⟩
  · intro y hy
    obtain_dep ⟨x,_,hxy⟩ := (yr y).mp hy
    exact map.1.1.output_mem_of_pairMember hxy

/-- Components of every actual syntax tuple are mapped componentwise.
This applies also to variable and symbol tags and finite argument
lists (iterating the pair lemma), independently of the logical level. -/
theoremₛ cb_tagged_pair_image_l {ω c N R j p p' tag x y}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (htag : M.mem tag ω) (hp : Rd_entry_d p p' j)
    (code : KPair_d M p tag x) (hx : Rd_entry_d x y j) :
    KPair_d M p' tag y := by
  have fixed := map.natural_l Z hω hN hN hm hm hωN tag htag
  exact (map.kpair_l Z hω hN hN hm hm hp fixed hx).mp code

/-- The image graph on the whole relevant syntax support respects a
conjunction's actual child membership in both directions. No extra
image child can appear. -/
theoremₛ cb_conjunction_image_exact_l {ω c N R j lam μ U Nodes F Nodes' X X' ν f}
    (hω : M.IsOmega ω) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (oLam : M.IsOrdinal lam) (hμLam : M.mem μ lam)
    (fix : ∀ i, M.mem i μ → Rd_entry_d i i j)
    (indexBound : ∀ A α g, M.MemberSubset A U → M.mem α lam →
      M.IsSetInjectionFromTo I g A α → M.mem g N)
    (hXU : M.MemberSubset X U) (hXNodes : M.MemberSubset X Nodes)
    (hF : M.IsSetBijectionFromTo I F Nodes Nodes')
    (read : ∀ x y, Rd_entry_d x y F ↔ M.mem x Nodes ∧ Rd_entry_d x y j)
    (hX : Rd_entry_d X X' j) (hν : M.mem ν μ)
    (inj : M.IsSetInjectionFromTo I f X ν) :
    (∀ q, M.mem q X → ∃ q', M.mem q' X' ∧ Rd_entry_d q q' F) ∧
    (∀ q', M.mem q' X' → ∃ q, M.mem q X ∧ Rd_entry_d q q' F) := by
  have exactImage := cb_small_index_exact_l Z hω hN hm map oLam hμLam fix indexBound hXU hX hν inj
  constructor
  · intro q hq
    obtain_dep ⟨q',_,hqq'⟩ := hF.1.1.2.2 q (hXNodes q hq)
    exact ⟨q',(exactImage q').mpr ⟨q,hq,((read q q').mp hqq').2⟩,hqq'⟩
  · intro q' hq'
    obtain_dep ⟨q,hq,hqq'⟩ := (exactImage q').mp hq'
    exact ⟨q,hq,(read q q').mpr ⟨hXNodes q hq,hqq'⟩⟩

#print axioms cb_image_bijection_l
#print axioms cb_tagged_pair_image_l
#print axioms cb_conjunction_image_exact_l
end YesMetaZFC.SetTheory.Internal
