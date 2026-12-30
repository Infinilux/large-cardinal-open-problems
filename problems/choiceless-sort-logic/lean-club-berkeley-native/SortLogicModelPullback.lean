import SortLogicAtomicImage
import SortLogicActiveRegistry

/-!
Actual model data pulled back along the pointwise image of names.
Variable declarations (sort labels and finite sort configurations)
are fixed-value function graphs; ordinary constants and relation
interpretations are genuine graph restrictions pulled back by
Separation. Extra image names are discarded, and no choice is made.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theoremₛ sl_fixed_range_image_l {ω c N R j D D' B B' f f' v v'}
    (hω : M.IsOmega ω) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (hD : Rd_entry_d D D' j) (hB : Rd_entry_d B B' j) (hf : Rd_entry_d f f' j)
    (fn : M.IsSetFunctionFromTo I f D B)
    (fixed : ∀ z, M.mem z B → Rd_entry_d z z j)
    (hv : Rd_entry_d v v' j) :
    ∀ z, Rd_entry_d v z f ↔ Rd_entry_d v' z f' := by
  have fn' := fn0_function_l (ZF.modelsKP Z)
    ((map.function_l Z hω hN hN hm hm hD hB hf).mp (fn0_of_function_l (ZF.modelsKP Z) fn))
  intro z
  constructor
  · intro h
    exact (map.entry_l Z hω hN hN hm hm hv (fixed z (fn.output_mem_of_pairMember h)) hf).mp h
  · intro h
    have hvD := (map.member_l I Z hω hm hm hv hD).mpr (fn'.input_mem_of_pairMember h)
    obtain_dep ⟨w,hw,hvw⟩ := fn.2.2 v hvD
    have hvw' := (map.entry_l Z hω hN hN hm hm hv (fixed w hw) hf).mp hvw
    exact (fn'.1.2 v' w z hvw' h) ▸ hvw

/-- Finite natural sort configurations are fixed as actual graphs. -/
theoremₛ sl_config_fixed_l {ω c N R j n config}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (hn : M.mem n ω) (hc : M.mem config N)
    (fn : M.IsSetFunctionFromTo I config n ω) :
    Rd_entry_d config config j := by
  have nat := map.natural_l Z hω hN hN hm hm hωN
  exact map.fixed_function_l Z hω hN hN hm hm (nat n hn)
    (fun i hi => nat i (hω.transitive (ZF.modelsKP Z) n hn i hi)) hωN hc
    (fn0_of_function_l (ZF.modelsKP Z) fn) (fun _ y h => nat y (fn.output_mem_of_pairMember h))

/-- The graph pullback is an actual native set, for an arbitrary
relation interpretation, not merely one fixed arity or a function.
The range values can themselves be arbitrary sets. -/
theoremₛ sl_pullback_relation_l {L L' H E'}
    (hH : M.IsSetInjectionFromTo I H L L') :
    ∃ E, M.IsSetRelation I E ∧
      (∀ v z, Rd_entry_d v z E ↔ ∃ v', Rd_entry_d v v' H ∧ Rd_entry_d v' z E') ∧
      (∀ v v' z, Rd_entry_d v v' H → (Rd_entry_d v z E ↔ Rd_entry_d v' z E')) := by
  obtainₛ U1,h1 := ⟪⋃E'⟫
  obtainₛ Vals,h2 := ⟪⋃U1⟫
  have bound v z (h : Rd_entry_d v z E') : M.mem z Vals := by
    obtain_dep ⟨q,hq,hqE⟩ := h
    obtain_dep ⟨t,ht,hz⟩ := (kpair_union_l M hq z).mpr (Or.inr rfl)
    exact (h2 z).mpr ⟨t,(h1 t).mpr ⟨q,hqE,ht⟩,hz⟩
  obtainₛ Product,hProd := ⟪L × Vals⟫ using I
  obtainₛ E0,hE0 := ⟪q∈Product | ∃ v z v', kpair0_sat_l(q,v,z) ∧
    rd_entry0_sat_l(v,v',H) ∧ rd_entry0_sat_l(v',z,E')⟫
  have r (v z : M.Domain) : Rd_entry_d v z E0 ↔ ∃ v', Rd_entry_d v v' H ∧ Rd_entry_d v' z E' := by
    constructor
    · rintro ⟨q,hq,hqE⟩
      obtain_dep ⟨_,v0,z0,v',hq',hv,hz⟩ := (hE0 q).mp hqE
      obtain ⟨rfl,rfl⟩ := I.injective hq hq'
      exact ⟨v',hv,hz⟩
    · rintro ⟨v',hv,hz⟩
      obtain_dep ⟨q,hq⟩ := I.total v z
      exact ⟨q,hq,(hE0 q).mpr ⟨(hProd q).mpr ⟨v,hH.1.input_mem_of_pairMember hv,
        z,bound v' z hz,hq⟩,v,z,v',hq,hv,hz⟩⟩
  refine ⟨E0,fun q hq => ?_,r,fun v v' z hv => (r v z).trans ?_⟩
  · obtain_dep ⟨_,v,z,_,hq',_,_⟩ := (hE0 q).mp hq
    exact ⟨v,z,hq'⟩
  · constructor
    · rintro ⟨w,hw,hz⟩
      exact (hH.1.1.2 v w v' hw hv) ▸ hz
    · intro h
      exact ⟨v',hv,h⟩

/-- A pullback of a constant interpretation is itself a real function.
A relation-symbol interpretation is pulled back by the same theorem. -/
theoremₛ sl_pullback_function_l {L L' H J'}
    (hH : M.IsSetInjectionFromTo I H L L')
    (hJ' : M.IsSetFunction I J') :
    ∃ J, M.IsSetFunction I J ∧
      (∀ v z, Rd_entry_d v z J ↔ ∃ v', Rd_entry_d v v' H ∧ Rd_entry_d v' z J') ∧
      (∀ v v' z, Rd_entry_d v v' H → (Rd_entry_d v z J ↔ Rd_entry_d v' z J')) := by
  obtain_dep ⟨J,hJ,r,point⟩ := sl_pullback_relation_l Z (E':=J') hH
  refine ⟨J,⟨hJ,fun v x y hx hy => ?_⟩,r,point⟩
  obtain_dep ⟨v',hv,hx'⟩ := (r v x).mp hx
  exact hJ'.2 v' x y hx' ((point v v' y hv).mp hy)

/-- Contextual variable declaration matching + the exact active
restrictions make every permitted value agree. Missing extra target
labels cause no issue because only the actual old-name injection is
queried. -/
theoremₛ sl_active_perm_image_l {D AllInd AllInd' AllRel AllRel' Vind Vind' Vrel Vrel' P P' H}
    (old : SL_active_registry_d Z D AllInd AllRel Vind Vrel)
    (new : SL_active_registry_d Z D AllInd' AllRel' Vind' Vrel')
    (ind : ∀ v v' s, Rd_entry_d v v' H → (Rd_entry_d v s AllInd ↔ Rd_entry_d v' s AllInd'))
    (rel : ∀ v v' c, Rd_entry_d v v' H → (Rd_entry_d v c AllRel ↔ Rd_entry_d v' c AllRel'))
    (read : ∀ v z, Rd_entry_d v z P ↔ SL_value_d I D Vind Vrel v z)
    (read' : ∀ v z, Rd_entry_d v z P' ↔ SL_value_d I D Vind' Vrel' v z) :
    ∀ v v' z, Rd_entry_d v v' H → (Rd_entry_d v z P ↔ Rd_entry_d v' z P') := by
  intro v v' z hv
  rw [read,read']
  apply sl_value_rename_l I
  · intro s
    rw [old.1,new.1]
    exact and_congr (ind v v' s hv) Iff.rfl
  · intro c
    rw [old.2,new.2]
    exact and_congr (rel v v' c hv) Iff.rfl

#print axioms sl_fixed_range_image_l
#print axioms sl_config_fixed_l
#print axioms sl_pullback_relation_l
#print axioms sl_pullback_function_l
#print axioms sl_active_perm_image_l
end YesMetaZFC.SetTheory.Internal
