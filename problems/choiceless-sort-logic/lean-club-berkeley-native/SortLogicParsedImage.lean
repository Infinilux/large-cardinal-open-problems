import SortLogicLegalNames
import SortLogicModelPullback

/-!
The exact parser tables produced by actual compilation commute with
the genuine source-to-image node and name graphs: negation, ordinary
quantification, WF, conjunctions, and sort-transition binders.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theoremₛ sl_unary_table_image_l {ω c N R j tag Nodes Nodes' E E' F p p' q q'}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j) (htag : M.mem tag ω)
    (f : M.IsSetBijectionFromTo I F Nodes Nodes')
    (rf : ∀ p p', Rd_entry_d p p' F ↔ M.mem p Nodes ∧ Rd_entry_d p p' j)
    (r : ∀ p q, Rd_entry_d p q E ↔ M.mem p Nodes ∧ SL_u_code_d tag p q)
    (r' : ∀ p q, Rd_entry_d p q E' ↔ M.mem p Nodes' ∧ SL_u_code_d tag p q)
    (hp : Rd_entry_d p p' F) (hq : Rd_entry_d q q' F) :
    Rd_entry_d p q E ↔ Rd_entry_d p' q' E' := by
  have jp := ((rf p p').mp hp).2
  have jq := ((rf q q').mp hq).2
  rw [r,r']
  constructor
  · intro h
    exact ⟨f.1.1.output_mem_of_pairMember hp,
      cb_tagged_pair_image_l Z hω hωN hN hm map htag jp h.2 jq⟩
  · intro h
    obtain_dep ⟨q0,_,hc,hq0⟩ := sl_u_code_preimage_l Z hω hωN hN hm map htag jp h.2
    have eq := map.1.2 q0 q q' hq0 jq
    exact ⟨f.1.1.input_mem_of_pairMember hp,eq ▸ hc⟩

theoremₛ sl_binary_child_image_l {ω c N R j tag Nodes Nodes' E E' F p p' q q'}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j) (htag : M.mem tag ω)
    (f : M.IsSetBijectionFromTo I F Nodes Nodes')
    (rf : ∀ p p', Rd_entry_d p p' F ↔ M.mem p Nodes ∧ Rd_entry_d p p' j)
    (r : ∀ p q, Rd_entry_d p q E ↔ M.mem p Nodes ∧ ∃ v, SL_b_code_d tag p v q)
    (r' : ∀ p q, Rd_entry_d p q E' ↔ M.mem p Nodes' ∧ ∃ v, SL_b_code_d tag p v q)
    (hp : Rd_entry_d p p' F) (hq : Rd_entry_d q q' F) :
    Rd_entry_d p q E ↔ Rd_entry_d p' q' E' := by
  have jp := ((rf p p').mp hp).2
  have jq := ((rf q q').mp hq).2
  rw [r,r']
  constructor
  · rintro ⟨_,v,x,hx,hvx⟩
    have hv := (hvx.mem_l M hN (hx.mem_l M hN (map.1.1.input_mem_of_pairMember jp)).2).1
    obtain_dep ⟨v',_,hvv'⟩ := map.1.1.2.2 v hv
    exact ⟨f.1.1.output_mem_of_pairMember hp,v',sl_b_code_image_l Z hω hωN hN hm map htag jp hvv' jq ⟨x,hx,hvx⟩⟩
  · rintro ⟨_,v',hc⟩
    obtain_dep ⟨v,q0,_,_,h,_,hq0⟩ := sl_b_code_preimage_l Z hω hωN hN hm map htag jp hc
    have eq := map.1.2 q0 q q' hq0 jq
    exact ⟨f.1.1.input_mem_of_pairMember hp,v,eq ▸ h⟩

/-- The actual binder of an existential or sort quantifier is carried
by the name graph, including the converse. -/
theoremₛ sl_binder_image_l {ω c N R j tag Nodes Nodes' E E' F L H p p'}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j) (htag : M.mem tag ω)
    (f : M.IsSetBijectionFromTo I F Nodes Nodes')
    (rf : ∀ p p', Rd_entry_d p p' F ↔ M.mem p Nodes ∧ Rd_entry_d p p' j)
    (rh : ∀ v v', Rd_entry_d v v' H ↔ M.mem v L ∧ Rd_entry_d v v' j)
    (r : ∀ p v, Rd_entry_d p v E ↔ M.mem p Nodes ∧ ∃ q, SL_b_code_d tag p v q)
    (r' : ∀ p v, Rd_entry_d p v E' ↔ M.mem p Nodes' ∧ ∃ q, SL_b_code_d tag p v q)
    (hp : Rd_entry_d p p' F)
    (names : ∀ v q, SL_b_code_d tag p v q → M.mem v L) :
    (∀ v, Rd_entry_d p v E → ∃ v', Rd_entry_d p' v' E' ∧ Rd_entry_d v v' H) ∧
    (∀ v', Rd_entry_d p' v' E' → ∃ v, Rd_entry_d p v E ∧ Rd_entry_d v v' H) := by
  have jp := ((rf p p').mp hp).2
  constructor
  · intro v hv
    obtain_dep ⟨_,q,x,hx,hvq⟩ := (r p v).mp hv
    have both := hvq.mem_l M hN (hx.mem_l M hN (map.1.1.input_mem_of_pairMember jp)).2
    obtain_dep ⟨v',_,hvv'⟩ := map.1.1.2.2 v both.1
    obtain_dep ⟨q',_,hqq'⟩ := map.1.1.2.2 q both.2
    exact ⟨v',(r' p' v').mpr ⟨f.1.1.output_mem_of_pairMember hp,q',
      sl_b_code_image_l Z hω hωN hN hm map htag jp hvv' hqq' ⟨x,hx,hvq⟩⟩,
      (rh v v').mpr ⟨names v q ⟨x,hx,hvq⟩,hvv'⟩⟩
  · intro v' hv'
    obtain_dep ⟨_,q',hc⟩ := (r' p' v').mp hv'
    obtain_dep ⟨v,q,_,_,h,hvv',_⟩ := sl_b_code_preimage_l Z hω hωN hN hm map htag jp hc
    exact ⟨v,(r p v).mpr ⟨f.1.1.input_mem_of_pairMember hp,q,h⟩,
      (rh v v').mpr ⟨names v q h,hvv'⟩⟩

/-- WF binders are pairs of actual names. Both names, not merely
the outer payload, are carried by the name image graph. -/
theoremₛ sl_wf_binder_image_l {ω c N R j tag Nodes Nodes' E E' F L H p p'}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j) (htag : M.mem tag ω)
    (f : M.IsSetBijectionFromTo I F Nodes Nodes')
    (rf : ∀ p p', Rd_entry_d p p' F ↔ M.mem p Nodes ∧ Rd_entry_d p p' j)
    (rh : ∀ v v', Rd_entry_d v v' H ↔ M.mem v L ∧ Rd_entry_d v v' j)
    (r : ∀ p v, Rd_entry_d p v E ↔ M.mem p Nodes ∧ ∃ q, SL_b_code_d tag p v q)
    (r' : ∀ p v, Rd_entry_d p v E' ↔ M.mem p Nodes' ∧ ∃ q, SL_b_code_d tag p v q)
    (hp : Rd_entry_d p p' F)
    (names : ∀ w q, SL_b_code_d tag p w q → ∃ v u, KPair_d M w v u ∧ M.mem v L ∧ M.mem u L) :
    (∀ v w k, KPair_d M k v w → Rd_entry_d p k E →
      ∃ v' w' k', KPair_d M k' v' w' ∧ Rd_entry_d p' k' E' ∧
        Rd_entry_d v v' H ∧ Rd_entry_d w w' H) ∧
    (∀ v' w' k', KPair_d M k' v' w' → Rd_entry_d p' k' E' →
      ∃ v w k, KPair_d M k v w ∧ Rd_entry_d p k E ∧
        Rd_entry_d v v' H ∧ Rd_entry_d w w' H) := by
  have jp := ((rf p p').mp hp).2
  constructor
  · intro v w k hk hpk
    obtain_dep ⟨_,q,x,hx,hkq⟩ := (r p k).mp hpk
    obtain_dep ⟨v0,w0,hk0,hvL,hwL⟩ := names k q ⟨x,hx,hkq⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hk hk0
    have both := hkq.mem_l M hN (hx.mem_l M hN (map.1.1.input_mem_of_pairMember jp)).2
    have hvw := hk.mem_l M hN both.1
    obtain_dep ⟨k',_,hkk'⟩ := map.1.1.2.2 k both.1
    obtain_dep ⟨q',_,hqq'⟩ := map.1.1.2.2 q both.2
    obtain_dep ⟨v',_,hvv'⟩ := map.1.1.2.2 v hvw.1
    obtain_dep ⟨w',_,hww'⟩ := map.1.1.2.2 w hvw.2
    exact ⟨v',w',k',(map.kpair_l Z hω hN hN hm hm hkk' hvv' hww').mp hk,
      (r' p' k').mpr ⟨f.1.1.output_mem_of_pairMember hp,q',sl_b_code_image_l Z hω hωN hN hm map htag jp hkk' hqq' ⟨x,hx,hkq⟩⟩,
      (rh v v').mpr ⟨hvL,hvv'⟩,(rh w w').mpr ⟨hwL,hww'⟩⟩
  · intro v' w' k' hk' hpk'
    obtain_dep ⟨_,q',hc⟩ := (r' p' k').mp hpk'
    obtain_dep ⟨k,q,_,_,h,hkk',_⟩ := sl_b_code_preimage_l Z hω hωN hN hm map htag jp hc
    obtain_dep ⟨v,w,_,_,hk,hvv',hww'⟩ := map.kpair_preimage_l Z hω hN hN hm hm hkk' hk'
    obtain_dep ⟨v0,w0,hk0,hvL,hwL⟩ := names k q h
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hk hk0
    exact ⟨v,w,k,hk,(r p k).mpr ⟨f.1.1.input_mem_of_pairMember hp,q,h⟩,
      (rh v v').mpr ⟨hvL,hvv'⟩,(rh w w').mpr ⟨hwL,hww'⟩⟩

/-- Exact conjunction coverage is bidirectional, using small-index
image recovery and actual support membership in the renamed graph. -/
theoremₛ sl_con_table_image_l {ω c N R j lam μ U tag Nodes Nodes' E E' F p p'}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j) (htag : M.mem tag ω)
    (oLam : M.IsOrdinal lam) (hμLam : M.mem μ lam)
    (fix : ∀ i, M.mem i μ → Rd_entry_d i i j)
    (indexBound : ∀ A α g, M.MemberSubset A U → M.mem α lam →
      M.IsSetInjectionFromTo I g A α → M.mem g N)
    (hU : M.TransitiveSet U) (hUN : M.MemberSubset U N)
    (hNodes : M.MemberSubset Nodes U)
    (f : M.IsSetBijectionFromTo I F Nodes Nodes')
    (rf : ∀ p p', Rd_entry_d p p' F ↔ M.mem p Nodes ∧ Rd_entry_d p p' j)
    (r : ∀ p A, Rd_entry_d p A E ↔ M.mem p Nodes ∧ SL_u_code_d tag p A)
    (r' : ∀ p A, Rd_entry_d p A E' ↔ M.mem p Nodes' ∧ SL_u_code_d tag p A)
    (hp : Rd_entry_d p p' F)
    (inside : ∀ A, SL_u_code_d tag p A → M.MemberSubset A Nodes)
    (width : ∀ A, SL_u_code_d tag p A → ∃ ν, M.mem ν μ ∧ ∃ g, M.IsSetInjectionFromTo I g A ν) :
    (∀ A, Rd_entry_d p A E → ∃ A', Rd_entry_d p' A' E' ∧
      (∀ q, M.mem q A → ∃ q', M.mem q' A' ∧ Rd_entry_d q q' F) ∧
      (∀ q', M.mem q' A' → ∃ q, M.mem q A ∧ Rd_entry_d q q' F)) ∧
    (∀ A', Rd_entry_d p' A' E' → ∃ A, Rd_entry_d p A E ∧
      (∀ q, M.mem q A → ∃ q', M.mem q' A' ∧ Rd_entry_d q q' F) ∧
      (∀ q', M.mem q' A' → ∃ q, M.mem q A ∧ Rd_entry_d q q' F)) := by
  have jp := ((rf p p').mp hp).2
  have hpU := hNodes p (f.1.1.input_mem_of_pairMember hp)
  have children A A' (hc : SL_u_code_d tag p A) (hAA' : Rd_entry_d A A' j) :
      (∀ q, M.mem q A → ∃ q', M.mem q' A' ∧ Rd_entry_d q q' F) ∧
      (∀ q', M.mem q' A' → ∃ q, M.mem q A ∧ Rd_entry_d q q' F) := by
      obtain_dep ⟨ν,hν,g,hg⟩ := width A hc
      exact cb_conjunction_image_exact_l Z hω hN hm map oLam hμLam fix indexBound
        (fun q hq => hNodes q (inside A hc q hq)) (inside A hc) f rf hAA' hν hg
  constructor
  · intro A hA
    have hc := ((r p A).mp hA).2
    obtain_dep ⟨A',_,hAA'⟩ := map.1.1.2.2 A (hUN A (hc.mem_l M hU hpU).2)
    exact ⟨A',(r' p' A').mpr ⟨f.1.1.output_mem_of_pairMember hp,
      cb_tagged_pair_image_l Z hω hωN hN hm map htag jp hc hAA'⟩,children A A' hc hAA'⟩
  · intro A' hA'
    obtain_dep ⟨A,_,hc,hAA'⟩ := sl_u_code_preimage_l Z hω hωN hN hm map htag jp ((r' p' A').mp hA').2
    exact ⟨A,(r p A).mpr ⟨f.1.1.input_mem_of_pairMember hp,hc⟩,children A A' hc hAA'⟩

#print axioms sl_unary_table_image_l
#print axioms sl_binary_child_image_l
#print axioms sl_binder_image_l
#print axioms sl_wf_binder_image_l
#print axioms sl_con_table_image_l
end YesMetaZFC.SetTheory.Internal
