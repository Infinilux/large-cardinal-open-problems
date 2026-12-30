import SortLogicVocabulary

/-! Native vocabulary code image, with every declaration component
recovered as an actual pointwise image of its source field. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theoremₛ sl_pair_fields_image_l {ω c N R j p p' a b a' b'}
    (hω : M.IsOmega ω) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (hp : Rd_entry_d p p' j) (h : KPair_d M p a b) (h' : KPair_d M p' a' b') :
    Rd_entry_d a a' j ∧ Rd_entry_d b b' j := by
  obtain_dep ⟨x,y,_,_,hc,hx,hy⟩ := map.kpair_preimage_l Z hω hN hN hm hm hp h'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M hc h
  exact ⟨hx,hy⟩

theoremₛ sl_vocab_fields_image_l
    {ω c N R j τ τ' L S Vi Vr C AI AR CL CT RL RT RC FL FA
      L' S' Vi' Vr' C' AI' AR' CL' CT' RL' RT' RC' FL' FA'}
    (hω : M.IsOmega ω) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (hτ : Rd_entry_d τ τ' j)
    (h : SL_vocabcode_d τ L S Vi Vr C AI AR CL CT RL RT RC FL FA)
    (h' : SL_vocabcode_d τ' L' S' Vi' Vr' C' AI' AR' CL' CT' RL' RT' RC' FL' FA') :
    Rd_entry_d L L' j ∧ Rd_entry_d S S' j ∧
    Rd_entry_d Vi Vi' j ∧ Rd_entry_d Vr Vr' j ∧ Rd_entry_d C C' j ∧
    Rd_entry_d AI AI' j ∧ Rd_entry_d AR AR' j ∧ Rd_entry_d CL CL' j ∧ Rd_entry_d CT CT' j ∧
    Rd_entry_d RL RL' j ∧ Rd_entry_d RT RT' j ∧ Rd_entry_d RC RC' j ∧ Rd_entry_d FL FL' j ∧ Rd_entry_d FA FA' j := by
  obtain_dep ⟨a,b,c0,d,e,f,g,h0,i,j0,k,l,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12⟩ := h
  obtain_dep ⟨a',b',c0',d',e',f',g',h0',i',j0',k',l',p0',p1',p2',p3',p4',p5',p6',p7',p8',p9',p10',p11',p12'⟩ := h'
  obtain ⟨e0,ea⟩ := sl_pair_fields_image_l Z hω hN hm map hτ p0 p0'
  obtain ⟨e1,eb⟩ := sl_pair_fields_image_l Z hω hN hm map ea p1 p1'
  obtain ⟨e2,ec⟩ := sl_pair_fields_image_l Z hω hN hm map eb p2 p2'
  obtain ⟨e3,ed⟩ := sl_pair_fields_image_l Z hω hN hm map ec p3 p3'
  obtain ⟨e4,ee⟩ := sl_pair_fields_image_l Z hω hN hm map ed p4 p4'
  obtain ⟨e5,ef⟩ := sl_pair_fields_image_l Z hω hN hm map ee p5 p5'
  obtain ⟨e6,eg⟩ := sl_pair_fields_image_l Z hω hN hm map ef p6 p6'
  obtain ⟨e7,eh⟩ := sl_pair_fields_image_l Z hω hN hm map eg p7 p7'
  obtain ⟨e8,ei⟩ := sl_pair_fields_image_l Z hω hN hm map eh p8 p8'
  obtain ⟨e9,ej⟩ := sl_pair_fields_image_l Z hω hN hm map ei p9 p9'
  obtain ⟨e10,ek⟩ := sl_pair_fields_image_l Z hω hN hm map ej p10 p10'
  obtain ⟨e11,el⟩ := sl_pair_fields_image_l Z hω hN hm map ek p11 p11'
  obtain ⟨e12,e13⟩ := sl_pair_fields_image_l Z hω hN hm map el p12 p12'
  exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13⟩

/-- The fixed natural-index vocabulary sort set is unchanged. -/
theoremₛ sl_sortset_image_eq_l {ω c N R j S S'}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (hS : Rd_entry_d S S' j) (sub : M.MemberSubset S ω) : S=S' := by
  have fixω := map.omega_l I Z hω hN hN hm hm hωN
  have fixed := map.fixed_subset_l Z hω hN hN hm hm fixω
    (fun i hi => map.natural_l Z hω hN hN hm hm hωN i hi)
    (map.1.1.input_mem_of_pairMember hS) sub
  exact (map.1.1.1.2 S S' S hS fixed).symm

#print axioms sl_vocab_fields_image_l
#print axioms sl_sortset_image_eq_l
end YesMetaZFC.SetTheory.Internal
