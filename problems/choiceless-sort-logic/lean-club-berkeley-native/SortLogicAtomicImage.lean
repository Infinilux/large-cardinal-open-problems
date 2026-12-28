import SortLogicLocalBisim
import SortLogicSyntaxImage

/-!
Image coherence for actual finite argument sequences and source atom
codes. Finite natural indices are fixed by the elementary map, but
arbitrary set-valued symbol and variable names need not be fixed.
Their native pointwise image graph is used throughout.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- A finite actual argument sequence is mapped pointwise with its
arity and every coordinate fixed; even if the image name set is
larger, no extra arguments can occur. -/
theoremₛ sl_arg_image_l {ω c N R j L L' H f f' n}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (hL : Rd_entry_d L L' j) (hf : Rd_entry_d f f' j) (hn : M.mem n ω)
    (fn : M.IsSetFunctionFromTo I f n L)
    (read : ∀ v v', Rd_entry_d v v' H ↔ M.mem v L ∧ Rd_entry_d v v' j) :
    SLArgsMatch I H f f' := by
  have fixed := map.natural_l Z hω hN hN hm hm hωN n hn
  have fn' := fn0_function_l (ZF.modelsKP Z)
    ((map.function_l Z hω hN hN hm hm fixed hL hf).mp (fn0_of_function_l (ZF.modelsKP Z) fn))
  have fixIdx i (hi : M.mem i n) := map.natural_l Z hω hN hN hm hm hωN i
    (hω.transitive (ZF.modelsKP Z) n hn i hi)
  have forward i v (h : Rd_entry_d i v f) :
      ∃ v', Rd_entry_d i v' f' ∧ Rd_entry_d v v' H := by
    have hvL := fn.output_mem_of_pairMember h
    obtain_dep ⟨v',_,hvv'⟩ := map.1.1.2.2 v
      (hN L (map.1.1.input_mem_of_pairMember hL) v hvL)
    exact ⟨v',(map.entry_l Z hω hN hN hm hm (fixIdx i (fn.input_mem_of_pairMember h)) hvv' hf).mp h,
      (read v v').mpr ⟨hvL,hvv'⟩⟩
  refine ⟨forward,fun i v' h => ?_⟩
  obtain_dep ⟨v,hv,hiv⟩ := fn.2.2 i (fn'.input_mem_of_pairMember h)
  obtain_dep ⟨w',hiw',hvw'⟩ := forward i v hiv
  have eq := fn'.1.2 i w' v' hiw' h
  exact ⟨v,hiv,eq ▸ hvw'⟩

/-- Actual source atom formation conditions needed by renaming. This
retains the finite argument graph condition and explicit name set
rather than silently requiring every symbol to be ordinal-definable. -/
structure SLAtomNames (te tr tv p L ω : M.Domain) : Prop where
  eqNames : ∀ x y, RankedRelationalTruth.BinTag_d I te p x y → M.mem x L ∧ M.mem y L
  relNames : ∀ s f, RankedRelationalTruth.BinTag_d I tr p s f →
    M.mem s L ∧ ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I f n L
  varNames : ∀ s f, RankedRelationalTruth.BinTag_d I tv p s f →
    M.mem s L ∧ ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I f n L

/-- Every image atom is precisely the relabeling of a source atom.
The semantic proof then invokes sl_atom_bisim_l, not any unchecked
satisfaction absoluteness of the elementary embedding's domain. -/
theoremₛ sl_atom_code_match_image_l {ω c N R j L L' H te tr tv p p'}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (hL : Rd_entry_d L L' j) (hp : Rd_entry_d p p' j)
    (tags : M.mem te ω ∧ M.mem tr ω ∧ M.mem tv ω)
    (names : SLAtomNames Z te tr tv p L ω)
    (read : ∀ v v', Rd_entry_d v v' H ↔ M.mem v L ∧ Rd_entry_d v v' j) :
    SLAtomCodeMatch I te tr tv p p' H := by
  have bin (tag p x y : M.Domain) : RankedRelationalTruth.BinTag_d I tag p x y ↔ SL_b_code_d tag p x y := by
    exact ⟨fun ⟨q,hq,hp⟩ => ⟨q,hp,hq⟩,fun ⟨q,hp,hq⟩ => ⟨q,hq,hp⟩⟩
  have namesImage v (hv : M.mem v L) :
      ∃ v', Rd_entry_d v v' j ∧ Rd_entry_d v v' H := by
    obtain_dep ⟨v',_,hvv'⟩ := map.1.1.2.2 v
      (hN L (map.1.1.input_mem_of_pairMember hL) v hv)
    exact ⟨v',hvv',(read v v').mpr ⟨hv,hvv'⟩⟩
  have relForward (t : M.Domain) (ht : M.mem t ω)
      (legal : ∀ s f, RankedRelationalTruth.BinTag_d I t p s f →
        M.mem s L ∧ ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I f n L) :
      ∀ s f, RankedRelationalTruth.BinTag_d I t p s f →
        ∃ s' f', RankedRelationalTruth.BinTag_d I t p' s' f' ∧
          Rd_entry_d s s' H ∧ SLArgsMatch I H f f' := by
    intro s f h
    obtain_dep ⟨hs,n,hn,fn⟩ := legal s f h
    obtain_dep ⟨s',hss',hH⟩ := namesImage s hs
    obtain_dep ⟨x,hx,hxf⟩ := (bin t p s f).mp h
    have hfN := (hxf.mem_l M hN (hx.mem_l M hN (map.1.1.input_mem_of_pairMember hp)).2).2
    obtain_dep ⟨f',_,hff'⟩ := map.1.1.2.2 f hfN
    exact ⟨s',f',(bin t p' s' f').mpr (sl_b_code_image_l Z hω hωN hN hm map ht hp hss' hff' ⟨x,hx,hxf⟩),
      hH,sl_arg_image_l Z hω hωN hN hm map hL hff' hn fn read⟩
  have relBack (t : M.Domain) (ht : M.mem t ω)
      (legal : ∀ s f, RankedRelationalTruth.BinTag_d I t p s f →
        M.mem s L ∧ ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I f n L) :
      ∀ s' f', RankedRelationalTruth.BinTag_d I t p' s' f' →
        ∃ s f, RankedRelationalTruth.BinTag_d I t p s f ∧
          Rd_entry_d s s' H ∧ SLArgsMatch I H f f' := by
    intro s' f' h
    obtain_dep ⟨s,f,_,_,hc,hss',hff'⟩ := sl_b_code_preimage_l Z hω hωN hN hm map ht hp ((bin t p' s' f').mp h)
    obtain_dep ⟨hs,n,hn,fn⟩ := legal s f ((bin t p s f).mpr hc)
    exact ⟨s,f,(bin t p s f).mpr hc,(read s s').mpr ⟨hs,hss'⟩,sl_arg_image_l Z hω hωN hN hm map hL hff' hn fn read⟩
  refine ⟨?_,?_,relForward tr tags.2.1 names.relNames,relBack tr tags.2.1 names.relNames,
    relForward tv tags.2.2 names.varNames,relBack tv tags.2.2 names.varNames⟩
  · intro x y hc
    have h := names.eqNames x y hc
    obtain_dep ⟨x',hxx',hHx⟩ := namesImage x h.1
    obtain_dep ⟨y',hyy',hHy⟩ := namesImage y h.2
    exact ⟨x',y',(bin te p' x' y').mpr (sl_b_code_image_l Z hω hωN hN hm map tags.1 hp hxx' hyy' ((bin te p x y).mp hc)),hHx,hHy⟩
  · intro x' y' hc
    obtain_dep ⟨x,y,_,_,h,hxx',hyy'⟩ := sl_b_code_preimage_l Z hω hωN hN hm map tags.1 hp ((bin te p' x' y').mp hc)
    have hn := names.eqNames x y ((bin te p x y).mpr h)
    exact ⟨x,y,(bin te p x y).mpr h,(read x x').mpr ⟨hn.1,hxx'⟩,(read y y').mpr ⟨hn.2,hyy'⟩⟩

#print axioms sl_arg_image_l
#print axioms sl_atom_code_match_image_l
end YesMetaZFC.SetTheory.Internal
