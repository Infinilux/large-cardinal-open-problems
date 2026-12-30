import SortLogicCompiledBisim
import SortLogicExpansionBridges

/-!
Concrete world data for the simultaneous source/image evaluation.
A context stores the actual elementary graph, the genuine name
injection, the global variable declarations and the pulled-back
ordinary interpretations. A related world has the same domain map
on each side, actual compiled states and matched queries.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

structure SLImageContext where
  ω : M.Domain
  c : M.Domain
  N : M.Domain
  R : M.Domain
  j : M.Domain
  lam : M.Domain
  μ : M.Domain
  U : M.Domain
  L : M.Domain
  L' : M.Domain
  H : M.Domain
  te : M.Domain
  tr : M.Domain
  tv : M.Domain
  tn : M.Domain
  tc : M.Domain
  tx : M.Domain
  tw : M.Domain
  ts : M.Domain
  AllInd : M.Domain
  AllRel : M.Domain
  AllInd' : M.Domain
  AllRel' : M.Domain
  Vi : M.Domain
  Vr : M.Domain
  Conf : M.Domain
  Vi' : M.Domain
  Vr' : M.Domain
  Conf' : M.Domain
  J : M.Domain
  J' : M.Domain
  Rav : M.Domain
  Rav' : M.Domain
  hω : M.IsOmega ω
  hωN : M.mem ω N
  hN : M.TransitiveSet N
  hm : Smem_d I c N R
  map : Smap_d I ω c c N N j
  oLam : M.IsOrdinal lam
  hμLam : M.mem μ lam
  fix : ∀ i, M.mem i μ → Rd_entry_d i i j
  indexBound : ∀ A α g, M.MemberSubset A U → M.mem α lam →
    M.IsSetInjectionFromTo I g A α → M.mem g N
  hU : M.TransitiveSet U
  hUN : M.MemberSubset U N
  tags : M.mem te ω ∧ M.mem tr ω ∧ M.mem tv ω ∧ M.mem tn ω ∧
    M.mem tc ω ∧ M.mem tx ω ∧ M.mem tw ω ∧ M.mem ts ω
  diff : tx≠tw
  hL : Rd_entry_d L L' j
  hH : M.IsSetInjective I H
  fnH : M.IsSetFunction I H
  readH : ∀ v v', Rd_entry_d v v' H ↔ M.mem v L ∧ Rd_entry_d v v' j
  ind : ∀ v v' s, Rd_entry_d v v' H →
    (Rd_entry_d v s AllInd ↔ Rd_entry_d v' s AllInd')
  rel : ∀ v v' c, Rd_entry_d v v' H →
    (Rd_entry_d v c AllRel ↔ Rd_entry_d v' c AllRel')
  const : ∀ v v' z, Rd_entry_d v v' H → (Rd_entry_d v z J ↔ Rd_entry_d v' z J')
  ordinary : ∀ v v' t, Rd_entry_d v v' H → (Rd_entry_d v t Rav ↔ Rd_entry_d v' t Rav')
  globalI : M.IsSetFunctionFromTo I AllInd Vi ω
  globalR : M.IsSetFunctionFromTo I AllRel Vr Conf
  globalI' : M.IsSetFunctionFromTo I AllInd' Vi' ω
  globalR' : M.IsSetFunctionFromTo I AllRel' Vr' Conf'
  conf : ∀ c, M.mem c Conf → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n ω
  conf' : ∀ c, M.mem c Conf' → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n ω
  coverI : M.MemberSubset Vi L
  coverR : M.MemberSubset Vr L

def SLImageContext.env (C : SLImageContext Z) : Env M 10 :=
  slExpandEnv C.te C.tr C.tv C.tn C.tc C.tx C.tw C.ts C.AllInd C.AllRel

def SLImageContext.env' (C : SLImageContext Z) : Env M 10 :=
  slExpandEnv C.te C.tr C.tv C.tn C.tc C.tx C.tw C.ts C.AllInd' C.AllRel'

structure SLWorldPair (C : SLImageContext Z) (s q s' q' : M.Domain) where
  D : M.Domain
  S : M.Domain
  Domains : M.Domain
  hD : M.IsSetFunctionFromTo I D S Domains
  m : M.Domain
  m' : M.Domain
  Vind : M.Domain
  Vrel : M.Domain
  Vind' : M.Domain
  Vrel' : M.Domain
  hm : SL_modelcode_d m D C.J C.Rav Vind Vrel
  hm' : SL_modelcode_d m' D C.J' C.Rav' Vind' Vrel'
  active : SL_active_registry_d Z D C.AllInd C.AllRel Vind Vrel
  active' : SL_active_registry_d Z D C.AllInd' C.AllRel' Vind' Vrel'
  root : M.Domain
  root' : M.Domain
  rootU : M.mem root C.U
  rootImage : Rd_entry_d root root' C.j
  legal : SL_legal_raw_d Z C.ω C.μ C.te C.tr C.tv C.tn C.tc C.tx C.tw C.ts C.L root
  comp : SL_compile_d Z C.te C.tr C.tv C.tn C.tc C.tx C.tw C.ts m root s
  comp' : SL_compile_d Z C.te C.tr C.tv C.tn C.tc C.tx C.tw C.ts m' root' s'
  p : M.Domain
  p' : M.Domain
  a : M.Domain
  a' : M.Domain
  P : M.Domain
  P' : M.Domain
  As : M.Domain
  As' : M.Domain
  view : SL_stateview_d s q m root p a P As
  view' : SL_stateview_d s' q' m' root' p' a' P' As'
  node : Rd_entry_d p p' C.j
  assign : SL_match_d I C.H a a'

def SLWorldRelated (C : SLImageContext Z) (s q s' q' : M.Domain) : Prop :=
  Nonempty (SLWorldPair Z C s q s' q')

/-- Every legal source variable value comes from a name in the actual
source name set. Hence it has a genuine image name even when the
target registry contains more names. -/
theoremₛ sl_world_value_cover_l (C : SLImageContext Z)
    {D Vind Vrel v z}
    (act : SL_active_registry_d Z D C.AllInd C.AllRel Vind Vrel)
    (h : SL_value_d I D Vind Vrel v z) :
    ∃ v', Rd_entry_d v v' C.H := by
  have hvL : M.mem v C.L := by
    rcases h with ⟨s,B,hvs,_,_⟩|⟨c,hvc,_⟩
    · exact C.coverI v (C.globalI.input_mem_of_pairMember ((act.1 v s).mp hvs).1)
    · exact C.coverR v (C.globalR.input_mem_of_pairMember ((act.2 v c).mp hvc).1)
  obtain_dep ⟨v',_,hvv'⟩ := C.map.1.1.2.2 v
    (C.hN C.L (C.map.1.1.input_mem_of_pairMember C.hL) v hvL)
  exact ⟨v',(C.readH v v').mpr ⟨hvL,hvv'⟩⟩

/- Exact query views read the same model, root, permission graph
and assignment set from the same state/query pair. -/
omit Z in theoremₛ sl_stateview_unique_l
    {s q m root p a P As m' root' p' a' P' As' : M.Domain}
    (h : SL_stateview_d s q m root p a P As)
    (h' : SL_stateview_d s q m' root' p' a' P' As') :
    m=m' ∧ root=root' ∧ p=p' ∧ a=a' ∧ P=P' ∧ As=As' := by
  obtain_dep ⟨payload,data,N,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes,VMap,WMap,SV,SC,
    hp,hpayload,hstate,hq,_,_⟩ := h
  obtain_dep ⟨payload',data',N',K',rk',Neg',Con',Ex',WF',Q',Base',SortNodes',VMap',WMap',SV',SC',
    hp',hpayload',hstate',hq',_,_⟩ := h'
  obtain ⟨ep,_⟩ := kpair_injective_l M hp hp'
  subst payload'
  obtain ⟨em,er,eP,_,_,_,_⟩ := sl_payload_unique_l hpayload hpayload'
  obtain ⟨ep,ea⟩ := kpair_injective_l M hq hq'
  obtain ⟨_,eAs,_,_,_,_,_,_,_,_,_⟩ := sl_state_unique_l hstate hstate'
  exact ⟨em,er,ep,ea,eP,eAs⟩

#print axioms sl_world_value_cover_l
#print axioms sl_stateview_unique_l
end YesMetaZFC.SetTheory.Internal
