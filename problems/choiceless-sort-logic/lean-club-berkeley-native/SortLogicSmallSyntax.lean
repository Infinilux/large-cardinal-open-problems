import SortLogicSyntaxClosure
import ClubBerkeleySourceSyntax

/-!
Actual full subformula support (including children of new-sort
quantifiers), and the small-constituent legality condition of
L_{μω}. Legal support is the least child-closed set, not every set
in the transitive closure of a name or a formula.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SL_full_child_d / sl_full_child_m (tn tc tx tw ts p q) in M using Z.1 :=
  ⟪SL_child_d(tn,tc,tx,tw,p,q) ∨ ∃ v, SL_b_code_d(ts,p,v,q)⟫

set_predicate SL_full_closed_d / sl_full_closed_m (tn tc tx tw ts N) in M using Z.1 :=
  ⟪∀ p∈N, ∀ q, SL_full_child_d(tn,tc,tx,tw,ts,p,q) → q∈N⟫

set_predicate SL_full_reach_d / sl_full_reach_m (tn tc tx tw ts U root q) in M using Z.1 :=
  ⟪∀ B, B⊆U → root∈B → SL_full_closed_d(tn,tc,tx,tw,ts,B) → q∈B⟫

omit Z in theoremₛ sl_full_child_transitive_l
    {tn tc tx tw ts U p q : M.Domain} (hU : M.TransitiveSet U)
    (hp : M.mem p U) (h : SL_full_child_d tn tc tx tw ts p q) : M.mem q U := by
  rcases h with h|⟨v,z,h,hz⟩
  · exact sl_child_transitive_l hU hp h
  · exact (hz.mem_l M hU (h.mem_l M hU hp).2).2

theoremₛ sl_full_support_exists_l {tn tc tx tw ts U root}
    (hU : M.TransitiveSet U) (hr : M.mem root U) :
    ∃ N, M.MemberSubset N U ∧ M.mem root N ∧ SL_full_closed_d tn tc tx tw ts N ∧
      (∀ B, M.MemberSubset B U → M.mem root B → SL_full_closed_d tn tc tx tw ts B → M.MemberSubset N B) := by
  obtainₛ N,hN := ⟪q∈U | SL_full_reach_d(tn,tc,tx,tw,ts,U,root,q)⟫
  have sub : M.MemberSubset N U := fun x hx => ((hN x).mp hx).1
  refine ⟨N,sub,(hN root).mpr ⟨hr,fun _ _ h _ => h⟩,?_,?_⟩
  · intro p hp q hq
    exact (hN q).mpr ⟨sl_full_child_transitive_l hU (sub p hp) hq,
      fun B hs hb hc => hc p (((hN p).mp hp).2 B hs hb hc) q hq⟩
  · intro B hb hroot closed q hq
    exact ((hN q).mp hq).2 B hb hroot closed

/-- This minimal support is global among child-closed sets, rather
than tied to the chosen transitive hull. -/
theoremₛ sl_full_support_global_l {tn tc tx tw ts U root N}
    (hU : M.TransitiveSet U) (_hN : M.MemberSubset N U)
    (minimal : ∀ B, M.MemberSubset B U → M.mem root B → SL_full_closed_d tn tc tx tw ts B → M.MemberSubset N B)
    (B : M.Domain) (hr : M.mem root B) (hrU : M.mem root U)
    (closed : SL_full_closed_d tn tc tx tw ts B) : M.MemberSubset N B := by
  obtainₛ D,hD := ⟪p∈U | p∈B⟫
  have sub : M.MemberSubset D U := fun p hp => ((hD p).mp hp).1
  have hc : SL_full_closed_d tn tc tx tw ts D := by
    intro p hp q hq
    have both := (hD p).mp hp
    exact (hD q).mpr ⟨sl_full_child_transitive_l hU both.1 hq,closed p both.2 q hq⟩
  exact fun p hp => ((hD p).mp (minimal D sub ((hD root).mpr ⟨hrU,hr⟩) hc p hp)).2

/-- Smallness only for genuine reachable conjunction nodes. The
unary source tags and finite argument/binder codes automatically
have finite branching. This is the width part of source legality;
the exact sort level and free-variable typing are separate. -/
set_predicate SL_small_width_d / sl_small_width_m (μ tn tc tx tw ts root) in M using I, Z.1, Z :=
  ⟪∃ N, root∈N ∧ SL_full_closed_d(tn,tc,tx,tw,ts,N) ∧
    ∀ p∈N, ∀ A, SL_u_code_d(tc,p,A) → ∃ ν∈μ, ∃ g,
      Formula.satisfies_isInjectionFromTo_iff(g,A,ν)⟫

/-- Width-certified support can always be cut down to the true least
support. This preserves the width hypothesis and yields a set
contained in any chosen transitive ambient U. -/
theoremₛ sl_small_support_into_l {μ tn tc tx tw ts root U}
    (hU : M.TransitiveSet U) (hr : M.mem root U)
    (small : SL_small_width_d Z μ tn tc tx tw ts root) :
    ∃ N, M.MemberSubset N U ∧ M.mem root N ∧ SL_full_closed_d tn tc tx tw ts N ∧
      (∀ B, M.mem root B → SL_full_closed_d tn tc tx tw ts B → M.MemberSubset N B) ∧
      ∀ p A, M.mem p N → SL_u_code_d tc p A →
        ∃ ν, M.mem ν μ ∧ ∃ g, M.IsSetInjectionFromTo I g A ν := by
  obtain_dep ⟨N,hN,hroot,hclosed,minimal⟩ := sl_full_support_exists_l Z hU hr
  have global := fun B hrB hB => sl_full_support_global_l Z hU hN minimal B hrB hr hB
  obtain_dep ⟨B,hrootB,hB,hwidth⟩ := small
  exact ⟨N,hN,hroot,hclosed,global,fun p A hp hA => hwidth p (global B hrootB hB p hp) A hA⟩

/-- Pair payloads are reflected as well as preserved by the actual
elementary map. The fixed finite tag itself is the unique preimage. -/
theoremₛ sl_u_code_preimage_l {ω c N R j p p' tag q'}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (htag : M.mem tag ω) (hp : Rd_entry_d p p' j)
    (h : SL_u_code_d tag p' q') :
    ∃ q, M.mem q N ∧ SL_u_code_d tag p q ∧ Rd_entry_d q q' j := by
  obtain_dep ⟨t,q,ht,hq,hcode,ht',hqq'⟩ := map.kpair_preimage_l Z hω hN hN hm hm hp h
  have fixed := map.natural_l Z hω hN hN hm hm hωN tag htag
  have eq := map.1.2 t tag tag ht' fixed
  exact ⟨q,hq,eq ▸ hcode,hqq'⟩

theoremₛ sl_b_code_image_l {ω c N R j p p' tag v v' q q'}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (htag : M.mem tag ω) (hp : Rd_entry_d p p' j)
    (hv : Rd_entry_d v v' j) (hq : Rd_entry_d q q' j)
    (h : SL_b_code_d tag p v q) : SL_b_code_d tag p' v' q' := by
  obtain_dep ⟨x,hx,hvx⟩ := h
  have hxN := (hx.mem_l M hN (map.1.1.input_mem_of_pairMember hp)).2
  obtain_dep ⟨x',_,hxx'⟩ := map.1.1.2.2 x hxN
  exact ⟨x',cb_tagged_pair_image_l Z hω hωN hN hm map htag hp hx hxx',
    (map.kpair_l Z hω hN hN hm hm hxx' hv hq).mp hvx⟩

theoremₛ sl_b_code_preimage_l {ω c N R j p p' tag v' q'}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (htag : M.mem tag ω) (hp : Rd_entry_d p p' j)
    (h : SL_b_code_d tag p' v' q') :
    ∃ v q, M.mem v N ∧ M.mem q N ∧ SL_b_code_d tag p v q ∧ Rd_entry_d v v' j ∧ Rd_entry_d q q' j := by
  obtain_dep ⟨x',hx',hv'⟩ := h
  obtain_dep ⟨x,_,hx,hxx'⟩ := sl_u_code_preimage_l Z hω hωN hN hm map htag hp hx'
  obtain_dep ⟨v,q,hv,hq,hvq,hvv',hqq'⟩ := map.kpair_preimage_l Z hω hN hN hm hm hxx' hv'
  exact ⟨v,q,hv,hq,⟨x,hx,hvq⟩,hvv',hqq'⟩

#print axioms sl_small_support_into_l
#print axioms sl_u_code_preimage_l
#print axioms sl_b_code_image_l
#print axioms sl_b_code_preimage_l
end YesMetaZFC.SetTheory.Internal
