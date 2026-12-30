import SortLogicSmallSyntax
import SortLogicStateCompiler

/-!
Pointwise image of the genuine ordinary subformula support. Fixed
finite tags and the original small-width hypothesis imply that each
actual child of an image node has a source preimage. The two least
closed supports are then in actual native bijection. This is the
structural syntax-renaming bridge, not a postulated coincidence of
the generated syntax trees.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- Ordinary child relation is carried in both directions, without any
extra successors appearing at small infinitary conjunctions. -/
theoremₛ sl_child_image_exact_l
    {ω c N R j lam μ U tn tc tx tw p p'}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (oLam : M.IsOrdinal lam) (hμLam : M.mem μ lam)
    (fix : ∀ i, M.mem i μ → Rd_entry_d i i j)
    (indexBound : ∀ A α g, M.MemberSubset A U → M.mem α lam →
      M.IsSetInjectionFromTo I g A α → M.mem g N)
    (hU : M.TransitiveSet U) (hUN : M.MemberSubset U N)
    (tags : M.mem tn ω ∧ M.mem tc ω ∧ M.mem tx ω ∧ M.mem tw ω)
    (hpU : M.mem p U) (hp : Rd_entry_d p p' j)
    (width : ∀ A, SL_u_code_d tc p A →
      ∃ ν, M.mem ν μ ∧ ∃ g, M.IsSetInjectionFromTo I g A ν) :
    (∀ q, SL_child_d tn tc tx tw p q →
      ∃ q', Rd_entry_d q q' j ∧ SL_child_d tn tc tx tw p' q') ∧
    (∀ q', SL_child_d tn tc tx tw p' q' →
      ∃ q, Rd_entry_d q q' j ∧ SL_child_d tn tc tx tw p q) := by
  constructor
  · intro q h
    have qU := sl_child_transitive_l hU hpU h
    obtain_dep ⟨q',_,hqq'⟩ := map.1.1.2.2 q (hUN q qU)
    refine ⟨q',hqq',?_⟩
    rcases h with h|⟨A,h,hq⟩|⟨v,x,h,hx⟩|⟨w,x,h,hx⟩
    · exact Or.inl (cb_tagged_pair_image_l Z hω hωN hN hm map tags.1 hp h hqq')
    · have hAU := (h.mem_l M hU hpU).2
      obtain_dep ⟨A',_,hAA'⟩ := map.1.1.2.2 A (hUN A hAU)
      exact Or.inr (Or.inl ⟨A',cb_tagged_pair_image_l Z hω hωN hN hm map tags.2.1 hp h hAA',
        (map.member_l I Z hω hm hm hqq' hAA').mp hq⟩)
    · have hvU := (hx.mem_l M hU (h.mem_l M hU hpU).2).1
      obtain_dep ⟨v',_,hvv'⟩ := map.1.1.2.2 v (hUN v hvU)
      exact Or.inr (Or.inr (Or.inl ⟨v',sl_b_code_image_l Z hω hωN hN hm map tags.2.2.1 hp hvv' hqq' ⟨x,h,hx⟩⟩))
    · have hwU := (hx.mem_l M hU (h.mem_l M hU hpU).2).1
      obtain_dep ⟨w',_,hww'⟩ := map.1.1.2.2 w (hUN w hwU)
      exact Or.inr (Or.inr (Or.inr ⟨w',sl_b_code_image_l Z hω hωN hN hm map tags.2.2.2 hp hww' hqq' ⟨x,h,hx⟩⟩))
  · intro q' h
    rcases h with h|⟨A',h,hq⟩|⟨v',h⟩|⟨w',h⟩
    · obtain_dep ⟨q,_,h,hqq'⟩ := sl_u_code_preimage_l Z hω hωN hN hm map tags.1 hp h
      exact ⟨q,hqq',Or.inl h⟩
    · obtain_dep ⟨A,_,hc,hAA'⟩ := sl_u_code_preimage_l Z hω hωN hN hm map tags.2.1 hp h
      have hAU := (hc.mem_l M hU hpU).2
      have sub : M.MemberSubset A U := fun x hx => hU A hAU x hx
      obtain_dep ⟨ν,hν,g,hg⟩ := width A hc
      have exactImage := cb_small_index_exact_l Z hω hN hm map oLam hμLam fix indexBound sub hAA' hν hg
      obtain_dep ⟨q,hqA,hqq'⟩ := (exactImage q').mp hq
      exact ⟨q,hqq',Or.inr (Or.inl ⟨A,hc,hqA⟩)⟩
    · obtain_dep ⟨v,q,_,_,hc,_,hqq'⟩ := sl_b_code_preimage_l Z hω hωN hN hm map tags.2.2.1 hp h
      exact ⟨q,hqq',Or.inr (Or.inr (Or.inl ⟨v,hc⟩))⟩
    · obtain_dep ⟨w,q,_,_,hc,_,hqq'⟩ := sl_b_code_preimage_l Z hω hωN hN hm map tags.2.2.2 hp h
      exact ⟨q,hqq',Or.inr (Or.inr (Or.inr ⟨w,hc⟩))⟩

/-- The ordinary and full supports of a root are global least closed
sets, so the ordinary one lies in the full one. -/
theoremₛ sl_ordinary_support_global_l {tn tc tx tw U root N}
    (hU : M.TransitiveSet U) (hr : M.mem root U)
    (exactS : SL_exact_support_d tn tc tx tw U root N) :
    M.MemberSubset N U ∧ M.mem root N ∧ SL_closed_d tn tc tx tw N ∧
      ∀ B, M.mem root B → SL_closed_d tn tc tx tw B → M.MemberSubset N B := by
  have sub : M.MemberSubset N U := fun p hp => ((exactS p).mp hp).1
  refine ⟨sub,(exactS root).mpr ⟨hr,fun _ _ h _ => h⟩,?_,?_⟩
  · intro p hp q hq
    exact (exactS q).mpr ⟨sl_child_transitive_l hU (sub p hp) hq,
      fun B hsub hroot hc => hc p (((exactS p).mp hp).2 B hsub hroot hc) q hq⟩
  · intro B hroot closed p hp
    obtainₛ D,hD := ⟪x∈U | x∈B⟫
    have hsub : M.MemberSubset D U := fun x hx => ((hD x).mp hx).1
    have hDclosed : SL_closed_d tn tc tx tw D := by
      intro x hx y hy
      have both := (hD x).mp hx
      exact (hD y).mpr ⟨sl_child_transitive_l hU both.1 hy,closed x both.2 y hy⟩
    exact ((hD p).mp (((exactS p).mp hp).2 D hsub ((hD root).mpr ⟨hr,hroot⟩) hDclosed)).2

/-- True least ordinary supports are precisely pointwise images.
The proof constructs actual preimage sets; no global host induction
on a potentially nonstandard internal rank is made. -/
theoremₛ sl_support_bijection_l {ω c N R j lam μ U tn tc tx tw root root' Nodes Nodes' Hull Hull'}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (oLam : M.IsOrdinal lam) (hμLam : M.mem μ lam)
    (fix : ∀ i, M.mem i μ → Rd_entry_d i i j)
    (indexBound : ∀ A α g, M.MemberSubset A U → M.mem α lam →
      M.IsSetInjectionFromTo I g A α → M.mem g N)
    (hU : M.TransitiveSet U) (hUN : M.MemberSubset U N)
    (tags : M.mem tn ω ∧ M.mem tc ω ∧ M.mem tx ω ∧ M.mem tw ω)
    (hHull : M.TransitiveSet Hull) (hHull' : M.TransitiveSet Hull')
    (hroot : M.mem root Hull) (hroot' : M.mem root' Hull')
    (hS : SL_exact_support_d tn tc tx tw Hull root Nodes)
    (hS' : SL_exact_support_d tn tc tx tw Hull' root' Nodes')
    (hNodes : M.MemberSubset Nodes U) (hr : Rd_entry_d root root' j)
    (width : ∀ p A, M.mem p Nodes → SL_u_code_d tc p A →
      ∃ ν, M.mem ν μ ∧ ∃ g, M.IsSetInjectionFromTo I g A ν) :
    ∃ F, M.IsSetBijectionFromTo I F Nodes Nodes' ∧
      ∀ p q, Rd_entry_d p q F ↔ M.mem p Nodes ∧ Rd_entry_d p q j := by
  obtain_dep ⟨_,hrN,closed,minimal⟩ := sl_ordinary_support_global_l Z hHull hroot hS
  obtain_dep ⟨_,hrN',closed',minimal'⟩ := sl_ordinary_support_global_l Z hHull' hroot' hS'
  obtain_dep ⟨F,Y,hF,_,read,ry⟩ := cb_image_bijection_l Z map (fun p hp => hUN p (hNodes p hp))
  have children p p' (hp : M.mem p Nodes) (hpp' : Rd_entry_d p p' j) :=
    sl_child_image_exact_l Z hω hωN hN hm map oLam hμLam fix indexBound hU hUN tags
      (hNodes p hp) hpp' (width p · hp)
  have hrY := (ry root').mpr ⟨root,hrN,hr⟩
  have hYclosed : SL_closed_d tn tc tx tw Y := by
    intro p' hp' q' hq'
    obtain_dep ⟨p,hp,hpp'⟩ := (ry p').mp hp'
    obtain_dep ⟨q,hqq',hq⟩ := (children p p' hp hpp').2 q' hq'
    exact (ry q').mpr ⟨q,closed p hp q hq,hqq'⟩
  have nY := minimal' Y hrY hYclosed
  obtainₛ B,hB := ⟪p∈Nodes | ∃ p'∈Nodes', rd_entry0_sat_l(p,p',j)⟫
  have hrB := (hB root).mpr ⟨hrN,root',hrN',hr⟩
  have hBclosed : SL_closed_d tn tc tx tw B := by
    intro p hp q hq
    obtain_dep ⟨hpN,p',hp',hpp'⟩ := (hB p).mp hp
    obtain_dep ⟨q',hqq',hq'⟩ := (children p p' hpN hpp').1 q hq
    exact (hB q).mpr ⟨closed p hpN q hq,q',closed' p' hp' q' hq',hqq'⟩
  have src := minimal B hrB hBclosed
  have yN : M.MemberSubset Y Nodes' := by
    intro q' hq'
    obtain_dep ⟨q,hq,hqq'⟩ := (ry q').mp hq'
    obtain_dep ⟨_,p',hp',hqp'⟩ := (hB q).mp (src q hq)
    have eq := map.1.1.1.2 q p' q' hqp' hqq'
    exact eq ▸ hp'
  have eq := Z.1.eq_of_same_members Y Nodes' (fun x => ⟨yN x,nY x⟩)
  exact ⟨F,eq ▸ hF,read⟩

#print axioms sl_child_image_exact_l
#print axioms sl_support_bijection_l
end YesMetaZFC.SetTheory.Internal
