import Goldberg.MarkedRank

/-! # Rank Berkeley supplies arbitrarily high maps fixing the quotient

The premise is the rank-Berkeley definition from the start of §2.2
of Goldberg, arXiv:2106.05916, using the internal satisfaction graph.
The conclusion is a cofinal-height statement, not yet closure at every
prescribed source height. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal

universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- An actual self-embedding at height ρ whose least moved ordinal
is k, strictly between γ and Λ. -/
structure BerkeleyMap (ω Λ γ ρ V c R g k k' : M.Domain) : Prop where
  rank : V_d J ρ V
  source : Smem_d J c V R
  map : Smap_d J ω c c V V g
  lower : M.mem γ k
  upper : M.mem k Λ
  critical : Rd_entry_d k k' g
  moved : M.mem k k'
  fixed : ∀ t, M.mem t k → Rd_entry_d t t g

/-- The nonzero requirement excludes the vacuous empty ordinal. No
ordinal above Λ, club, filter, quotient or fixed parameter is input. -/
structure RankBerkeley (ω Λ : M.Domain) : Prop where
  cardinal : M.IsCardinal J Λ
  nonzero : ∃ t, M.mem t Λ
  atHeight : ∀ γ ρ, M.mem γ Λ → M.IsOrdinal ρ → (Λ = ρ ∨ M.mem Λ ρ) →
    ∃ V c R g k k', BerkeleyMap z ω Λ γ ρ V c R g k k'

include z in
theorem ordinal_above_pair {a b : M.Domain} (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) :
    ∃ t, M.IsOrdinal t ∧ M.mem a t ∧ M.mem b t := by
  let kp := ZF.modelsKP z
  rcases KP.ordinal_trichotomy_l kp oa ob with eq | ab | ba
  · obtain ⟨t,ot,s⟩ := KP.ordinal_successor_l kp ob
    exact ⟨t,ot,eq.symm ▸ s.predecessor_mem,s.predecessor_mem⟩
  · obtain ⟨t,ot,s⟩ := KP.ordinal_successor_l kp ob
    exact ⟨t,ot,ot.transitive b s.predecessor_mem a ab,s.predecessor_mem⟩
  · obtain ⟨t,ot,s⟩ := KP.ordinal_successor_l kp oa
    exact ⟨t,ot,s.predecessor_mem,ot.transitive a s.predecessor_mem b ba⟩

/-- A single prescribed limit ordinal can be fixed at arbitrarily
high limit ranks while retaining the original critical-point interval. -/
theorem rankBerkeley_fixed_limit {ω Λ γ δ τ : M.Domain}
    (hw : M.IsOmega ω) (rb : RankBerkeley z ω Λ) (gl : M.mem γ Λ)
    (ld : M.IsLimitOrdinal δ) (ot : M.IsOrdinal τ) :
    ∃ ρ V c R g k k', M.mem τ ρ ∧ M.mem Λ ρ ∧ M.IsLimitOrdinal ρ ∧
      BerkeleyMap z ω Λ γ ρ V c R g k k' ∧ Rd_entry_d δ δ g := by
  obtain ⟨b,ob,tb,lb⟩ := ordinal_above_pair z ot rb.cardinal.1
  obtain ⟨ν,on,bn,dn⟩ := ordinal_above_pair z ob ld.1
  obtain ⟨ρ,sum,_⟩ := ZF.ordinalAddition_existsUnique z J ν ld.1
  obtain ⟨nr,lim⟩ := marker_limit z on ld sum
  have br := lim.1.transitive ν nr b bn
  have lr := lim.1.transitive b br Λ lb
  obtain ⟨V,c,R,g,k,k',m⟩ := rb.atHeight γ ρ gl lim.1 (.inr lr)
  exact ⟨ρ,V,c,R,g,k,k',lim.1.transitive b br τ tb,lr,lim,m,
    smap_fixed_marker z hw on ld dn sum m.rank m.source m.map⟩

/-- From rank Berkeley alone, for every given regular δ > ω and
every height bound τ, get a higher internal rank self-embedding
fixing each class of the *actual* quotient. In particular it is full
there, with no independent quotient-closure or marker hypothesis. -/
theorem rankBerkeley_fixed_quotient {ω Λ γ δ τ X S F P Q : M.Domain}
    (hw : M.IsOmega ω) (rb : RankBerkeley z ω Λ) (gl : M.mem γ Λ)
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ) (ot : M.IsOrdinal τ)
    (p : Presentation J ω δ X S F) (pow : M.IsPowerSetOf P X)
    (hq : FilterQuotient (M := M) P F Q) :
    ∃ ρ V c R g k k', M.mem τ ρ ∧ M.mem Λ ρ ∧ M.IsLimitOrdinal ρ ∧
      BerkeleyMap z ω Λ γ ρ V c R g k k' ∧ Rd_entry_d δ δ g ∧
      Rd_entry_d Q Q g ∧ (∀ q, M.mem q Q → Rd_entry_d q q g) ∧ GraphFull (M := M) Q Q g := by
  obtain ⟨ρ,V,c,R,g,k,k',tr,lr,lim,m,fixδ⟩ := rankBerkeley_fixed_limit z hw rb gl
    reg.isLimitOrdinal ot
  exact ⟨ρ,V,c,R,g,k,k',tr,lr,lim,m,fixδ,
    smap_fixed_quotient z hw wd reg m.rank lim m.source m.map fixδ p pow hq⟩

/-- If an almost-supercompact limit κ with cofinality at least Λ
is supplied, the actual quotient has a representative below κ.
In contrast to the fixed-quotient theorem, this corollary includes
the displayed additional hypothesis. -/
theorem rankBerkeley_quotient_below_asc (em : ∀ P : Prop, P ∨ ¬P)
    {ω Λ δ X S F P Q κ cf W : M.Domain}
    (hw : M.IsOmega ω) (rb : RankBerkeley z ω Λ)
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (p : Presentation J ω δ X S F) (pow : M.IsPowerSetOf P X)
    (hq : FilterQuotient (M := M) P F Q)
    (cof : M.IsCofinality J cf κ) (lcf : M.MemberSubset Λ cf) (hW : V_d J κ W)
    (asc : AlmostSupercompactLimit z ω κ) :
    ∃ Y, M.mem Y W ∧ M.Equinumerous J Y Q := by
  obtain ⟨γ,gl⟩ := rb.nonzero
  obtain ⟨ρ,V,c,R,g,k,k',kr,_,lim,m,_,q,_,full⟩ :=
    rankBerkeley_fixed_quotient z hw rb gl wd reg (v_ordinal_l J hW) p pow hq
  exact scott_small_of_closed_embedding z hw m.rank lim m.source m.map q full
    m.critical m.moved (rb.cardinal.1.mem m.upper) m.fixed em ⟨γ,m.lower⟩ cof
    (fun x hx => lcf x (rb.cardinal.1.transitive k m.upper x hx)) kr hW asc

end Goldberg.Internal
