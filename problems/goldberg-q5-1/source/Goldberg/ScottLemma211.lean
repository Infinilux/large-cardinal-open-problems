import Goldberg.ScottAbsolute

/-! Goldberg Lemma 2.11 at limit source heights. The downward condition
is the parameter-in-range version of almost supercompactness restricted
to limit rank segments. No Scott bound or reflection theorem is assumed. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

theorem graphDelta0_of_smap
    {ω c d V W R T g : M.Domain}
    (hω : M.IsOmega ω) (tv : M.TransitiveSet V) (tw : M.TransitiveSet W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T)
    (map : Smap_d J ω c d V W g) : GraphDelta0 g := by
  intro n φ hd hc ρ η edges
  exact smap_delta_l J z hω tv tw src dst map φ hc hd ρ η edges

/-- All the actual Scott ranks of subsets of A are inside any limit rank
containing A. This removes the extra high-spectrum parameter hypothesis. -/
theorem scottSpectrum_inside_limit
    {α V A : M.Domain} (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (hA : M.mem A V) : ∃ S, M.mem S V ∧ ScottSpectrum J A S := by
  obtain ⟨S,spec⟩ := scottSpectrum_exists J z A
  obtain ⟨η,U,hη,hU,sub⟩ := (ZF.v_unfold_l J z hv A).mp hA
  obtainₛ b,hb := ⟪succₛ(η)⟫
  obtain ⟨ξ,hξ,ηξ⟩ := lim.2.2 η hη
  have bξ : M.MemberSubset b ξ := fun x hx => ((hb x).mp hx).elim
    (fun h => (lim.1.mem hξ).transitive η ηξ x h)
    (fun h => (z.1.eq_of_same_members x η h).symm ▸ ηξ)
  have bV := v_subset_mem_l J hv (ZF.v_ordinal_mem_l J z hv hξ) bξ
  have Ssub : M.MemberSubset S b := by
    intro ν hν
    obtain ⟨B,bs,r⟩ := (spec ν).mp hν
    obtain ⟨f,hf⟩ := ZF.exists_inclusionInjection z J (fun x hx => sub x (bs x hx))
    obtain ⟨ρ,rρ,bound⟩ := scottRank_exists_below J z ⟨U,hU,f,hf⟩
    have eq := scottRank_unique J z r rρ
    exact (hb ν).mpr (bound.elim (fun h => .inr (fun _ => (eq.trans h) ▸ Iff.rfl))
      (fun h => .inl (eq.symm ▸ h)))
  exact ⟨S,v_subset_mem_l J hv bV Ssub,spec⟩

/-- The least Scott rank itself is below every limit rank containing A. -/
theorem scottRank_inside_limit {α V A : M.Domain}
    (hv : V_d J α V) (lim : M.IsLimitOrdinal α) (hA : M.mem A V) :
    ∃ ρ, M.mem ρ α ∧ ScottRank J A ρ := by
  obtain ⟨η,U,hη,hU,sub⟩ := (ZF.v_unfold_l J z hv A).mp hA
  obtain ⟨f,hf⟩ := ZF.exists_inclusionInjection z J sub
  obtain ⟨ρ,r,bound⟩ := scottRank_exists_below J z ⟨U,hU,f,hf⟩
  exact ⟨ρ,bound.elim (fun eq => eq.symm ▸ hη) (fun h => lim.1.transitive η hη ρ h),r⟩

/-- Equinumerosity preserves the least Scott rank without choice. -/
theorem scottRank_equinumerous {A B ρ : M.Domain}
    (eq : M.Equinumerous J A B) (r : ScottRank J A ρ) : ScottRank J B ρ := by
  have transport {X Y β : M.Domain} (equiv : M.Equinumerous J X Y) (h : ScottBound J X β) :
      ScottBound J Y β := by
    obtain ⟨f,hf⟩ := equiv.symm z J
    obtain ⟨V,hV,g,hg⟩ := h
    obtain ⟨p,hp⟩ := ZF.exists_compositionInjection z J hf.1 hg
    exact ⟨V,hV,p,hp⟩
  exact ⟨transport eq r.1,fun β hb no => r.2 β hb (transport (eq.symm z J) no)⟩

/-- The image of B under an actual internal elementary graph is an
internal subset of its target A and is equinumerous to B. Here image
means graph image, not the potentially much larger value of the graph at B. -/
theorem graph_image_equinumerous
    {ω c d V W R T g B A : M.Domain}
    (hω : M.IsOmega ω) (tr : M.TransitiveSet V)
    (src : Smem_d J c V R) (dst : Smem_d J d W T)
    (map : Smap_d J ω c d V W g) (b : Rd_entry_d B A g) :
    ∃ D, M.MemberSubset D A ∧ M.Equinumerous J B D := by
  obtainₛ D,hD := ⟪y ∈ A | ∃ x ∈ B, rd_entry0_sat_l(x,y,g)⟫
  obtainₛ f,fn,hf := ⟪x ∈ B ↦ y ∈ D | rd_entry0_sat_l(x,y,g)⟫ using J
  · intro x hx
    obtain ⟨y,_,xy⟩ := map.1.1.2.2 x (tr B (map.1.1.input_mem_of_pairMember b) x hx)
    exact ⟨y,xy⟩
  · intro x _ y v xy xv
    exact map.1.1.1.2 x y v xy xv
  · intro x y hx xy
    have hy := (map.member_l J z hω src dst xy b).mp hx
    exact (hD y).mpr ⟨hy,x,hx,xy⟩
  · refine ⟨D, fun y hy => ((hD y).mp hy).1, f,⟨⟨fn,?_⟩,?_⟩⟩
    · intro x x' y xy x'y
      exact map.1.2 x x' y ((hf x y).mp xy).2 ((hf x' y).mp x'y).2
    · intro y hy
      obtain ⟨x,hx,xy⟩ := ((hD y).mp hy).2
      exact ⟨x,hx,(hf x y).mpr ⟨hx,xy⟩⟩

/-- The portion of almost supercompactness used by Lemma 2.11. In the
original definition the parameter-in-range form is derived (paper,
footnote 8); here it is explicit, and only limit source and target
heights are needed. -/
def AlmostSupercompactLimit (ω κ : M.Domain) : Prop :=
  ∀ ξ α V A, M.mem ξ κ → M.mem κ α → V_d J α V → M.IsLimitOrdinal α →
    M.mem A V →
    ∃ β U c d R T g B, M.mem β κ ∧ V_d J β U ∧ M.IsLimitOrdinal β ∧
      Smem_d J c U R ∧ Smem_d J d V T ∧ Smap_d J ω c d U V g ∧
      Rd_entry_d ξ ξ g ∧ Rd_entry_d B A g

/-- Goldberg Lemma 2.11, in the precise limit-rank form needed for
closed rank Berkeley embeddings. Produce the low set Y and the internal
bijection to A, rather than merely a cardinal inequality. -/
theorem scott_small_of_closed_embedding
    {ω α V c R g A A' k k' κ cf W : M.Domain}
    (hω : M.IsOmega ω) (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (a : Rd_entry_d A A' g) (full : GraphFull (M := M) A A' g)
    (crit : Rd_entry_d k k' g) (moved : M.mem k k') (ok : M.IsOrdinal k)
    (fixed : ∀ x, M.mem x k → Rd_entry_d x x g)
    (em : ∀ P : Prop, P ∨ ¬P) (nonzero : ∃ x, M.mem x k)
    (cof : M.IsCofinality J cf κ) (kcf : M.MemberSubset k cf)
    (κα : M.mem κ α) (hW : V_d J κ W)
    (asc : AlmostSupercompactLimit z ω κ) :
    ∃ Y, M.mem Y W ∧ M.Equinumerous J Y A := by
  have tr := v_transitive_l J hv
  have hA := map.1.1.input_mem_of_pairMember a
  obtainₛ P,power := ⟪𝒫(A)⟫
  have hP := v_power_mem_l J hv lim hA power
  obtain ⟨P',_,p⟩ := map.1.1.2.2 P hP
  have pRelative : ∀ C, M.mem C P ↔ M.mem C V ∧ M.MemberSubset C A := fun C => (power C).trans
    ⟨fun h => ⟨v_subset_mem_l J hv hA h,h⟩,And.right⟩
  have pImage := map.power_l z hω tr tr src src a p pRelative
  have power' : M.IsPowerSetOf P' A' := fun C =>
    (pImage C).trans ⟨And.right, fun h => ⟨v_subset_mem_l J hv (map.1.1.output_mem_of_pairMember a) h,h⟩⟩
  obtain ⟨S,hS,spec⟩ := scottSpectrum_inside_limit z hv lim hA
  obtain ⟨S',_,s⟩ := map.1.1.2.2 S hS
  obtain ⟨ξ,hξ,upper⟩ := scottSpectrum_bounded_of_full z hv lim map
    (graphDelta0_of_smap z hω tr tr src src map) a p s power power' spec full
    crit moved ok fixed em nonzero cof kcf
  obtain ⟨β,U,c₀,d₀,R₀,T₀,p₀,B,hβ,hu,lu,m₀,m₁,π,fix,b⟩ :=
    asc ξ α V A hξ κα hv lim hA
  obtain ⟨ν,hν,r⟩ := scottRank_inside_limit z hu lu (π.1.1.input_mem_of_pairMember b)
  obtain ⟨D,sub,equi⟩ := graph_image_equinumerous z hω (v_transitive_l J hu) m₀ m₁ π b
  have rD := scottRank_equinumerous z equi r
  have νκ := (v_ordinal_l J hW).transitive β hβ ν hν
  have νξ := upper D ν sub rD νκ
  obtain ⟨ν',_,edge⟩ := π.1.1.2.2 ν (ZF.v_ordinal_mem_l J z hu hν)
  have ν'ξ := (π.member_l J z hω m₀ m₁ edge fix).mp νξ
  have ν'κ := (v_ordinal_l J hW).transitive ξ hξ ν' ν'ξ
  have rA := (scottRank_map z hω hu hv lu lim m₀ m₁ π b edge).mp r
  exact scott_small_representative J z hW ν'κ rA.1

end Goldberg.Internal

