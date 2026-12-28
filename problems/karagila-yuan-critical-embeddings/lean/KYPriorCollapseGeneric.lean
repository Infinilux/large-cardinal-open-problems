import KYPriorCollapseNativeClosure

set_option maxHeartbeats 800000
set_option Elab.async false

/-! An ordinary generic on the exact prior-owned collapse has a literal
union graph which is a surjection S→B. Both dense sets are built by
actual Separation in that prior model, not required for all ambient sets. -/
namespace KYGroundModel.PriorCollapseNative
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorInternalInjection
open KYGroundModel.PriorCollapseTransfer (Product)
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorEastonForcingCodes
open KYGroundModel.WBaseClosure (modelSep)
open KYFinalRank (ωSet)
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
local notation "T" => GroundType C

noncomputable def conditionObject (Q : T) (p : Typed Q.val) : T :=
  ⟨code p,C.transitive (code_mem p) Q.property⟩

include M in
theorem meet_defined {Q : T} (G : Set (Typed Q.val)) (gG : ExternalF C Q G)
    {n : ℕ} (φ : Formula (n+1)) (env : Fin n → T)
    (h : ∀ p : T, p.val∈Q.val → ∃ q : T, q.val∈Q.val ∧ p.val⊆q.val ∧
      realize GroundMem φ (extend q env)) :
    ∃ q ∈ G, realize GroundMem φ (extend (conditionObject Q q) env) := by
  obtain ⟨D,hD⟩ := modelSep C M φ env Q
  have dense (p : Typed Q.val) : ∃ q≤p, code q∈D.val := by
    obtain ⟨r,hr,hs,hφ⟩ := h (conditionObject Q p) (code_mem p)
    obtain ⟨q,hq⟩ := code_surjective hr
    exact ⟨q,(le_iff_code q p).2 (hq.symm ▸ hs),hq.symm ▸ (hD r).2 ⟨hr,hφ⟩⟩
  obtain ⟨q,hq,hd⟩ := gG.meet D dense
  exact ⟨q,hq,((hD (conditionObject Q q)).1 hd).2⟩

def domainF : Formula 2 := .ex (pairMemAt 1 2 0)
def rangeF : Formula 2 := .ex (pairMemAt 1 0 2)

include M in
theorem realize_domainF (p a : T) :
    realize GroundMem domainF (extend p (fun _ => a)) ↔ Domain p a := by
  simp only [domainF,Domain,GoesTo,realize,realize_pairMemAt C M]
  rfl

include M in
theorem realize_rangeF (p x : T) :
    realize GroundMem rangeF (extend p (fun _ => x)) ↔ ∃ a : T, GoesTo p a x := by
  simp only [rangeF,GoesTo,realize,realize_pairMemAt C M]
  rfl

def UnionValue (S B Q : T) (G : Set (Typed Q.val)) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ q ∈ G, z∈code q) (ZFSet.prod S.val B.val)

theorem mem_union_value {K S B Q : T} (pool : ExactPool K S B Q)
    (G : Set (Typed Q.val)) (z : ZFSet.{u}) :
    z∈UnionValue S B Q G ↔ ∃ q ∈ G, z∈code q := by
  rw [UnionValue,ZFSet.mem_sep]
  exact ⟨And.right,fun h => ⟨by
    obtain ⟨q,_,hz⟩ := h
    exact ((pool (conditionObject Q q)).1 (code_mem q)).sub hz,h⟩⟩

include M in
theorem actual_collapse_union_surjection {Ω K S B Q Sq : T}
    (hΩ : Ω.val=ωSet) (hΩK : Ω.val∈K.val) (hK : K.val.IsOrdinal)
    (hSq : Injection C Sq (Product M K K) K)
    (hS : Cardinal C S) (hKS : K.val∈S.val) (ne : ∃ b : T, b.val∈B.val)
    (pool : ExactPool K S B Q)
    (G : Set (Typed Q.val)) (gG : ExternalF C Q G) :
    GraphFunction (UnionValue S B Q G) S.val B.val ∧
      ∀ b∈B.val, ∃ a∈S.val, ZFSet.pair a b∈UnionValue S B Q G := by
  have cond (p : Typed Q.val) := (pool (conditionObject Q p)).1 (code_mem p)
  have total (a : T) (ha : a.val∈S.val) : ∃ q∈G, Domain (conditionObject Q q) a := by
    obtain ⟨q,hq,h⟩ := meet_defined M G gG domainF (fun _ => a) (by
      intro p hp
      obtain ⟨q,hq,hs,hD⟩ := domain_dense M hΩ hΩK hK hSq ((pool p).1 hp) ha ne
      exact ⟨q,(pool q).2 hq,hs,(realize_domainF M q a).2 hD⟩)
    exact ⟨q,hq,(realize_domainF M (conditionObject Q q) a).1 h⟩
  have onto (b : T) (hb : b.val∈B.val) : ∃ q∈G, ∃ a : T, GoesTo (conditionObject Q q) a b := by
    obtain ⟨q,hq,h⟩ := meet_defined M G gG rangeF (fun _ => b) (by
      intro p hp
      obtain ⟨q,hq,hs,hR⟩ := range_dense M hΩ hΩK hK hSq hS hKS ((pool p).1 hp) hb
      exact ⟨q,(pool q).2 hq,hs,(realize_rangeF M q b).2 hR⟩)
    exact ⟨q,hq,(realize_rangeF M (conditionObject Q q) b).1 h⟩
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro a ha
    let a' : T := ⟨a,C.transitive ha S.property⟩
    obtain ⟨q,hq,b,hb⟩ := total a' ha
    exact ⟨b.val,(ZFSet.pair_mem_prod.1 ((cond q).sub hb)).2,
      (mem_union_value pool G _).2 ⟨q,hq,hb⟩⟩
  · intro z hz
    exact ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hz).1
  · intro a b c hab hac
    obtain ⟨p,hp,h₁⟩ := (mem_union_value pool G _).1 hab
    obtain ⟨q,hq,h₂⟩ := (mem_union_value pool G _).1 hac
    obtain ⟨r,_,hrp,hrq⟩ := gG.directed hp hq
    have h₁' := (le_iff_code r p).1 hrp h₁
    have h₂' := (le_iff_code r q).1 hrq h₂
    obtain ⟨ha,hb⟩ := ZFSet.pair_mem_prod.1 ((cond r).sub h₁')
    have hc := (ZFSet.pair_mem_prod.1 ((cond r).sub h₂')).2
    let a' : T := ⟨a,C.transitive ha S.property⟩
    let b' : T := ⟨b,C.transitive hb B.property⟩
    let c' : T := ⟨c,C.transitive hc B.property⟩
    exact congrArg Subtype.val ((cond r).functional a' b' c' h₁' h₂')
  · intro b hb
    let b' : T := ⟨b,C.transitive hb B.property⟩
    obtain ⟨q,hq,a,ha⟩ := onto b' hb
    exact ⟨a.val,(ZFSet.pair_mem_prod.1 ((cond q).sub ha)).1,
      (mem_union_value pool G _).2 ⟨q,hq,ha⟩⟩

#print axioms actual_collapse_union_surjection

end KYGroundModel.PriorCollapseNative
