import KYPriorEastonConditions

set_option maxHeartbeats 1200000
set_option Elab.async false

namespace KYGroundModel.PriorEastonConditions
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
open KYGroundModel.CriticalSentenceParts (GraphFunction)
local notation "T" => GroundType C

private def sliceEntryF : Formula 2 := .ex (pairAt 1 2 0)

private def restrictDomainF : Formula 2 :=
  .ex (.ex ((Formula.mem 1 3).and (pairAt 2 1 0)))

include M in
/-- All owned subsets of a condition are conditions. A restricted local
injection is the exact bounded Separation of its original graph. -/
theorem condition_of_subset {q p A W L Bit R : T}
    (hq : q.val ⊆ p.val) (hp : Condition C p A W L Bit R) :
    Condition C q A W L Bit R := by
  refine ⟨fun z hz => hp.valid z (hq hz),fun a n i d b b' hx hy =>
    hp.functional a n i d b b' (hq hx) (hq hy),?_,?_⟩
  · intro δ hδ
    obtain ⟨β,hβ,hcap⟩ := hp.support δ hδ
    exact ⟨β,hβ,fun a ha haδ hex => hcap a ha haδ (hex.imp fun t ht => hq ht)⟩
  · intro a ha
    obtain ⟨α,D,I,β,hβα,hα,hD,hI,hInj⟩ := hp.size a ha
    obtain ⟨E,hE⟩ := modelSep (n:=1) C M sliceEntryF (extend a emptyEnv) q
    have hER (z : T) : z.val ∈ E.val ↔ z.val ∈ q.val ∧
        ∃ t : T, z.val = ZFSet.pair a.val t.val := by
      have ht := hE z
      simp only [sliceEntryF,realize,ground_realize_pairAt C M] at ht
      exact ht
    have hED : E.val ⊆ D.val := by
      intro z hz
      let z' : T := ⟨z,C.transitive hz E.property⟩
      obtain ⟨hzq,ht⟩ := (hER z').1 hz
      exact (hD z').2 ⟨hq hzq,ht⟩
    obtain ⟨J,hJ⟩ := modelSep (n:=1) C M restrictDomainF (extend E emptyEnv) I
    have hJR (z : T) : z.val ∈ J.val ↔ z.val ∈ I.val ∧
        ∃ x y : T, x.val ∈ E.val ∧ z.val = ZFSet.pair x.val y.val := by
      have ht := hJ z
      simp only [restrictDomainF,realize,ground_realize_pairAt C M] at ht
      exact ht
    have hJI : J.val ⊆ I.val := fun z hz => ((hJR ⟨z,C.transitive hz J.property⟩).1 hz).1
    have hGraph : GraphFunction J.val E.val β.val := by
      refine ⟨?_,?_,fun x y z hy hz => hI.single x y z (hJI hy) (hJI hz)⟩
      · intro x hx
        obtain ⟨y,hy,hxy⟩ := hI.total x (hED hx)
        let x' : T := ⟨x,C.transitive hx E.property⟩
        let y' : T := ⟨y,C.transitive hy β.property⟩
        let t : T := ⟨_,C.transitive hxy I.property⟩
        exact ⟨y,hy,(hJR t).2 ⟨hxy,x',y',hx,rfl⟩⟩
      · intro z hz
        obtain ⟨hzI,x,y,hx,he⟩ := (hJR ⟨z,C.transitive hz J.property⟩).1 hz
        obtain ⟨x₀,_,y₀,hy₀,he₀⟩ := hI.entries _ hzI
        have hyy := (ZFSet.pair_inj.1 (he.symm.trans he₀)).2
        exact ⟨x.val,hx,y.val,hyy.symm ▸ hy₀,he⟩
    exact ⟨α,E,J,β,hβα,hα,hER,hGraph,fun x hx y hy z hz h =>
      hInj x (hED hx) y (hED hy) z hz ⟨hJI h.1,hJI h.2⟩⟩

def activeCode (C : CodedGround P) (p a : GroundType C) : Prop :=
  ∃ t : GroundType C, ZFSet.pair a.val t.val ∈ p.val

theorem no_active_pair {p a : T} (h : ¬ activeCode C p a) (t : ZFSet.{u}) :
    ZFSet.pair a.val t ∉ p.val := by
  intro hp
  exact h ⟨⟨t,(pair_components_ground C p.property hp).2⟩,hp⟩

def conditionUnion (p q : T) : T :=
  ⟨p.val ∪ q.val,by
    have h := sUnion_ground C M (pair_ground C M p.property q.property)
    simpa only [ZFSet.sUnion_pair] using h⟩

/-- The union of two condition codes with disjoint active stages is
again a condition. The local size certificate is kept from its single
owning side; bounded Easton supports use the larger of two bounds. -/
theorem separated_union_condition {p q A W L Bit R : T}
    (hp : Condition C p A W L Bit R) (hq : Condition C q A W L Bit R)
    (hR : ∀ δ : T, δ.val ∈ R.val → δ.val.IsOrdinal)
    (disjoint : ∀ a : T, activeCode C p a → ¬ activeCode C q a) :
    Condition C (conditionUnion M p q) A W L Bit R := by
  let r := conditionUnion M p q
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    exact (ZFSet.mem_union.1 hz).elim (hp.valid z) (hq.valid z)
  · intro a n i d b b' h₁ h₂
    rcases ZFSet.mem_union.1 h₁ with hp₁ | hq₁ <;>
      rcases ZFSet.mem_union.1 h₂ with hp₂ | hq₂
    · exact hp.functional a n i d b b' hp₁ hp₂
    · exact (no_active_pair (disjoint a
        ⟨⟨_,(pair_components_ground C p.property hp₁).2⟩,hp₁⟩) _ hq₂).elim
    · exact (no_active_pair (disjoint a
        ⟨⟨_,(pair_components_ground C p.property hp₂).2⟩,hp₂⟩) _ hq₁).elim
    · exact hq.functional a n i d b b' hq₁ hq₂
  · intro δ hδ
    obtain ⟨β,hβ,hpB⟩ := hp.support δ hδ
    obtain ⟨γ,hγ,hqB⟩ := hq.support δ hδ
    have hord := hR δ hδ
    have larger {b c : T} (hc : c.val ∈ δ.val) (hb : b.val ∈ c.val)
        (a : T) (ha : a.val ∈ b.val ∨ a = b) : a.val ∈ c.val ∨ a = c :=
      .inl (ha.elim (fun h => (hord.mem hc).isTransitive.mem_trans h hb) (fun h => h.symm ▸ hb))
    have hAct (a : T) (ha : activeCode C r a) :
        activeCode C p a ∨ activeCode C q a := by
      obtain ⟨t,ht⟩ := ha
      exact (ZFSet.mem_union.1 ht).imp (fun h => ⟨t,h⟩) (fun h => ⟨t,h⟩)
    rcases ZFSet.IsOrdinal.mem_trichotomous (hord.mem hβ) (hord.mem hγ) with h|h|h
    · exact ⟨γ,hγ,fun a ha haδ hact => (hAct a hact).elim
        (fun h' => larger hγ h a (hpB a ha haδ h')) (hqB a ha haδ)⟩
    · have he : β = γ := Subtype.ext h
      exact ⟨γ,hγ,fun a ha haδ hact => (hAct a hact).elim
        (fun h' => he ▸ hpB a ha haδ h') (hqB a ha haδ)⟩
    · exact ⟨β,hβ,fun a ha haδ hact => (hAct a hact).elim
        (hpB a ha haδ) (fun h' => larger hβ h a (hqB a ha haδ h'))⟩
  · intro a ha
    have keepSlice (s t : T) (hno : ¬ activeCode C t a)
        (hunion : r.val = s.val ∪ t.val) (z : T)
        (ht : ∃ tl : T, z.val = ZFSet.pair a.val tl.val) :
        z.val ∈ r.val ↔ z.val ∈ s.val := by
      obtain ⟨tl,he⟩ := ht
      rw [hunion,ZFSet.mem_union]
      exact ⟨fun h => h.elim id (fun hz => (hno ⟨tl,he ▸ hz⟩).elim),Or.inl⟩
    by_cases hpa : activeCode C p a
    · obtain ⟨α,D,I,β,hβα,hα,hD,hI,hInj⟩ := hp.size a ha
      refine ⟨α,D,I,β,hβα,hα,fun z => (hD z).trans ?_,hI,hInj⟩
      exact and_comm.trans (and_congr_right fun ht => (keepSlice p q (disjoint a hpa) rfl z ht).symm)
        |>.trans and_comm
    · obtain ⟨α,D,I,β,hβα,hα,hD,hI,hInj⟩ := hq.size a ha
      have hu : r.val = q.val ∪ p.val := by
        ext z
        change z ∈ p.val ∪ q.val ↔ z ∈ q.val ∪ p.val
        simp only [ZFSet.mem_union,or_comm]
      refine ⟨α,D,I,β,hβα,hα,fun z => (hD z).trans ?_,hI,hInj⟩
      exact and_comm.trans (and_congr_right fun ht => (keepSlice q p hpa hu z ht).symm)
        |>.trans and_comm

#print axioms condition_of_subset
#print axioms separated_union_condition
end KYGroundModel.PriorEastonConditions
