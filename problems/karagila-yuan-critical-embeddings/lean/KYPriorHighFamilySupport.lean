import KYActualPriorFactor
import KYPriorConditionAlgebra

set_option maxHeartbeats 1300000
set_option Elab.async false

/-! Indexed high-tail union support is bounded inside the relative
target itself. The cap graph is a literal Separation set, and the sole
cofinality test is the internal ordinal regularity predicate. -/
namespace KYGroundModel.PriorHighFamily

open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorEastonStages (Regular CofinalGraph)
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonTransport (HighOnly)
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

private def rangeF : Formula 3 := boundedEx 1 (pairMemAt 3 0 1)

include M in
theorem actual_range (α F Q : T) : ∃ E : T, ∀ p : T,
    p.val ∈ E.val ↔ p.val ∈ Q.val ∧ ∃ i : T, i.val ∈ α.val ∧ ZFSet.pair i.val p.val ∈ F.val := by
  obtain ⟨E,hE⟩ := modelSep (n:=2) C M rangeF (vec2 α F) Q
  refine ⟨E,fun p => ?_⟩
  have h := hE p
  simp only [rangeF,realize_boundedEx C,realize_pairMemAt C M] at h
  exact h

def UnionRows (α F Q : T) (z : ZFSet.{u}) : Prop :=
  ∃ i p : T, i.val ∈ α.val ∧ p.val ∈ Q.val ∧ ZFSet.pair i.val p.val ∈ F.val ∧ z ∈ p.val

include M in
theorem actual_union (α F Q : T) :
    ∃ r : T, ∀ z : ZFSet.{u}, z ∈ r.val ↔ UnionRows C α F Q z := by
  obtain ⟨E,hE⟩ := actual_range C M α F Q
  let r : T := ⟨ZFSet.sUnion E.val,sUnion_ground C M E.property⟩
  refine ⟨r,fun z => ?_⟩
  change z ∈ ZFSet.sUnion E.val ↔ _
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨q,hq,hz⟩
    let p : T := ⟨q,C.transitive hq E.property⟩
    obtain ⟨hp,i,hi,hF⟩ := (hE p).1 hq
    exact ⟨i,p,hi,hp,hF,hz⟩
  · rintro ⟨i,p,hi,hp,hF,hz⟩
    exact ⟨p.val,(hE p).2 ⟨hp,i,hi,hF⟩,hz⟩

def Cap (p A δ β : T) : Prop :=
  ∀ a : T, a.val ∈ A.val → a.val ∈ δ.val → activeCode C p a → a.val ∈ β.val ∨ a = β

def capAt {n} (p A δ β : Fin n) : Formula n :=
  boundedAll A (Axioms.imp ((Formula.mem 0 δ.succ).and
    (PriorEastonConditions.activeAt p.succ 0))
    (Axioms.disj (.mem 0 β.succ) (.eq 0 β.succ)))

include M in
theorem realize_capAt {n} (p A δ β : Fin n) (env : Fin n → T) :
    realize GroundMem (capAt p A δ β) env ↔ Cap C (env p) (env A) (env δ) (env β) := by
  simp only [capAt,Cap,PriorEastonConditions.activeAt,activeCode,
    realize_boundedAll C,Axioms.realize_imp,Axioms.realize_disj,realize,realize_pairMemAt C M]
  exact ⟨fun h a ha hδ hp => h a ha ⟨hδ,hp⟩,fun h a ha hp => h a ha hp.1 hp.2⟩

def LeastCap (p A δ β : T) : Prop :=
  Cap C p A δ β ∧ ∀ γ : T, γ.val ∈ β.val → ¬ Cap C p A δ γ

def leastCapAt {n} (p A δ β : Fin n) : Formula n :=
  (capAt p A δ β).and (boundedAll β (.not (capAt p.succ A.succ δ.succ 0)))

include M in
theorem realize_leastCapAt {n} (p A δ β : Fin n) (env : Fin n → T) :
    realize GroundMem (leastCapAt p A δ β) env ↔ LeastCap C (env p) (env A) (env δ) (env β) := by
  simp only [leastCapAt,LeastCap,realize,realize_capAt C M,realize_boundedAll C]
  rfl

theorem least_cap_of_cap {A δ p : T} (hδo : δ.val.IsOrdinal)
    (h : ∃ β : T, β.val ∈ δ.val ∧ Cap C p A δ β) :
    ∃ β : T, β.val ∈ δ.val ∧ LeastCap C p A δ β := by
  let B : Set T := {β | β.val ∈ δ.val ∧ Cap C p A δ β}
  have hB : B.Nonempty := h
  obtain ⟨β,hβ,hLeast⟩ := (InvImage.wf (fun x : T => x.val) ZFSet.mem_wf).has_min B hB
  exact ⟨β,hβ.1,hβ.2,fun γ hγ hCap => hLeast γ ⟨hδo.isTransitive.mem_trans hγ hβ.1,hCap⟩ hγ⟩

theorem least_cap_unique {p A δ β γ : T} (hδ : δ.val.IsOrdinal)
    (hb : β.val ∈ δ.val) (hc : γ.val ∈ δ.val)
    (hB : LeastCap C p A δ β) (hC : LeastCap C p A δ γ) : β=γ := by
  rcases ZFSet.IsOrdinal.mem_trichotomous (hδ.mem hb) (hδ.mem hc) with h|h|h
  · exact (hC.2 β h hB.1).elim
  · exact Subtype.ext h
  · exact (hB.2 γ h hC.1).elim

private def capGraphEntryF : Formula 5 :=
  .ex (.ex ((pairAt 2 1 0).and
    (boundedEx 6 ((pairMemAt 4 2 0).and (leastCapAt 0 5 6 1)))))

include M in
private theorem realize_capGraphEntryF (z F A δ Q i β : T)
    (hz : z.val = ZFSet.pair i.val β.val) :
    realize GroundMem capGraphEntryF (extend z ![F,A,δ,Q]) ↔
      ∃ p : T, p.val ∈ Q.val ∧ ZFSet.pair i.val p.val ∈ F.val ∧ LeastCap C p A δ β := by
  simp only [capGraphEntryF,realize,ground_realize_pairAt C M,realize_boundedEx C,
    realize_pairMemAt C M,realize_leastCapAt C M]
  change (∃ j b : T, z.val = ZFSet.pair j.val b.val ∧
    ∃ p : T, p.val ∈ Q.val ∧ ZFSet.pair j.val p.val ∈ F.val ∧ LeastCap C p A δ b) ↔ _
  constructor
  · rintro ⟨j,b,e,h⟩
    obtain ⟨hj,hb⟩ := ZFSet.pair_inj.1 (e.symm.trans hz)
    rwa [show j=i from Subtype.ext hj,show b=β from Subtype.ext hb] at h
  · exact fun h => ⟨i,β,hz,h⟩

include M in
/-- Exact least-cap family as a set-owned graph on α × δ; no appeal
to external Choice or external regularity. -/
theorem actual_capGraph (α F Q A δ : T) (hF : GraphFunction F.val α.val Q.val)
    (hδ : δ.val.IsOrdinal)
    (h : ∀ p : T, p.val ∈ Q.val → ∃ β : T, β.val ∈ δ.val ∧ Cap C p A δ β) :
    ∃ B : T, GraphFunction B.val α.val δ.val ∧
      ∀ i β : T, i.val ∈ α.val → β.val ∈ δ.val →
        (ZFSet.pair i.val β.val ∈ B.val ↔
          ∃ p : T, p.val ∈ Q.val ∧ ZFSet.pair i.val p.val ∈ F.val ∧ LeastCap C p A δ β) := by
  let bound : T := ⟨ZFSet.prod α.val δ.val,prod_ground C M α.property δ.property⟩
  obtain ⟨B,hB⟩ := modelSep (n:=4) C M capGraphEntryF ![F,A,δ,Q] bound
  have hsub : B.val ⊆ bound.val := fun _ hz => ((hB ⟨_,C.transitive hz B.property⟩).1 hz).1
  have hRead (i β : T) (hi : i.val ∈ α.val) (hb : β.val ∈ δ.val) :
      ZFSet.pair i.val β.val ∈ B.val ↔
        ∃ p : T, p.val ∈ Q.val ∧ ZFSet.pair i.val p.val ∈ F.val ∧ LeastCap C p A δ β := by
    have hp : ZFSet.pair i.val β.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨hi,hb⟩
    let z : T := ⟨_,C.transitive hp bound.property⟩
    exact (hB z).trans ((and_iff_right hp).trans (realize_capGraphEntryF C M z F A δ Q i β rfl))
  refine ⟨B,⟨?_,fun z hz => ZFSet.mem_prod.1 (hsub hz),?_⟩,hRead⟩
  · intro x hx
    let i : T := ⟨x,C.transitive hx α.property⟩
    obtain ⟨v,hv,he⟩ := hF.total x hx
    let p : T := ⟨v,C.transitive hv Q.property⟩
    obtain ⟨β,hβ,hL⟩ := least_cap_of_cap C hδ (h p hv)
    exact ⟨β.val,hβ,(hRead i β hx hβ).2 ⟨p,hv,he,hL⟩⟩
  · intro x y z hy hz
    obtain ⟨hi,hβ⟩ := ZFSet.pair_mem_prod.1 (hsub hy)
    have hγ := (ZFSet.pair_mem_prod.1 (hsub hz)).2
    let i : T := ⟨x,C.transitive hi α.property⟩
    let β : T := ⟨y,C.transitive hβ δ.property⟩
    let γ : T := ⟨z,C.transitive hγ δ.property⟩
    obtain ⟨p,_,hp,hpB⟩ := (hRead i β hi hβ).1 hy
    obtain ⟨q,_,hq,hqB⟩ := (hRead i γ hi hγ).1 hz
    have e : p=q := Subtype.ext (hF.single _ _ _ hp hq)
    exact congrArg Subtype.val (least_cap_unique C hδ hβ hγ hpB (e.symm ▸ hqB))

private theorem graph_values_bounded {α δ B : T} (hδ : Regular C δ)
    (hα : α.val ∈ δ.val) (hB : GraphFunction B.val α.val δ.val) :
    ∃ d : T, d.val ∈ δ.val ∧ ∀ i r : T, i.val ∈ α.val → r.val ∈ δ.val →
      ZFSet.pair i.val r.val ∈ B.val → r.val ∈ d.val := by
  classical
  have hNon : ¬ CofinalGraph C B α δ := fun h => hδ.2 α hα ⟨B,hB,h⟩
  have h : ∃ d : T, d.val ∈ δ.val ∧ ¬ ∃ i r : T, i.val ∈ α.val ∧ r.val ∈ δ.val ∧
      ZFSet.pair i.val r.val ∈ B.val ∧ (d.val ∈ r.val ∨ d=r) := by
    by_contra hn
    apply hNon
    intro d hd
    by_contra hD
    exact hn ⟨d,hd,hD⟩
  obtain ⟨d,hd,hn⟩ := h
  refine ⟨d,hd,fun i r hi hr he => ?_⟩
  rcases ZFSet.IsOrdinal.mem_trichotomous (hδ.1.1.mem hr) (hδ.1.1.mem hd) with h|h|h
  · exact h
  · exact (hn ⟨i,r,hi,hr,he,.inr (Subtype.ext h.symm)⟩).elim
  · exact (hn ⟨i,r,hi,hr,he,.inl h⟩).elim

include M in
/-- The literal union of a target-coded family of high conditions
indexed by α≤κ has real Easton support internally. No closure of the
prior ambient universe or external regularity of κ is involved. -/
theorem high_union_bounded {κ α F Q A W L Bit R r : T}
    (hκ : κ.val.IsOrdinal) (hα : α.val ∈ κ.val ∨ α.val = κ.val)
    (hF : GraphFunction F.val α.val Q.val)
    (hQ : ∀ p : T, p.val ∈ Q.val → Condition C p A W L Bit R ∧ HighOnly κ.val p.val)
    (hR : ∀ δ : T, δ.val ∈ R.val → Regular C δ ∧ ∃ b : T, b.val ∈ δ.val)
    (hr : ∀ z, z ∈ r.val ↔ UnionRows C α F Q z) :
    Bounded C r A R := by
  intro δ hδ
  obtain ⟨hδr,hem⟩ := hR δ hδ
  have disj : δ.val ∈ κ.val ∨ δ.val = κ.val ∨ κ.val ∈ δ.val :=
    ZFSet.IsOrdinal.mem_trichotomous hδr.1.1 hκ
  have noBelow (hd : δ.val ⊆ κ.val) (a : T) (haδ : a.val ∈ δ.val) :
      ¬ activeCode C r a := by
    rintro ⟨t,ht⟩
    obtain ⟨_,p,_,hp,_,hpt⟩ := (hr _).1 ht
    obtain ⟨a',t',ha',e⟩ := ((hQ p hp).2 _) hpt
    have eq : a.val = a' := (ZFSet.pair_inj.1 e).1
    exact ZFSet.mem_asymm (hd haδ) (eq.symm ▸ ha')
  rcases disj with h|h|h
  · obtain ⟨b,hb⟩ := hem
    exact ⟨b,hb,fun a _ haδ hp => (noBelow (hκ.subset_of_mem h) a haδ hp).elim⟩
  · obtain ⟨b,hb⟩ := hem
    exact ⟨b,hb,fun a _ haδ hp => (noBelow (fun _ hz => h ▸ hz) a haδ hp).elim⟩
  · have hαδ : α.val ∈ δ.val := hα.elim (fun ha => hδr.1.1.isTransitive.mem_trans ha h) (fun e => e.symm ▸ h)
    obtain ⟨B,hB,hBR⟩ := actual_capGraph C M α F Q A δ hF hδr.1.1
      (fun p hp => (hQ p hp).1.support δ hδ)
    obtain ⟨d,hd,hBound⟩ := graph_values_bounded C hδr hαδ hB
    refine ⟨d,hd,fun a ha haδ hAct => ?_⟩
    obtain ⟨t,ht⟩ := hAct
    obtain ⟨i,p,hi,hp,hip,hpt⟩ := (hr _).1 ht
    obtain ⟨z,hz,hip'⟩ := hB.total i.val hi
    let b : T := ⟨z,C.transitive hz δ.property⟩
    obtain ⟨p',_,hip'',hcap⟩ := (hBR i b hi hz).1 hip'
    have he : p'=p := Subtype.ext (hF.single _ _ _ hip'' hip)
    have hb : b.val ∈ d.val := hBound i b hi hz hip'
    have hcap' : Cap C p A δ b := he ▸ hcap.1
    have ha' := hcap' a ha haδ ⟨t,hpt⟩
    exact .inl (ha'.elim (fun h => (hδr.1.1.mem hd).isTransitive.mem_trans h hb) (fun he' => he'.symm ▸ hb))

#print axioms actual_union
#print axioms actual_capGraph
#print axioms high_union_bounded

end KYGroundModel.PriorHighFamily
