import KYOriginalPreparedHigh
import KYOriginalNativeDiagonal
import KYRemark32Closure
import KYPortableNativeImageContext

/-! Restriction at a ground λ<κ commutes with the elementary map,
and cuts off no coordinate of the actual high factor above σ=κ.
The verified full-system tail generic can therefore be reused literally
for the higher-support variant. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableTail (elementary_image_zero elementary_image_succ)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000
universe u v
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M

def restrictedStagesAt {n} (lam D E : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 E.succ)
    ((Formula.mem 0 D.succ).and (.mem lam.succ 0)))

theorem realize_restrictedStagesAt {n} (lam D E : Fin n) (ρ : Fin n → A) :
    realize R (restrictedStagesAt lam D E) ρ ↔
      ∀ a, R a (ρ E) ↔ R a (ρ D) ∧ R (ρ lam) a := by
  simp only [restrictedStagesAt,Axioms.realize_all,Axioms.realize_equiv,realize]
  rfl

theorem restricted_stages_image {T : Type v} (S : T → T → Prop)
    (j : A → T) (elem : Elementary R S j) {lam D D' : A}
    (read : ∀ a, R a D' ↔ R a D ∧ R lam a) :
    ∀ a, S a (j D') ↔ S a (j D) ∧ S (j lam) a :=
  (realize_restrictedStagesAt S 0 1 2 (j ∘ (![lam,D,D'] : Fin 3 → A))).1
    ((elem (restrictedStagesAt (0 : Fin 3) 1 2) ![lam,D,D']).2
      ((realize_restrictedStagesAt R 0 1 2 ![lam,D,D']).2 read))

theorem add_condition_active_stage {D Cuts p a : A}
    (cond : AddEastonCondition R M p D Cuts) (act : Active R M p a) : R a D := by
  obtain ⟨t,ht⟩ := act
  obtain ⟨b,i,d,c,eq,hb,_,_,_⟩ := cond.1 _ ht
  exact (pair_inj R M eq).1.symm ▸ hb

theorem add_condition_restrict_stages {D D' Cuts p : A}
    (incl : sub R D' D)
    (cond : AddEastonCondition R M p D Cuts)
    (active : ∀ a, R a D → Active R M p a → R a D') :
    AddEastonCondition R M p D' Cuts := by
  refine ⟨?_,cond.2.1,?_,fun a ha => cond.2.2.2 a (incl a ha)⟩
  · intro x hx
    obtain ⟨a,i,d,c,eq,ha,hi,hd,hc⟩ := cond.1 x hx
    have act : Active R M p a := ⟨_,eq ▸ hx⟩
    exact ⟨a,i,d,c,eq,active a ha act,hi,hd,hc⟩
  · intro d hd
    obtain ⟨b,hb,h⟩ := cond.2.2.1 d hd
    exact ⟨b,hb,fun a ha had hAct => h a (incl a ha) had hAct⟩

theorem add_condition_extend_stage_table {D D' Cuts p : A}
    (incl : sub R D' D) (pos : ∀ a, R a D → R z₀ a)
    (cond : AddEastonCondition R M p D' Cuts) :
    AddEastonCondition R M p D Cuts := by
  refine ⟨?_,cond.2.1,?_,?_⟩
  · intro x hx
    obtain ⟨a,i,d,c,eq,ha,hi,hd,hc⟩ := cond.1 x hx
    exact ⟨a,i,d,c,eq,incl a ha,hi,hd,hc⟩
  · intro d hd
    obtain ⟨b,hb,h⟩ := cond.2.2.1 d hd
    exact ⟨b,hb,fun a _ had hAct => h a (add_condition_active_stage R M cond hAct) had hAct⟩
  · intro a ha
    by_cases h : R a D'
    · exact cond.2.2.2 a h
    · obtain ⟨E,hE⟩ := exists_coordinateSlice R M p a
      have he : sub R E z₀ := by
        intro x hx
        obtain ⟨hxP,t,eq⟩ := (hE x).1 hx
        exact (h (add_condition_active_stage R M cond ⟨t,eq ▸ hxP⟩)).elim
      obtain ⟨J,hJ⟩ := coded_inclusion R M he
      exact ⟨E,J,z₀,pos a ha,hE,hJ⟩

theorem original_high_pool_after_restriction {D D' Cuts Q Q' H lam σ : A}
    (read : ∀ a, R a D' ↔ R a D ∧ R lam a)
    (pos : ∀ a, R a D → R z₀ a)
    (hLamσ : R lam σ)
    (ord : ∀ a, R a D → CodedOrdinal R a)
    (pool : ∀ p, R p Q ↔ AddEastonCondition R M p D Cuts)
    (pool' : ∀ p, R p Q' ↔ AddEastonCondition R M p D' Cuts)
    (HRead : HighPool R M Q H D σ) :
    HighPool R M Q' H D' σ := by
  have incl : sub R D' D := fun a ha => ((read a).1 ha).1
  intro p
  refine (HRead p).trans ⟨?_,?_⟩
  · rintro ⟨hp,high⟩
    refine ⟨(pool' p).2 (add_condition_restrict_stages R M incl ((pool p).1 hp) ?_),
      fun a ha hAct => high a (incl a ha) hAct⟩
    intro a ha hAct
    exact (read a).2 ⟨ha,(ord a ha).1 lam σ hLamσ (high a ha hAct)⟩
  · rintro ⟨hp,high⟩
    have cond := (pool' p).1 hp
    exact ⟨(pool p).2 (add_condition_extend_stage_table R M incl pos cond),
      fun a _ hAct => high a (add_condition_active_stage R M cond hAct) hAct⟩

private def unorderedPairAt {n} (p a b : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 p.succ)
    (Axioms.disj (.eq 0 a.succ) (.eq 0 b.succ)))

private theorem realize_unorderedPairAt {n} (p a b : Fin n) (ρ : Fin n → A) :
    realize R (unorderedPairAt p a b) ρ ↔ ρ p=upair R M (ρ a) (ρ b) := by
  simp only [unorderedPairAt,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,realize]
  refine ⟨fun h => ext R M _ _ (fun x => (h x).trans (mem_upair R M _ _ x).symm),?_⟩
  intro h x
  change (R x (ρ p) ↔ x=ρ a ∨ x=ρ b)
  rw [h,mem_upair R M]

private theorem elementary_unorderedPair_image {T : Type v} (S : T → T → Prop) (N : WModelOfZF S)
    (j : A → T) (elem : Elementary R S j) (a b : A) :
    j (upair R M a b)=upair S N (j a) (j b) := by
  let ρ : Fin 3 → A := ![upair R M a b,a,b]
  exact (realize_unorderedPairAt S N 0 1 2 (j ∘ ρ)).1
    ((elem (unorderedPairAt (0 : Fin 3) 1 2) ρ).2 ((realize_unorderedPairAt R M 0 1 2 ρ).2 rfl))

theorem image_AddEastonCondition_pool {T : Type v} (S : T → T → Prop) (N : WModelOfZF S)
    (j : A → T) (elem : Elementary R S j) {D Cuts : A}
    (X : OriginalAction R M D Cuts) :
    ∀ p, S p (j X.Q) ↔ AddEastonCondition S N p (j D) (j Cuts) := by
  have hp := image_literal_condition_pool S N R M j elem (X.pool R M)
  have hWidth := image_widthIdentity S R j elem X.width
  have hz := elementary_image_zero R M S N j elem
  have hSingle : j (single R M z₀)=single S N (InternalOmega.zero S N) := by
    change j (upair R M z₀ z₀)=upair S N (InternalOmega.zero S N) (InternalOmega.zero S N)
    rw [elementary_unorderedPair_image R M S N j elem,hz]
  have hBit : j (upair R M z₀ (InternalOmega.succ R M z₀)) =
      upair S N (InternalOmega.zero S N) (InternalOmega.succ S N (InternalOmega.zero S N)) := by
    rw [elementary_unorderedPair_image R M S N j elem,elementary_image_succ R M S N j elem,hz]
  intro p
  have h := hp p
  rw [hSingle,hBit] at h
  exact h.trans (condition_iff_add S N p (j D) (j X.L) (j Cuts) hWidth)

#print axioms restricted_stages_image
#print axioms original_high_pool_after_restriction
#print axioms image_AddEastonCondition_pool
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
