import KYPortableTailQuotient
import KYSyntacticAtomSemantic

/-! Basic forcing factor law: projecting an atom through the **given**
generic high filter commutes with forcing negation. Genericity is used
only to meet dense decisions of pure tail witness queries. -/

set_option Elab.async false
set_option maxHeartbeats 1700000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open KYForcingNames.Atomic (GenericOver DenseBelow)
open scoped Classical

universe u v
variable {P : Type u} {T : Type v} [Preorder P] [Preorder T]

def Proj (H : Set T) (D : P → T → Prop) (p : P) : Prop :=
  ∃ h∈H, D p h

def Neg₁ (D : P → Prop) (p : P) : Prop := ∀ q≤p, ¬ D q

def Neg₂ (D : P → T → Prop) (p : P) (h : T) : Prop :=
  ∀ q≤p, ∀ t≤h, ¬ D q t

def Reg₁ (D : P → Prop) : P → Prop := Neg₁ (Neg₁ D)
def Reg₂ (D : P → T → Prop) : P → T → Prop := Neg₂ (Neg₂ D)

def TailDecision (D : P → T → Prop) (p : P) : Set T :=
  {t | (∃ q≤p, D q t) ∨ ∀ h≤t, ∀ q≤p, ¬ D q h}

def MeetsDecisions (H : Set T) (D : P → T → Prop) : Prop :=
  ∀ p, ∃ h∈H, h∈TailDecision D p

def Down₂ (D : P → T → Prop) : Prop :=
  ∀ {p q t h}, q≤p → h≤t → D p t → D q h

theorem tailDecision_dense (D : P → T → Prop) (p : P) :
    ∀ t : T, ∃ h≤t, h∈TailDecision D p := by
  intro t
  by_cases h : ∃ s≤t, ∃ q≤p, D q s
  · obtain ⟨s,hs,q,hq,hD⟩ := h
    exact ⟨s,hs,.inl ⟨q,hq,hD⟩⟩
  · exact ⟨t,le_rfl,.inr (fun s hs q hq hD => h ⟨s,hs,q,hq,hD⟩)⟩

theorem meetsDecisions_of_generic (D : P → T → Prop)
    (H : Set T) (C : Set (Set T)) (hH : GenericOver C H)
    (owned : ∀ p, TailDecision D p∈C) :
    MeetsDecisions H D := by
  intro p
  obtain ⟨t,ht⟩ := hH.nonempty
  have hd : DenseBelow (TailDecision D p) t := fun s _ => tailDecision_dense D p s
  obtain ⟨h,hh,_,he⟩ := hH.meet t ht _ (owned p) hd
  exact ⟨h,hh,he⟩

theorem proj_neg (H : Set T) {D : P → T → Prop} (hD : Down₂ D)
    (dir : ∀ {h t : T}, h∈H → t∈H → ∃ s∈H, s≤h ∧ s≤t)
    (dec : MeetsDecisions H D) (p : P) :
    Proj H (Neg₂ D) p ↔ Neg₁ (Proj H D) p := by
  constructor
  · rintro ⟨h,hh,hn⟩ q hq ⟨t,ht,he⟩
    obtain ⟨s,_,hsh,hst⟩ := dir hh ht
    exact hn q hq s hsh (hD le_rfl hst he)
  · intro hn
    obtain ⟨h,hh,hdec⟩ := dec p
    rcases hdec with ⟨q,hq,hDq⟩|hn'
    · exact (hn q hq ⟨h,hh,hDq⟩).elim
    · exact ⟨h,hh,fun q hq t ht => hn' t ht q hq⟩

theorem neg₂_down (D : P → T → Prop) : Down₂ (Neg₂ D) :=
  fun hp hh h q hq s hs => h q (hq.trans hp) s (hs.trans hh)

theorem proj_reg (H : Set T) {D : P → T → Prop} (hD : Down₂ D)
    (dir : ∀ {h t : T}, h∈H → t∈H → ∃ s∈H, s≤h ∧ s≤t)
    (dec : MeetsDecisions H D) (decNeg : MeetsDecisions H (Neg₂ D)) (p : P) :
    Proj H (Reg₂ D) p ↔ Reg₁ (Proj H D) p := by
  exact (proj_neg H (neg₂_down D) dir decNeg p).trans
    (forall_congr' fun q => imp_congr_right (fun _ => not_congr (proj_neg H hD dir dec q)))

theorem reg₁_dense {D : P → Prop} {p : P} :
    Reg₁ D p ↔ ∀ q≤p, ∃ r≤q, D r := by
  classical
  change (∀ q≤p, ¬ (∀ r≤q, ¬ D r)) ↔ _
  push Not
  rfl

theorem reg₂_dense {D : P → T → Prop} {p : P} {h : T} :
    Reg₂ D p h ↔ ∀ q≤p, ∀ t≤h, ∃ r≤q, ∃ s≤t, D r s := by
  classical
  change (∀ q≤p, ∀ t≤h, ¬ (∀ r≤q, ∀ s≤t, ¬ D r s)) ↔ _
  push Not
  rfl

theorem eventualEq_of_pointwise_projection
    {A B : Type*} (F : Set P) (H : Set T)
    (productFrame : Frame (P × T) A) (headFrame : Frame P B) (slice : A → B)
    (h : ∀ a b p, Proj H (fun q t => productFrame.eqF (q,t) a b) p ↔ headFrame.eqF p (slice a) (slice b))
    (a b : A) :
    eventualEq productFrame (F ×ˢ H) a b ↔ eventualEq headFrame F (slice a) (slice b) := by
  constructor
  · rintro ⟨⟨p,t⟩,⟨hp,ht⟩,he⟩
    exact ⟨p,hp,(h a b p).mp ⟨t,ht,he⟩⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨t,ht,ht'⟩ := (h a b p).mpr he
    exact ⟨(p,t),⟨hp,ht⟩,ht'⟩

#print axioms proj_neg
#print axioms proj_reg
#print axioms eventualEq_of_pointwise_projection

end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

