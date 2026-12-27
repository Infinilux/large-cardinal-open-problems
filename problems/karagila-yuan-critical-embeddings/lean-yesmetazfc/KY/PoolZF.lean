import KY.PoolSets

/-! ZF for an arbitrary hereditary pool satisfying three name-level
closure conditions. The check-name argument and schema decoding are
adapted from YesMetaZFC Model/Forcing/Extension/Choice.lean (fdf328e5,
Apache-2.0). All values live in the restricted quotient. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel
universe u
variable {M : Structure.{u}} {K : Guard} {P : Order M}
variable (A : Pool K P) {G : M.Domain → Prop} (Z : M.Models ZF)
  (g : Generic_d M P.B P.R P.z G)
local_alias "W" => model A G

/-- A fixed greatest positive label suffices. Other labels need not
give admissible check names. -/
def Checks (K : Guard) (P : Order M) : Prop :=
  ∃ b : P.Pos, (∀ p : P.Pos, P.pre.le p b) ∧
    ∀ a t, Check_d M b.val a t → Allowed K P t

include Z g
theorem infinity (checks : Checks K P) :
    ∃ T : W.Domain,
      (∃ e : W.Domain, (∀ x, ¬ W.mem x e) ∧ W.mem e T) ∧
      ∀ x, W.mem x T → ∃ s, (∀ y, W.mem y s ↔ W.mem y x ∨ y = x) ∧ W.mem s T := by
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨b,top,allowed⟩ := checks
  have hb := g.upward p b.val hp b.property.1 (top ⟨p,g.proper p hp⟩)
  have cv a : ∃ t, ∃ x : W.Domain, Check_d M b.val a t ∧
      Qval_d M P.B P.R P.z G t x.val := by
    obtain ⟨t,ht,_⟩ := zf_check_l M Z b.property.1 a
    obtain ⟨x,_,vx⟩ := valExists (G := G) A (allowed a t ht)
    exact ⟨t,x,ht,vx⟩
  have cm {a t} {x y : W.Domain} (hc : Check_d M b.val a t)
      (hv : Qval_d M P.B P.R P.z G t x.val) :
      W.mem y x ↔ ∃ c s, M.mem c a ∧ Check_d M b.val c s ∧ Qval_d M P.B P.R P.z G s y.val :=
    check_val_mem_l P.laws Z g hc hv hb
  obtain ⟨I,⟨e,he,ei⟩,ind⟩ := KP.exists_inductive (ZF.modelsKP Z)
  obtain ⟨t,T,ct,vt⟩ := cv I
  obtain ⟨r,E,cr,vr⟩ := cv e
  refine ⟨T,⟨E,fun x hx => ?_,(cm ct vt).mpr ⟨e,r,ei,cr,vr⟩⟩,fun x hx => ?_⟩
  · obtain ⟨c,_,hc,_⟩ := (cm cr vr).mp hx
    exact he c hc
  obtain ⟨a,u,ai,cu,vu⟩ := (cm ct vt).mp hx
  obtain ⟨s,sa,si⟩ := ind a ai
  obtain ⟨v,S,cs,vs⟩ := cv s
  refine ⟨S,fun y => ⟨fun hy => ?_,?_⟩,(cm ct vt).mpr ⟨s,v,si,cs,vs⟩⟩
  · obtain ⟨c,w,hw,cw,vw⟩ := (cm cs vs).mp hy
    rcases (sa c).mp hw with ca | eq
    · exact .inl ((cm cu vu).mpr ⟨c,w,ca,cw,vw⟩)
    · obtain rfl := Z.1.eq_of_same_members c a eq
      obtain rfl := check_unique_l M Z.1 (check_ind_l M Z) b.val _ w u cw cu
      exact .inr (Subtype.ext (qval_unique_l vw vu))
  · rintro (hy | rfl)
    · obtain ⟨c,w,hc,cw,vw⟩ := (cm cu vu).mp hy
      exact (cm cs vs).mpr ⟨c,w,(sa c).mpr (.inl hc),cw,vw⟩
    · exact (cm cs vs).mpr ⟨a,u,sa.predecessor_mem,cu,vu⟩

attribute [local simp] Formula.satisfies_mem_iff Formula.satisfies_neg_iff
  Formula.satisfies_conj_iff Formula.satisfies_disj_iff Formula.satisfies_imp_iff
  Formula.satisfies_iff_iff Formula.satisfies_forall_iff Formula.satisfies_exists_iff
  Formula.satisfies_subset_iff

/-- All standard instances of both schemas are included. -/
theorem modelsZF (cover : Covers K P) (stable : CutStable K P) (checks : Checks K P) :
    W.Models ZF := by
  have ex := ext A Z g
  refine ⟨ex,fun s hs => ?_⟩
  rw [SetTheory.Structure.satisfiesSentence_iff]
  intro f
  cases hs with
  | extensionality =>
    simpa [Axioms.extensionality,Sentence.ofFormula,Formula.satisfies_extensionalEq_iff_eq ex]
      using ex.eq_of_same_members
  | emptySet =>
    simpa [Axioms.emptySet,Sentence.ofFormula] using empty A Z g stable
  | foundation =>
    simpa [Axioms.foundation,Sentence.ofFormula] using foundation A Z g
  | pairing =>
    simpa [Axioms.pairing,Sentence.ofFormula,Formula.satisfies_extensionalEq_iff_eq ex,
      Definitional.Term.eval_newest,Definitional.Term.eval_weaken] using pairing A Z g cover stable
  | union =>
    simpa [Axioms.union,Sentence.ofFormula] using unions A Z g cover stable
  | powerSet =>
    simpa [Axioms.powerSet,Sentence.ofFormula] using power A Z g cover stable
  | infinity =>
    simpa [Axioms.infinity,Sentence.ofFormula,Formula.satisfies_forallMem_iff,
      Formula.satisfies_extensionalEq_iff_eq ex,Definitional.Term.eval_newest,
      Definitional.Term.eval_weaken] using infinity A Z g checks
  | separation φ =>
    apply (Formula.satisfies_forallClosure_iff (ℳ := W) f (Axioms.Schema.separationCore φ)).mpr
    intro b
    apply (Axioms.Schema.separation_sat_iff_d _ φ).mpr
    intro X
    obtain ⟨Y,h⟩ := separation A Z g stable φ.code.erase φ.code.closed ⟨b,f⟩ X
    exact ⟨Y,fun x => (h x).trans (and_congr_right fun _ =>
      (UnarySchema.denote_iff φ _ _).symm)⟩
  | collection φ =>
    exact (Formula.satisfies_forallClosure_iff (ℳ := W) f (Axioms.Schema.collectionCore φ)).mpr
      fun b => (Axioms.Schema.collection_sat_iff_d _ φ).mpr (collection A Z g cover φ ⟨b,f⟩)
end KY.Guarded
