import KYPriorDenseDescent

set_option maxHeartbeats 1000000
set_option Elab.async false

/-! The upward closure of an actual prior descending table is an
actual prior-owned generic filter for the covered target traces. -/

namespace KYGroundModel.PriorDenseDescent

open Set
open GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open UltrapowerSentence (boundedAll boundedEx realize_boundedAll realize_boundedEx)
open GroundRelationRecursion (subsetsAt realize_subsetsAt)
open PriorGroundUltrapower (GroundWellOrdering)
open PriorDenseCandidates (DenseSubset)
open CriticalSentenceParts (GraphFunction)
open PriorEastonForcingCodes (Typed code code_mem code_surjective le_iff_code ExternalF)
open WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P Q : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

private def closureF : Formula 4 :=
  boundedEx 1 (boundedEx 4 ((pairMemAt 4 1 0).and (subsetsAt 2 0)))

include M in
theorem prior_owned_upward_closure (L R F : T) :
    ∃ S : T, ∀ q : ZFSet.{u}, q ∈ S.val ↔
      q ∈ R.val ∧ ∃ i ∈ L.val, ∃ p ∈ R.val, ZFSet.pair i p ∈ F.val ∧ q ⊆ p := by
  obtain ⟨S,hS⟩ := modelSep (n:=3) C M closureF ![L,F,R] R
  have eq (q : T) : q.val ∈ S.val ↔ q.val ∈ R.val ∧
      ∃ i : T, i.val ∈ L.val ∧ ∃ p : T, p.val ∈ R.val ∧ ZFSet.pair i.val p.val ∈ F.val ∧ q.val ⊆ p.val := by
    exact (hS q).trans (Iff.rfl.and (by
      simp only [closureF,realize_boundedEx C,realize_pairMemAt C M,realize_subsetsAt C,realize]
      rfl))
  refine ⟨S,fun q => ⟨?_,?_⟩⟩
  · intro hq
    obtain ⟨hq',i,hi,p,hp,hif,hsub⟩ := (eq ⟨q,C.transitive hq S.property⟩).mp hq
    exact ⟨hq',i.val,hi,p.val,hp,hif,hsub⟩
  · rintro ⟨hq,i,hi,p,hp,hif,hsub⟩
    exact (eq ⟨q,C.transitive hq R.property⟩).mpr
      ⟨hq,⟨i,C.transitive hi L.property⟩,hi,⟨p,C.transitive hp R.property⟩,hp,hif,hsub⟩

variable {D : CodedGround Q}

/-- Every dense trace can be matched by an actual value of the owned
enumeration. The trace may contain nonconditions outside the high tail. -/
def CoversTargetDense (R L E : T) (R' : GroundType D) : Prop :=
  ∀ d : GroundType D, (∀ q : Typed R'.val, ∃ p ≤ q, code p ∈ d.val) →
    ∃ i ∈ L.val, ∃ a, ZFSet.pair i a ∈ E.val ∧ ∀ p ∈ R.val, p ∈ a → p ∈ d.val

include M in
theorem prior_owned_generic_from_descent (L R E F B : T) (R' : GroundType D) (eq : R'.val = R.val)
    (hL : L.val.IsOrdinal) (hne : ∃ i : ZFSet.{u}, i ∈ L.val)
    (hF : GraphFunction F.val L.val R.val) (desc : Descending F.val)
    (hit : ∀ i ∈ L.val, ∀ p, ZFSet.pair i p ∈ F.val → ∃ d, ZFSet.pair i d ∈ E.val ∧ p ∈ d)
    (hE : GraphFunction E.val L.val B.val) (cover : CoversTargetDense C R L E R') :
    ∃ J : Set (Typed R'.val), ∃ S : T, ExternalF D R' J ∧
      ∀ p : Typed R'.val, code p ∈ S.val ↔ p ∈ J := by
  obtain ⟨S,hS⟩ := prior_owned_upward_closure C M L R F
  let J : Set (Typed R'.val) := {p | code p ∈ S.val}
  have adm (p : Typed R'.val) : code p ∈ R.val := eq ▸ code_mem p
  have row_in {i p : ZFSet.{u}} (hi : i ∈ L.val) (hp : p ∈ R.val) (h : ZFSet.pair i p ∈ F.val) : p ∈ S.val :=
    (hS p).mpr ⟨hp,i,hi,p,hp,h,fun _ h' => h'⟩
  refine ⟨J,S,⟨?_,?_,?_,?_⟩,fun _ => Iff.rfl⟩
  · obtain ⟨i,hi⟩ := hne
    obtain ⟨p,hp,hf⟩ := hF.total i hi
    obtain ⟨q,hq⟩ := code_surjective (eq.symm ▸ hp)
    refine ⟨q,?_⟩
    change code q ∈ S.val
    exact hq.symm ▸ row_in hi hp hf
  · intro p q hp hpq
    obtain ⟨_,i,hi,t,ht,hif,hsub⟩ := (hS _).mp hp
    exact (hS _).mpr ⟨adm q,i,hi,t,ht,hif,fun x hx => hsub (((le_iff_code p q).mp hpq) hx)⟩
  · intro p q hp hq
    obtain ⟨_,i,hi,t,ht,hif,hs⟩ := (hS _).mp hp
    obtain ⟨_,k,hk,v,hv,hkf,hvs⟩ := (hS _).mp hq
    have combine : ∃ z : ZFSet.{u}, z ∈ S.val ∧ code p ⊆ z ∧ code q ⊆ z := by
      rcases ZFSet.IsOrdinal.mem_trichotomous (hL.mem hi) (hL.mem hk) with hlt|he|hgt
      · exact ⟨v,row_in hk hv hkf,fun x hx => desc i k t v hlt hif hkf (hs hx),hvs⟩
      · have et : t=v := hF.single i t v hif (he.symm ▸ hkf)
        exact ⟨v,row_in hk hv hkf,et ▸ hs,hvs⟩
      · exact ⟨t,row_in hi ht hif,hs,fun x hx => desc k i v t hgt hkf hif (hvs hx)⟩
    obtain ⟨z,hz,hpz,hqz⟩ := combine
    obtain ⟨r,hr⟩ := code_surjective (eq.symm ▸ ((hS z).mp hz).1)
    refine ⟨r,?_,(le_iff_code r p).mpr (hr.symm ▸ hpz),(le_iff_code r q).mpr (hr.symm ▸ hqz)⟩
    change code r ∈ S.val
    exact hr.symm ▸ hz
  · intro d hd
    obtain ⟨i,hi,a,ha,htrace⟩ := cover d hd
    obtain ⟨p,hp,hf⟩ := hF.total i hi
    obtain ⟨v,hv,hpv⟩ := hit i hi p hf
    have ev := hE.single i v a hv ha
    obtain ⟨r,hr⟩ := code_surjective (eq.symm ▸ hp)
    refine ⟨r,?_,hr.symm ▸ htrace p hp (ev ▸ hpv)⟩
    change code r ∈ S.val
    exact hr.symm ▸ row_in hi hp hf

include M in
theorem prior_owned_generic (AC : GroundWellOrdering C) (L R E B : T) (R' : GroundType D)
    (eq : R'.val = R.val) (hL : L.val.IsOrdinal) (hne : ∃ i : ZFSet.{u}, i ∈ L.val)
    (hE : GraphFunction E.val L.val B.val) (dense : EnumeratedDense C L R E)
    (closed : PrefixClosure C L R) (cover : CoversTargetDense C R L E R') :
    ∃ J : Set (Typed R'.val), ∃ S : T, ExternalF D R' J ∧
      ∀ p : Typed R'.val, code p ∈ S.val ↔ p ∈ J := by
  obtain ⟨F,hF,hd,hm⟩ := prior_owned_descent C M AC L R E hL dense closed
  exact prior_owned_generic_from_descent C M L R E F B R' eq hL hne hF hd hm hE cover

#print axioms prior_owned_upward_closure
#print axioms prior_owned_generic_from_descent
#print axioms prior_owned_generic

end KYGroundModel.PriorDenseDescent
