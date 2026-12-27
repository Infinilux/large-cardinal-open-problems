import KYActualQ41Aux
import KYGlobalUltrapowerSentence

/-! Uncountability and cardinality of an actual critical ordinal in the
source W, without ambient cardinal arithmetic or a choice axiom in W. -/
namespace KYGroundModel.PriorPureGlobal
open GroundDischarge GroundHS CriticalSentenceParts CriticalClosedBound
open GlobalUltrapowerSentence
open KaragilaYuan.InternalLos KYFinalRank
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (mathlib_embedding_fullAgreement)
open scoped FirstOrder Classical

set_option Elab.async false
set_option maxHeartbeats 1200000

universe u
variable {P : Type u} {C : CodedGround P}

/-- Same underlying actual membership target, with no decoder operations
used. -/
def targetCarrier (N : Set ZFSet.{u}) (hN : TransitivePart N) : CodedGround P where
  ground := N
  transitive := fun h₁ h₂ => hN h₁ h₂
  condCode := fun _ => ∅
  decode := fun _ => none
  decode_entries := by intro a x h; cases h

theorem modelTarget {N : Set ZFSet.{u}} (hN : TransitivePart N)
    (M : GroundModelZF C) (e : C.ground ↪ₑ[memLanguage] N) :
    GroundModelZF (targetCarrier (P:=P) N hN) := by
  intro φ hφ
  have h := (mathlib_embedding_fullAgreement e φ (Axioms.emptyEnv : Fin 0 → C.ground)).2 (M φ hφ)
  have he : (e ∘ (Axioms.emptyEnv : Fin 0 → C.ground)) = (Axioms.emptyEnv : Fin 0 → N) :=
    Subsingleton.elim _ _
  rw [he] at h
  exact h

def LiteralCritical {N : Set ZFSet.{u}} (k : GroundType C)
    (e : C.ground ↪ₑ[memLanguage] N) : Prop :=
  (∀ a : GroundType C, a.val ∈ k.val → (e a).val = a.val) ∧ (e k).val ≠ k.val

theorem literalCritical_moves_up {N : Set ZFSet.{u}} (hN : TransitivePart N)
    (k : GroundType C) (hk : k.val.IsOrdinal) (e : C.ground ↪ₑ[memLanguage] N)
    (h : LiteralCritical k e) : (e k).val.IsOrdinal ∧ k.val ∈ (e k).val := by
  let T := targetCarrier (P:=P) N hN
  have ho : (e k).val.IsOrdinal := (realize_ordinalAt T 0 (fun _ : Fin 1 => e k)).1
    ((mathlib_embedding_fullAgreement e (ordinalAt (0 : Fin 1)) (fun _ : Fin 1 => k)).2
      ((realize_ordinalAt C 0 (fun _ : Fin 1 => k)).2 hk))
  have hle : k.val ⊆ (e k).val := by
    intro x hx
    let a : GroundType C := ⟨x,C.transitive hx k.property⟩
    have he := (mathlib_embedding_fullAgreement e (Formula.mem (0 : Fin 2) 1) (![a,k])).2 hx
    change (e a).val ∈ (e k).val at he
    rw [h.1 a hx] at he
    exact he
  refine ⟨ho,?_⟩
  rcases ZFSet.IsOrdinal.mem_trichotomous hk ho with hlt|heq|hgt
  · exact hlt
  · exact (h.2 heq.symm).elim
  · exact (ZFSet.mem_irrefl _ (hle hgt)).elim

private theorem realize_graphInjectiveAt (M : GroundModelZF C) {n} (f k b : Fin n)
    (r : Fin n → GroundType C) :
    realize GroundMem (UltrapowerSentence.oneToOneAt f k b) r ↔
      ∀ a : GroundType C, a.val ∈ (r k).val → ∀ c : GroundType C, c.val ∈ (r k).val →
        ∀ y : GroundType C, y.val ∈ (r b).val →
          (ZFSet.pair a.val y.val ∈ (r f).val ∧ ZFSet.pair c.val y.val ∈ (r f).val) → a=c := by
  simp only [UltrapowerSentence.oneToOneAt,UltrapowerSentence.realize_boundedAll C,
      Axioms.realize_imp,realize_pairMemAt C M,realize]
  rfl

private def hitAt {n} (f k y : Fin n) : Formula n :=
  .ex (.and (.mem 0 k.succ) (pairMemAt f.succ 0 y.succ))

private theorem realize_hitAt (M : GroundModelZF C) {n} (f k y : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (hitAt f k y) ρ ↔
      ∃ x : GroundType C, x.val ∈ (ρ k).val ∧ ZFSet.pair x.val (ρ y).val ∈ (ρ f).val := by
  simp only [hitAt,realize,realize_pairMemAt C M]
  rfl

/-- If an internal f injects k into a smaller fixed ordinal, e(f)(k)
would be a fixed target value. Elementarity reflects that very value
into the original range; injectivity of e(f) then puts k below itself. -/
theorem no_admitted_injection_below_critical {N : Set ZFSet.{u}} (hN : TransitivePart N)
    (M : GroundModelZF C) (k b : GroundType C) (hk : k.val.IsOrdinal) (hb : b.val ∈ k.val)
    (e : C.ground ↪ₑ[memLanguage] N) (h : LiteralCritical k e) :
    ¬ AdmittedInjection C k b := by
  rintro ⟨f,hf,hi⟩
  let T := targetCarrier (P:=P) N hN
  let M' := modelTarget hN M e
  let r : Fin 3 → GroundType C := ![f,k,b]
  let fml := (arrowAt (0 : Fin 3) 1 2).and (UltrapowerSentence.oneToOneAt 0 1 2)
  have hinj : realize GroundMem fml r := by
    exact ⟨(realize_arrowAt C M 0 1 2 r).2 hf,(realize_graphInjectiveAt M 0 1 2 r).2 hi⟩
  have himg : realize (GroundMem (C:=T)) fml (e ∘ r) := (mathlib_embedding_fullAgreement e fml r).2 hinj
  have hF : GraphFunction (e f).val (e k).val (e b).val :=
    (realize_arrowAt T M' 0 1 2 (e ∘ r)).1 himg.1
  have hI : ∀ a c y : N, a.val ∈ (e k).val → c.val ∈ (e k).val → y.val ∈ (e b).val →
      (ZFSet.pair a.val y.val ∈ (e f).val ∧ ZFSet.pair c.val y.val ∈ (e f).val) → a=c := by
    intro a c y ha hc hy hp
    exact (realize_graphInjectiveAt M' 0 1 2 (e ∘ r)).1 himg.2 a ha c hc y hy hp
  have hmk := (literalCritical_moves_up hN k hk e h).2
  obtain ⟨y,hy,hpy⟩ := hF.total k.val hmk
  have hyb : y ∈ b.val := h.1 b hb ▸ hy
  let y' : GroundType C := ⟨y,C.transitive hyb b.property⟩
  have hyfix : (e y').val=y := h.1 y' (hk.isTransitive.mem_trans hyb hb)
  let s : Fin 3 → GroundType C := ![f,k,y']
  have htarget : realize (GroundMem (C:=T)) (hitAt (0 : Fin 3) 1 2) (e ∘ s) :=
    (realize_hitAt M' 0 1 2 (e ∘ s)).2
      ⟨⟨k.val,hN hmk (e k).property⟩,hmk,hyfix.symm ▸ hpy⟩
  obtain ⟨a,ha,hpa⟩ := (realize_hitAt M 0 1 2 s).1
    ((mathlib_embedding_fullAgreement e (hitAt (0 : Fin 3) 1 2) s).1 htarget)
  let t : Fin 3 → GroundType C := ![f,a,y']
  have hepa := (realize_pairMemAt T M' 0 1 2 (e ∘ t)).1
    ((mathlib_embedding_fullAgreement e (pairMemAt (0 : Fin 3) 1 2) t).2
      ((realize_pairMemAt C M 0 1 2 t).2 hpa))
  have hafix := h.1 a ha
  have ham : (e a).val ∈ (e k).val := by
    rw [hafix]
    exact (literalCritical_moves_up hN k hk e h).1.isTransitive.mem_trans ha hmk
  have hyp : ZFSet.pair (e a).val y ∈ (e f).val := by
    change ZFSet.pair (e a).val (e y').val ∈ (e f).val at hepa
    rwa [hyfix] at hepa
  have he := hI (e a) ⟨k.val,hN hmk (e k).property⟩ ⟨y,hN hy (e b).property⟩
    ham hmk hy ⟨hyp,hpy⟩
  have hEq : a.val=k.val := hafix.symm.trans (congrArg Subtype.val he)
  exact ZFSet.mem_irrefl _ (hEq ▸ ha)

/-- A least actual moved ordinal cannot be 0, a finite successor, or ω.
Each case has an exact pure membership definition. -/
theorem omega_below_critical {N : Set ZFSet.{u}} (hN : TransitivePart N)
    (M : GroundModelZF C) (k ω : GroundType C) (hk : k.val.IsOrdinal)
    (hω : ω.val=ωSet) (e : C.ground ↪ₑ[memLanguage] N) (h : LiteralCritical k e) :
    ω.val∈k.val := by
  let T := targetCarrier (P:=P) N hN
  let M' := modelTarget hN M e
  have hor : ω.val.IsOrdinal := hω.symm ▸ ZFSet.isOrdinal_toZFSet _
  have hw : (e ω).val=ω.val := by
    have hp := (realize_omegaAt C M 0 (fun _ : Fin 1 => ω)).2 hω
    exact ((realize_omegaAt T M' 0 (fun _ : Fin 1 => e ω)).1
      ((mathlib_embedding_fullAgreement e (omegaAt (0 : Fin 1)) (fun _ : Fin 1 => ω)).2 hp)).trans hω.symm
  rcases ZFSet.IsOrdinal.mem_trichotomous hor hk with hl|heq|hh
  · exact hl
  · have he : ω=k := Subtype.ext heq
    subst ω
    exact (h.2 hw).elim
  · obtain ⟨n,hn⟩ := (mem_ωSet k.val).1 (hω ▸ hh)
    cases n with
    | zero =>
      have hz : k.val=∅ := hn.trans GroundOrbit.natSet_zero
      have hp := (realize_emptyAt C 0 (fun _ : Fin 1 => k)).2 hz
      have he := (realize_emptyAt T 0 (fun _ : Fin 1 => e k)).1
        ((mathlib_embedding_fullAgreement e (emptyAt (0 : Fin 1)) (fun _ : Fin 1 => k)).2 hp)
      exact (h.2 (he.trans hz.symm)).elim
    | succ n =>
      have hs : k.val=insert (natSet n) (natSet n) := hn.trans (GroundOrbit.natSet_succ n)
      have hnmem : natSet n ∈ k.val := hs.symm ▸ ZFSet.mem_insert_iff.2 (.inl rfl)
      let a : GroundType C := ⟨natSet n,C.transitive hnmem k.property⟩
      have ha := h.1 a hnmem
      let v : Fin 2 → GroundType C := ![a,k]
      have hp := (realize_succAt C 0 1 v).2 hs
      have he := (realize_succAt T 0 1 (e ∘ v)).1
        ((mathlib_embedding_fullAgreement e (succAt (0 : Fin 2) 1) v).2 hp)
      change (e k).val=insert (e a).val (e a).val at he
      rw [ha] at he
      exact (h.2 (he.trans hs.symm)).elim

theorem uncountableCardinal_of_literalCritical {N : Set ZFSet.{u}} (hN : TransitivePart N)
    (M : GroundModelZF C) (k ω : GroundType C) (hk : k.val.IsOrdinal)
    (hω : ω.val=ωSet) (e : C.ground ↪ₑ[memLanguage] N) (h : LiteralCritical k e) :
    UncountableCardinal C k ω :=
  ⟨hk,omega_below_critical hN M k ω hk hω e h,
    fun b hb => no_admitted_injection_below_critical hN M k b hk hb e h⟩

#print axioms literalCritical_moves_up
#print axioms no_admitted_injection_below_critical
#print axioms uncountableCardinal_of_literalCritical
end KYGroundModel.PriorPureGlobal

