import KYGroundBucketEnumeration
import KYActualSourceNegative
import KYActualLiftCore

/-! Literal ground ordinal labels and the reverse finite-formula
translation for the exact Q4.1 endpoint. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Cardinal Ordinal Filter Set
open KYGroundModel KYGroundModel.GroundDischarge
open KYGroundModel.GroundBucketEnumeration
open KaragilaYuan.GroundUltrapower GroundConditions GroundRows
open KaragilaYuan.InternalLos KYFinalRank
open scoped FirstOrder Classical

universe u

/-- Well-order each actual source ground set by its actual small
initial ordinal, with the whole labelling graph in that same ground. -/
theorem actualSource_ordinalLabels {κ : Cardinal.{u}} :
    GroundOrdinalLabellings (actualSource (κ := κ)).codeGround := by
  intro B
  let E := (B.val : Set ZFSet.{u})
  let _ : Small.{u} E := ZFSet.small_coe B.val
  let S := Shrink.{u} E
  let δ : Ordinal.{u} := (Cardinal.mk S).ord
  have hcard : Cardinal.mk S = Cardinal.mk δ.ToType :=
    ((Cardinal.mk_toType δ).trans (Cardinal.card_ord (Cardinal.mk S))).symm
  let e : E ≃ δ.ToType := (equivShrink.{u} E).trans (Cardinal.eq.mp hcard).some
  let label (b : E) : ZFSet.{u} := (e b).toOrd.val.toZFSet
  have linj : Function.Injective label := fun x y h =>
    e.injective (Ordinal.ToType.mk.symm.injective (Subtype.ext (Ordinal.toZFSet_injective h)))
  let G := ZFSet.range fun b : E => ZFSet.pair b.val (label b)
  have graph_iff (b a : ZFSet.{u}) : ZFSet.pair b a ∈ G ↔ ∃ x : E, x.val = b ∧ label x = a := by
    rw [show G = ZFSet.range (fun b : E => ZFSet.pair b.val (label b)) from rfl,ZFSet.mem_range]
    exact exists_congr (fun x => ZFSet.pair_inj)
  refine ⟨{ order := ⟨δ.toZFSet,Set.mem_univ _⟩
            ordinal := ZFSet.isOrdinal_toZFSet δ
            graph := ⟨G,Set.mem_univ _⟩
            total := ?_, rightUnique := ?_, leftUnique := ?_, into := ?_ }⟩
  · intro b hb
    let x : E := ⟨b.val,hb⟩
    exact ⟨⟨label x,Set.mem_univ _⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr (e x).toOrd.property,
      (graph_iff _ _).mpr ⟨x,rfl,rfl⟩⟩
  · intro b a a' h h'
    obtain ⟨x,hx,ha⟩ := (graph_iff _ _).mp h
    obtain ⟨y,hy,ha'⟩ := (graph_iff _ _).mp h'
    have he : x = y := Subtype.ext (hx.trans hy.symm)
    exact Subtype.ext (ha.symm.trans ((congrArg label he).trans ha'))
  · intro b b' a h h'
    obtain ⟨x,hx,ha⟩ := (graph_iff _ _).mp h
    obtain ⟨y,hy,ha'⟩ := (graph_iff _ _).mp h'
    have he := linj (ha.trans ha'.symm)
    exact Subtype.ext (hx.symm.trans ((congrArg Subtype.val he).trans hy))
  · intro b a h
    obtain ⟨x,_,ha⟩ := (graph_iff _ _).mp h
    exact ha ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (e x).toOrd.property

theorem actualSource_supportIndex {κ : Cardinal.{u}} (n : ℕ) :
    ((actualSource (κ := κ)).context.supports.indexCode n).val = KYFinalRank.natSet n := rfl

/-- Map finite internal parameter slots into Mathlib's free slots and
append-bound convention, inserting new bound variables at the left of
the original slot list. -/
private def reverseSlots {a n m : ℕ} (k : Fin m → Fin a ⊕ Fin n) :
    Fin (m + 1) → Fin a ⊕ Fin (n + 1) :=
  Fin.cases (Sum.inr (Fin.last n)) (Sum.map id Fin.castSucc ∘ k)

private def mathlibFormula {a : ℕ} :
    ∀ {m n : ℕ}, Formula m → (Fin m → Fin a ⊕ Fin n) → memLanguage.BoundedFormula (Fin a) n
  | _, _, .eq i j, k => .equal (.var (k i)) (.var (k j))
  | _, _, .mem i j, k => .rel memRel ![.var (k i), .var (k j)]
  | _, _, .not φ, k => (mathlibFormula φ k).not
  | _, _, .and φ ψ, k => mathlibFormula φ k ⊓ mathlibFormula ψ k
  | _, _, .ex φ, k => (mathlibFormula φ (reverseSlots k)).ex

private theorem slot_compatible {X : Type*} {a n m : ℕ}
    (k : Fin m → Fin a ⊕ Fin n) (f : Fin a → X) (g : Fin n → X) (x : X) :
    Sum.elim f (Fin.snoc g x) ∘ reverseSlots k = extend x (Sum.elim f g ∘ k) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [reverseSlots,extend]
  · simp only [Function.comp_apply,reverseSlots,Fin.cases_succ,extend,Fin.cases_succ]
    cases h : k j with
    | inl a => rfl
    | inr b => simp

private theorem mathlibFormula_realize {X : Set ZFSet.{u}} {a m n : ℕ}
    (φ : Formula m) (k : Fin m → Fin a ⊕ Fin n) (f : Fin a → X) (g : Fin n → X) :
    (mathlibFormula φ k).Realize f g ↔ realize PartMem φ (Sum.elim f g ∘ k) := by
  induction φ generalizing n with
  | eq i j => rfl
  | mem i j => rfl
  | not φ ih => exact (FirstOrder.Language.BoundedFormula.realize_not).trans (not_congr (ih k g))
  | and φ ψ ihφ ihψ =>
    exact (FirstOrder.Language.BoundedFormula.realize_inf).trans ((ihφ k g).and (ihψ k g))
  | ex φ ih =>
    rw [mathlibFormula,FirstOrder.Language.BoundedFormula.realize_ex]
    apply exists_congr
    intro x
    rw [ih (reverseSlots k) (Fin.snoc g x),slot_compatible]

/-- A bona fide Mathlib embedding gives all graph comparisons in the
de Bruijn language needed for the literal no-closed-target theorem. -/
theorem mathlib_embedding_fullAgreement {X Y : Set ZFSet.{u}}
    (e : X ↪ₑ[memLanguage] Y) {n : ℕ} (φ : Formula n) (xs : Fin n → X) :
    realize PartMem φ (e ∘ xs) ↔ realize PartMem φ xs := by
  let k : Fin n → Fin n ⊕ Fin 0 := Sum.inl
  let ψ : memLanguage.Formula (Fin n) := mathlibFormula φ k
  refine (mathlibFormula_realize φ k (e ∘ xs) default).symm.trans ?_
  exact (e.map_formula ψ xs).trans (mathlibFormula_realize φ k xs default)

theorem mathlib_exactGraph_elementary {X Y : Set ZFSet.{u}} (e : X ↪ₑ[memLanguage] Y)
    (G : ZFSet.{u}) (hG : ∀ z, z ∈ G ↔ ∃ x : X, z = ZFSet.pair x.val (e x).val) :
    ElementarySetGraph X Y G where
  entries := by
    intro z hz
    obtain ⟨x,hx⟩ := (hG z).mp hz
    exact ⟨x,e x,hx⟩
  total x := ⟨e x,(hG _).mpr ⟨x,rfl⟩⟩
  single := by
    intro x y v hy hv
    obtain ⟨a,ha⟩ := (hG _).mp hy
    obtain ⟨b,hb⟩ := (hG _).mp hv
    obtain ⟨hxa,hya⟩ := ZFSet.pair_inj.mp ha
    obtain ⟨hxb,hvb⟩ := ZFSet.pair_inj.mp hb
    have he : a = b := Subtype.ext (hxa.symm.trans hxb)
    exact Subtype.ext (hya.trans ((congrArg (fun z => (e z).val) he).trans hvb.symm))
  elementary := by
    intro n φ xs ys h
    have he : ys = e ∘ xs := by
      funext i
      obtain ⟨x,hx⟩ := (hG _).mp (h i)
      obtain ⟨hi,hy⟩ := ZFSet.pair_inj.mp hx
      have he' : x = xs i := Subtype.ext hi.symm
      exact Subtype.ext (hy.trans (congrArg (fun z => (e z).val) he'))
    rw [he]
    exact mathlib_embedding_fullAgreement e φ xs

#print axioms actualSource_ordinalLabels
#print axioms mathlib_exactGraph_elementary
end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
