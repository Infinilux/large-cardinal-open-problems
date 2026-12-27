
import KYFinalRankNoClosure

/-! Turn the high-coordinate name-gluing equality into elementary
preservation of actual Kuratowski graph values. -/
namespace KYFinalRank

open FirstOrder
open scoped FirstOrder

universe u

/-- Two graph codes share a value at every coordinate on the indicated
membership tail. Well-definedness of their values is stated separately. -/
def AgreeTail (f g A b : ZFSet.{u}) : Prop :=
  ∀ i ∈ A, b∈i ∨ b=i →
    ∃ y, ZFSet.pair i y ∈ f ∧ ZFSet.pair i y ∈ g

theorem actual_tail {X : Set ZFSet.{u}} {α : Type*} (hX : TransitivePart X)
    (f g A b : Term α) (v : α → X) :
    (KYTailTransfer.tailFormula memRel f g A b).Realize v ↔
      AgreeTail (f.realize v).val (g.realize v).val (A.realize v).val (b.realize v).val := by
  rw [KYTailTransfer.realize_tailFormula]
  change (∀ i : X, i.val ∈ (A.realize v).val ∧
    ((b.realize v).val ∈ i.val ∨ b.realize v=i) →
      ∃ y : X, KYTailTransfer.GraphValue PartMem (f.realize v) i y ∧
        KYTailTransfer.GraphValue PartMem (g.realize v) i y) ↔ _
  simp only [part_graphValue_iff hX]
  constructor
  · intro h i hi hb
    let x : X := ⟨i,hX hi (A.realize v).property⟩
    have hbx : (b.realize v).val ∈ x.val ∨ b.realize v=x := hb.imp id Subtype.ext
    obtain ⟨y,hf,hg⟩ := h x ⟨hi,hbx⟩
    exact ⟨y.val,hf,hg⟩
  · rintro h i ⟨hi,hb⟩
    obtain ⟨y,hf,hg⟩ := h i.val hi (hb.imp id (congrArg Subtype.val))
    have hy := (pairCoordinates_mem hX (f.realize v).property hf).2
    exact ⟨⟨y,hy⟩,hf,hg⟩

theorem elementary_actual_tail {X N : Set ZFSet.{u}}
    (hX : TransitivePart X) (hN : TransitivePart N)
    (e : X ↪ₑ[memLanguage] N) (f g A b : X)
    (old : AgreeTail f.val g.val A.val b.val) :
    AgreeTail (e f).val (e g).val (e A).val (e b).val := by
  let v : Fin 4 → X := ![f,g,A,b]
  let tf : Term (Fin 4) := .var 0
  let tg : Term (Fin 4) := .var 1
  let ta : Term (Fin 4) := .var 2
  let tb : Term (Fin 4) := .var 3
  have h := (actual_tail hX tf tg ta tb v).mpr old
  exact (actual_tail hN tf tg ta tb (e ∘ v)).mp ((e.map_formula _ v).2 h)

/-- A support bound β<κ fixed by the embedding may depend on the
translated name. For a high coordinate η≥κ, equality follows for
the two specified actual values, not merely for auxiliary codes. -/
theorem actual_high_values_eq {κ β ζ : Ordinal.{u}} {W N : Set ZFSet.{u}}
    (hW : TransitivePart W) (hN : TransitivePart N)
    (e : rankPart W κ ↪ₑ[memLanguage] N)
    (f g A b : rankPart W κ) (η : N)
    (hβ : β < κ) (hζ : κ ≤ ζ)
    (hb : b.val = β.toZFSet) (hηOrd : η.val = ζ.toZFSet)
    (hfixed : (e b).val = b.val)
    (hη : η.val ∈ (e A).val)
    (hFunF : Functional f.val) (hFunG : Functional g.val)
    (hTail : AgreeTail f.val g.val A.val b.val)
    (vg vf : ZFSet.{u}) (hvg : ZFSet.pair η.val vg ∈ (e g).val)
    (hvf : ZFSet.pair η.val vf ∈ (e f).val) :
    vg=vf := by
  have hX := rankPart_trans (κ := κ) hW
  have hT := elementary_actual_tail hX hN e f g A b hTail
  have hlt : (e b).val ∈ η.val := by
    rw [hfixed,hb,hηOrd,Ordinal.toZFSet_mem_toZFSet_iff]
    exact hβ.trans_le hζ
  obtain ⟨y,hyf,hyg⟩ := hT η.val hη (Or.inl hlt)
  exact (elementary_functional hX hN e g hFunG _ _ _ hvg hyg).trans
    (elementary_functional hX hN e f hFunF _ _ _ hyf hvf)

/-- Express unboundedness in a limit rank/ordinal parameter using only
membership and equality. -/
def UnboundedIn (A K : ZFSet.{u}) : Prop :=
  ∀ ξ ∈ K, ∃ η ∈ A, ξ ∈ η ∨ ξ=η

noncomputable def cofinalFormula {α : Type*} (A K : Term α) : Formula α :=
  KYTailTransfer.bindTail (memRel.formula₂ bv (sh K))
    (ex1 ((memRel.formula₂ bv (sh (sh A))) ⊓
      ((memRel.formula₂ (sh bv) bv) ⊔ ((sh bv).equal bv))))

theorem actual_cofinal {X : Set ZFSet.{u}} {α : Type*} (hX : TransitivePart X)
    (A K : Term α) (v : α → X) :
    (cofinalFormula A K).Realize v ↔ UnboundedIn (A.realize v).val (K.realize v).val := by
  simp only [cofinalFormula,KYTailTransfer.realize_bindTail,sat_ex1,realiza_mem,
    Language.Formula.realize_inf,Language.Formula.realize_sup,Language.Formula.realize_equal,
    sh,bv,Language.Term.realize_var,Language.Term.realize_relabel,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,UnboundedIn]
  constructor
  · intro h ξ hξ
    obtain ⟨η,hη,hle⟩ := h ⟨ξ,hX hξ (K.realize v).property⟩ hξ
    exact ⟨η.val,hη,hle.imp id (congrArg Subtype.val)⟩
  · intro h ξ hξ
    obtain ⟨η,hη,hle⟩ := h ξ.val hξ
    exact ⟨⟨η,hX hη (A.realize v).property⟩,hη,hle.imp id Subtype.ext⟩

theorem extract_high_coordinate {X N : Set ZFSet.{u}}
    (hX : TransitivePart X) (hN : TransitivePart N)
    (e : X ↪ₑ[memLanguage] N) (A K : X) (hOld : UnboundedIn A.val K.val)
    (κ : Ordinal.{u}) (hκ : κ.toZFSet ∈ (e K).val) :
    ∃ η : N, η.val ∈ (e A).val ∧ (κ.toZFSet ∈ η.val ∨ κ.toZFSet=η.val) := by
  let v : Fin 2 → X := ![A,K]
  let a : Term (Fin 2) := .var 0
  let k : Term (Fin 2) := .var 1
  have h := (actual_cofinal hX a k v).mpr hOld
  have hNew : UnboundedIn (e A).val (e K).val :=
    (actual_cofinal hN a k (e ∘ v)).mp ((e.map_formula _ v).2 h)
  obtain ⟨η,hη,hb⟩ := hNew κ.toZFSet hκ
  exact ⟨⟨η,hN hη (e A).property⟩,hη,hb⟩

#print axioms KYFinalRank.actual_high_values_eq
#print axioms KYFinalRank.extract_high_coordinate
end KYFinalRank

