
import KYConcreteRankNoClosure

/-! Read the high-coordinate premise of §5 from the actual critical
ordinal, using only bounded membership formulas in transitive carriers. -/
namespace KYFinalRank
open FirstOrder
open scoped FirstOrder
universe u

noncomputable def transitiveFormula {α : Type*} (t : Term α) : Formula α :=
  all1 (KYTailTransfer.bindTail
    ((memRel.formula₂ bv (sh bv)) ⊓ (memRel.formula₂ (sh bv) (sh (sh t))))
    (memRel.formula₂ bv (sh (sh t))))

noncomputable def trichotFormula {α : Type*} (t : Term α) : Formula α :=
  all1 (KYTailTransfer.bindTail
    ((memRel.formula₂ bv (sh (sh t))) ⊓ (memRel.formula₂ (sh bv) (sh (sh t))))
    (((memRel.formula₂ bv (sh bv)) ⊔ (bv.equal (sh bv))) ⊔
      (memRel.formula₂ (sh bv) bv)))

noncomputable def ordinalFormula {α : Type*} (t : Term α) : Formula α :=
  transitiveFormula t ⊓ trichotFormula t

theorem actual_ordinal {X : Set ZFSet.{u}} {α : Type*} (hX : TransitivePart X)
    (t : Term α) (v : α → X) :
    (ordinalFormula t).Realize v ↔ (t.realize v).val.IsOrdinal := by
  simp only [ordinalFormula,transitiveFormula,trichotFormula,
    KYTailTransfer.realize_bindTail,sat_all1,
    Language.Formula.realize_inf,Language.Formula.realize_sup,Language.Formula.realize_equal,
    realiza_mem,sh,bv,Language.Term.realize_var,Language.Term.realize_relabel,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨ht,hr⟩
    apply ZFSet.isOrdinal_iff_trichotomous.mpr
    refine ⟨ZFSet.isTransitive_iff_mem_trans.mpr ?_,Std.trichotomous_of_rel_or_eq_or_rel_swap ?_⟩
    · intro a b hab hb
      have hbX := hX hb (t.realize v).property
      exact ht ⟨b,hbX⟩ ⟨a,hX hab hbX⟩ ⟨hab,hb⟩
    · rintro ⟨a,ha⟩ ⟨b,hb⟩
      rcases hr ⟨b,hX hb (t.realize v).property⟩ ⟨a,hX ha (t.realize v).property⟩ ⟨ha,hb⟩
        with (hab|he)|hba
      · exact Or.inl hab
      · exact Or.inr (Or.inl (Subtype.ext (congrArg (fun z : X => z.val) he)))
      · exact Or.inr (Or.inr hba)
  · intro h
    refine ⟨?_,?_⟩
    · exact fun _ _ ⟨hab,hb⟩ => h.isTransitive.mem_trans hab hb
    · rintro b a ⟨ha,hb⟩
      rcases ZFSet.IsOrdinal.mem_trichotomous (h.mem ha) (h.mem hb) with hab|he|hba
      · exact Or.inl (Or.inl hab)
      · exact Or.inl (Or.inr (Subtype.ext he))
      · exact Or.inr hba

noncomputable def subsetFormula {α : Type*} (a b : Term α) : Formula α :=
  KYTailTransfer.bindTail (memRel.formula₂ bv (sh a)) (memRel.formula₂ bv (sh b))

theorem actual_subset {X : Set ZFSet.{u}} {α : Type*} (hX : TransitivePart X)
    (a b : Term α) (v : α → X) :
    (subsetFormula a b).Realize v ↔ (a.realize v).val ⊆ (b.realize v).val := by
  simp only [subsetFormula,KYTailTransfer.realize_bindTail,
    realiza_mem,sh,bv,Language.Term.realize_var,Language.Term.realize_relabel,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,ZFSet.subset_def]
  exact ⟨fun h x hx => h ⟨x,hX hx (a.realize v).property⟩ hx,fun h x hx => h hx⟩

theorem elementary_actual_ordinal {X N : Set ZFSet.{u}}
    (hX : TransitivePart X) (hN : TransitivePart N) (e : X ↪ₑ[memLanguage] N) (k : X)
    (hk : k.val.IsOrdinal) : (e k).val.IsOrdinal := by
  let v : Unit → X := fun _ => k
  let t : Term Unit := .var ()
  exact (actual_ordinal hN t (e ∘ v)).mp ((e.map_formula _ v).2 ((actual_ordinal hX t v).mpr hk))

theorem elementary_actual_subset {X N : Set ZFSet.{u}}
    (hX : TransitivePart X) (hN : TransitivePart N) (e : X ↪ₑ[memLanguage] N) (a b : X)
    (h : a.val ⊆ b.val) : (e a).val ⊆ (e b).val := by
  let v : Fin 2 → X := ![a,b]
  let ta : Term (Fin 2) := .var 0
  let tb : Term (Fin 2) := .var 1
  exact (actual_subset hN ta tb (e ∘ v)).mp
    ((e.map_formula _ v).2 ((actual_subset hX ta tb v).mpr h))

theorem elementary_actual_mem {X N : Set ZFSet.{u}} (e : X ↪ₑ[memLanguage] N)
    (a b : X) (hm : a.val∈b.val) : (e a).val∈(e b).val := by
  let v : Fin 2 → X := ![a,b]
  let ta : Term (Fin 2) := .var 0
  let tb : Term (Fin 2) := .var 1
  exact (realiza_mem ta tb (e ∘ v)).mp ((e.map_formula _ v).2 ((realiza_mem ta tb v).mpr hm))

/-- No independent high-coordinate existence assumption is needed.
The lower ordinals are fixed, the critical ordinal κ moves, and the
actual source coordinate set is an unbounded subset of κ. -/
theorem high_coordinate_from_critical {W N : Set ZFSet.{u}} {κ : Ordinal.{u}}
    (hW : TransitivePart W) (hN : TransitivePart N)
    (e : rankPart W κ ↪ₑ[memLanguage] N)
    (A K : rankPart W κ) (hK : K.val=κ.toZFSet) (hMove : (e K).val≠K.val)
    (hFix : ∀ (b : rankPart W κ) (β : Ordinal.{u}), β<κ → b.val=β.toZFSet → (e b).val=b.val)
    (hSub : A.val⊆K.val) (hUnbounded : UnboundedIn A.val K.val) :
    ∃ (ζ : Ordinal.{u}) (η : N), η.val ∈ (e A).val ∧ η.val=ζ.toZFSet ∧ κ≤ζ := by
  have hX := rankPart_trans (κ := κ) hW
  have hKO : K.val.IsOrdinal := hK.symm ▸ ZFSet.isOrdinal_toZFSet κ
  have hEK := elementary_actual_ordinal hX hN e K hKO
  have hIncl : K.val⊆(e K).val := by
    intro x hx
    obtain ⟨β,hβ,hVal⟩ := Ordinal.mem_toZFSet_iff.mp (hK ▸ hx)
    let b : rankPart W κ := ⟨x,hX hx K.property⟩
    have hm := elementary_actual_mem e b K hx
    rw [hFix b β hβ hVal.symm] at hm
    exact hm
  have hCritical := ((ZFSet.IsOrdinal.subset_iff_eq_or_mem hKO hEK).mp hIncl).resolve_left hMove.symm
  obtain ⟨η,hη,hup⟩ := extract_high_coordinate hX hN e A K hUnbounded κ (hK ▸ hCritical)
  have hηord := hEK.mem ((elementary_actual_subset hX hN e A K hSub) hη)
  refine ⟨η.val.rank,η,hη,hηord.toZFSet_rank_eq.symm,?_⟩
  rcases hup with hlt|he
  · apply le_of_lt
    exact Ordinal.toZFSet_mem_toZFSet_iff.mp (hηord.toZFSet_rank_eq.symm ▸ hlt)
  · exact (Ordinal.toZFSet_injective (he.trans hηord.toZFSet_rank_eq.symm)).le

#print axioms KYFinalRank.high_coordinate_from_critical
end KYFinalRank

