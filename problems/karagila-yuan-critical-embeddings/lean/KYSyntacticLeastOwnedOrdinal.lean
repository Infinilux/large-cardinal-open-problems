import KYSyntacticRankedCollection

/-! An internally defined inhabited class of ordinals has a least
member; only local truth and the ordinal-valuedness are needed. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel ZFSyntax
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

include M in
theorem unique_least_owned_ordinal {test : A → Prop} (code : Def R test)
    (hord : ∀ r, test r → CodedOrdinal R r) (h : ∃ r, test r) :
    ∃! r, test r ∧ ∀ s, R s r → ¬ test s := by
  obtain ⟨r,hr⟩ := h
  let c := sep R M r code
  have read (s : A) : R s c ↔ R s r ∧ test s := mem_sep R M r code s
  have ex : ∃ s, test s ∧ ∀ t, R t s → ¬ test t := by
    by_cases h : ∃ s, R s c
    · obtain ⟨s,hs,hmin⟩ := (Axioms.realize_axFoundation R).1 (M _ .foundation) c h
      have hs' := (read s).1 hs
      refine ⟨s,hs'.2,?_⟩
      intro t ht ht'
      exact hmin t ht ((read t).2 ⟨(hord r hr).1 t s ht hs'.1,ht'⟩)
    · exact ⟨r,hr,fun s hs ht => h ⟨s,(read s).2 ⟨hs,ht⟩⟩⟩
  obtain ⟨s,hs,hn⟩ := ex
  refine ⟨s,⟨hs,hn⟩,?_⟩
  rintro t ⟨ht,hno⟩
  rcases CodedOrdinal.compare R M (hord t ht) (hord s hs) with e|e|e
  · exact e
  · exact False.elim (hn t e ht)
  · exact False.elim (hno s e hs)

#print axioms unique_least_owned_ordinal
end KaragilaYuan.SyntacticForcingModel.InternalZF
