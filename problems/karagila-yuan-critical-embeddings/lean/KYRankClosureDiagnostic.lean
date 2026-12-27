import KYTarskiElementarity

/-! Literal countable closure of the whole set-sized rank target is
stronger than closure of the class ultrapower around it. In fact the
literal set-target closure already fails for a simple rank reason.
This theorem does not refute class-target closure. -/

namespace KYGroundModel.RankClosureDiagnostic

open GroundDischarge GroundHS TarskiAssignment TarskiCorrelation
  TarskiSyntax TarskiElementarity CriticalSentenceParts KaragilaYuan.InternalLos
universe u
noncomputable section
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def terminalFormula : Formula 1 := .not (.ex (.mem 1 0))

theorem realize_terminalFormula (D : GroundType C) (a : Value C D) :
    realize (OnDomain C) terminalFormula (fun _ => a) ↔
      ∀ x : Value C D, a.val.val∉x.val.val := by
  simp only [terminalFormula,realize,OnDomain,not_exists]
  rfl

include M in
/-- Any maximal-in-membership parameter transfers this obstruction.
Ordinary graph coding alone makes the constant ω-sequence raise rank;
this has nothing to do with symmetric forcing or choice. -/
theorem no_literal_countable_closure {D N g : GroundType C}
    (h : IsElementaryGraph C D N g) (ht : N.val.IsTransitive)
    (a : Value C D) (ha : ∀ x : Value C D, a.val.val∉x.val.val) :
    ¬ ∀ f : GroundType C, GraphFunction f.val Ordinal.omega0.{u}.toZFSet N.val → f.val∈N.val := by
  intro hcl
  obtain ⟨_,e,_,he⟩ := h
  have hmax : ∀ y : Value C N, (e a).val.val∉y.val.val :=
    (realize_terminalFormula C N (e a)).mp ((he terminalFormula (fun _ => a)).mp
      ((realize_terminalFormula C D a).mpr ha))
  obtain ⟨E,hE⟩ := exists_pool C M (omegaObj C M) N
  let f := constant C M hE (e a)
  have hf := hcl f.val ((hE f.val).mp f.property)
  have hpair : ZFSet.pair (naturalCode.{u} 0) (e a).val.val∈f.val.val := by
    rw [get_iff_pair C M hE f 0 (e a).val,get_constant C M hE (e a) 0]
  have hq := ht _ hf hpair
  have hset : ({naturalCode.{u} 0,(e a).val.val} : ZFSet.{u})∈N.val :=
    ht _ hq (ZFSet.mem_pair.mpr (.inr rfl))
  let y : Value C N := ⟨⟨_,C.transitive hset N.property⟩,hset⟩
  exact hmax y (ZFSet.mem_pair.mpr (.inr rfl))

include M in
theorem no_literal_closed_rank_target {κ D N g : GroundType C}
    (h : IsElementaryGraph C D N g) (ht : N.val.IsTransitive)
    (hr : ∀ x : GroundType C, x.val∈D.val ↔ x.val.rank≤κ.val.rank) :
    ¬ ∀ f : GroundType C, GraphFunction f.val Ordinal.omega0.{u}.toZFSet N.val → f.val∈N.val :=
  no_literal_countable_closure C M h ht (⟨κ,(hr κ).mpr le_rfl⟩ : Value C D) (fun x hκ =>
    not_lt_of_ge ((hr x.val).mp x.property) (ZFSet.rank_lt_of_mem hκ))

#print axioms KYGroundModel.RankClosureDiagnostic.no_literal_closed_rank_target

end
end KYGroundModel.RankClosureDiagnostic
