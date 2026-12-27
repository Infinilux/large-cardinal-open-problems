import KYFinalRankNoClosure

/-! Actual local-row closure is the correct bridge to a globally
countably closed target. Its witnesses have rank bounded by the row,
not a globally unrestricted closure demand on a rank segment. -/

namespace KYFinalRank
open FirstOrder
open scoped FirstOrder Classical
universe u

theorem kuratowski_rank_mono_right {i a b : ZFSet.{u}}
    (h : a.rank≤b.rank) : (ZFSet.pair i a).rank≤(ZFSet.pair i b).rank := by
  unfold ZFSet.pair
  simp only [ZFSet.rank_pair,ZFSet.rank_singleton]
  exact max_le_max le_rfl (Order.succ_le_succ (max_le_max le_rfl (Order.succ_le_succ h)))

/-- A choice graph cannot have higher rank than the family graph it
chooses from, without any choice assumption or limit-cutoff premise. -/
theorem choiceGraph_rank_le_family {d w : ZFSet.{u}}
    (h : KYRankGraph.ChoiceFor d w) : w.rank≤d.rank := by
  apply ZFSet.rank_le_iff.mpr
  intro p hp
  obtain ⟨i,a,b,hd,hba,rfl⟩ := h.1 p hp
  exact (kuratowski_rank_mono_right (ZFSet.rank_lt_of_mem hba).le).trans_lt
    (ZFSet.rank_lt_of_mem hd)

theorem row_rank_lt_global {F η d : ZFSet.{u}} (hd : ZFSet.pair η d∈F) : d.rank<F.rank :=
  (KYRankGraph.coordinates_rank_lt_of_pair (ZFSet.rank_lt_of_mem hd)).2

/-- This formulation exactly exposes the sole closure invocation in
the genuine row obstruction. It only asks for choice graphs of local
families already present in the rank target. -/
def RelativeRowClosed (W N : Set ZFSet.{u}) : Prop :=
  ∀ {d w : ZFSet.{u}} {f : ℕ → ZFSet.{u}},
    d∈N → RowsOn ωSet d → w∈W → SeqGraph w f → (∀ n, f n∈N) →
      Chooses d f → w∈N

theorem relativeRowClosed_of_rankPart {W M : Set ZFSet.{u}} {θ : Ordinal.{u}}
    (hM : RelativeCountablyClosed W M) : RelativeRowClosed W (rankPart M θ) := by
  intro d w f hd hr hw hs hf hc
  have hmem := hM hw hs (fun n => (hf n).1)
  exact ⟨hmem,(choiceGraph_rank_le_family (sequence_is_actual_choice hr hs hc)).trans hd.2⟩

theorem glued_choice_rank_lt {F η d w : ZFSet.{u}} {θ : Ordinal.{u}} {f : ℕ → ZFSet.{u}}
    (hF : F.rank≤θ) (hd : ZFSet.pair η d∈F)
    (hr : RowsOn ωSet d) (hs : SeqGraph w f) (hc : Chooses d f) : w.rank<θ :=
  (choiceGraph_rank_le_family (sequence_is_actual_choice hr hs hc)).trans_lt
    ((row_rank_lt_global hd).trans_le hF)

theorem not_rowClosed_of_rank_elementary {κ : Ordinal.{u}} {W N : Set ZFSet.{u}}
    (hW : TransitivePart W) (hN : TransitivePart N)
    (e : rankPart W κ ↪ₑ[memLanguage] N)
    (A C I : rankPart W κ)
    (hOldOmega : I.val = ωSet) (hFixedOmega : (e I).val = I.val)
    (hC : Functional C.val)
    (hOld : ∀ i ∈ A.val, ∃ d, ZFSet.pair i d ∈ C.val ∧ RowsOn ωSet d ∧
      ¬ ∃ g ∈ W, KYRankGraph.ChoiceFor d g)
    (η : N) (hη : η.val ∈ (e A).val)
    (d w : ZFSet.{u}) (hD : ZFSet.pair η.val d ∈ (e C).val)
    (hw : w ∈ W) (f : ℕ → ZFSet.{u}) (hSeq : SeqGraph w f) (hChoose : Chooses d f) :
    ¬ RelativeRowClosed W N := by
  have hR := rankPart_trans (κ := κ) hW
  have hOld' : ∀ i ∈ A.val, ∃ d, ZFSet.pair i d ∈ C.val ∧ RowsOn I.val d ∧
      ¬ ∃ g ∈ rankPart W κ, KYRankGraph.ChoiceFor d g := by
    intro i hi
    obtain ⟨d,hd,hr,hn⟩ := hOld i hi
    exact ⟨d,hd,hOldOmega.symm ▸ hr,fun ⟨g,hg,h⟩ => hn ⟨g,hg.1,h⟩⟩
  obtain ⟨d',hd',hr,hn⟩ := elementary_allRows hR hN e A C I hOld' η.val hη
  have he := elementary_functional hR hN e C hC _ _ _ hd' hD
  subst d'
  have hrow : RowsOn ωSet d := (hFixedOmega.trans hOldOmega) ▸ hr
  have hdN : d ∈ N := (pairCoordinates_mem hN (e C).property hD).2
  have hvals (n : ℕ) : f n ∈ N := by
    obtain ⟨a,ha,hy⟩ := hChoose n
    exact hN hy ((pairCoordinates_mem hN hdN ha).2)
  intro hcl
  exact hn ⟨w,hcl hdN hrow hw hSeq hvals hChoose,sequence_is_actual_choice hrow hSeq hChoose⟩

/-- In a globally closed transitive target, its rank cut is row-closed
even though the rank cut is never literally closed under all sequence
graphs. This is the reusable exact global transfer. -/
theorem not_globalClosed_of_rank_elementary {κ θ : Ordinal.{u}} {W M : Set ZFSet.{u}}
    (hW : TransitivePart W) (hM : TransitivePart M)
    (e : rankPart W κ ↪ₑ[memLanguage] rankPart M θ)
    (A C I : rankPart W κ)
    (hOldOmega : I.val = ωSet) (hFixedOmega : (e I).val = I.val)
    (hC : Functional C.val)
    (hOld : ∀ i ∈ A.val, ∃ d, ZFSet.pair i d ∈ C.val ∧ RowsOn ωSet d ∧
      ¬ ∃ g ∈ W, KYRankGraph.ChoiceFor d g)
    (η : rankPart M θ) (hη : η.val ∈ (e A).val)
    (d w : ZFSet.{u}) (hD : ZFSet.pair η.val d ∈ (e C).val)
    (hw : w ∈ W) (f : ℕ → ZFSet.{u}) (hSeq : SeqGraph w f) (hChoose : Chooses d f) :
    ¬ RelativeCountablyClosed W M := by
  intro hcl
  exact not_rowClosed_of_rank_elementary hW (rankPart_trans hM) e A C I hOldOmega
    hFixedOmega hC hOld η hη d w hD hw f hSeq hChoose (relativeRowClosed_of_rankPart hcl)

#print axioms KYFinalRank.glued_choice_rank_lt
#print axioms KYFinalRank.relativeRowClosed_of_rankPart
#print axioms KYFinalRank.not_globalClosed_of_rank_elementary

end KYFinalRank
