import MathlibEnv.GitikExactCharacter

/-!
# Gitik 问题 4（续）：下降过程不变量

承 `GitikExactCharacter`：证明下降过程每阶段的不变量（秩正规且小于 `κ`、
戳递减、与先前阶段的秩单调与截断相容）。
-/

open Cardinal Filter Set Ordinal

namespace Gec

variable {α : Type} {U : Ultrafilter α}

section Descent

variable {ι0 : Type} {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ) (hκ : ℵ₀ ≤ #α)
  (f0 : ι0 → (#α).ord.ToType) (hf0 : ∀ b, ∃ i, b ≤ f0 i) [Nonempty ι0]

local notation "lab" => labelOf hξ hκ f0 hf0 (U := U)
local notation "pos" => posOf hξ hκ f0 hf0 (U := U)
local notation "st" => state hξ hκ f0 hf0 (U := U)

theorem trunc_fst {ι0 : Type} {ξ : Cardinal.{0}} (γ : (#α).ord.ToType)
    (h : Hist α ι0 ξ) : (trunc γ h).1 = h.1 := rfl

theorem trunc_snd_fst {ι0 : Type} {ξ : Cardinal.{0}} (γ : (#α).ord.ToType)
    (h : Hist α ι0 ξ) : (trunc γ h).2.1 = h.2.1 := rfl

/-- 下降过程不变量对每阶段成立。 -/
theorem inv_all (β : (#α).ord.ToType) : Inv hξ hκ f0 hf0 (U := U) β := by
  induction β using WellFoundedLT.induction with
  | _ β ih =>
    by_cases h0 : ordOf β = 0
    · -- 初始阶段
      have hstate := state_zero_eq hξ hκ f0 hf0 (U := U) h0
      have hlab : lab β = (initialData hξ hκ f0 hf0).1 := congrArg Prod.fst hstate
      have hposEq : pos β = (initialData hξ hκ f0 hf0).2 := congrArg Prod.snd hstate
      have hspec : ∀ x, rankOf (initialData hξ hκ f0 hf0).1 x < #α ∧
          Normalized ξ (rankOf (initialData hξ hκ f0 hf0).1 x) ∧
          ((initialData hξ hκ f0 hf0).1 x).2.2 = [] :=
        fun x => initialData_spec hξ hκ f0 hf0 x
      have hγeq : ∀ γ ≤ β, γ = β := by
        intro γ hγ
        apply ordOf_inj
        have hle : ordOf γ ≤ ordOf β := ordOf_le_iff.mpr hγ
        rw [h0] at hle ⊢
        exact le_antisymm hle bot_le
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hposEq, hlab]
        rfl
      · intro x
        rw [hlab]
        exact ⟨(hspec x).1, (hspec x).2.1⟩
      · intro x
        rw [hlab]
        refine ⟨fun e he => ?_, by rw [(hspec x).2.2]; simp⟩
        rw [(hspec x).2.2] at he
        simp at he
      · intro γ hγ x
        have h := hγeq γ hγ
        subst h
        exact ⟨rfl, rfl, fun _ => rfl, fun h => absurd rfl h⟩
      · intro γ hγ x
        have h := hγeq γ hγ
        subst h
        apply trunc_eq_self
        intro e he
        rw [hlab, (hspec x).2.2] at he
        simp at he
    by_cases hs : ∃ γ : (#α).ord.ToType, ordOf β = ordOf γ + 1
    · -- 后继阶段
      obtain ⟨γ, hγβ⟩ := hs
      have hγlt : γ < β := by
        rw [← ordOf_lt_iff, hγβ]
        exact Order.lt_succ _
      have ihγ := ih γ hγlt
      have hδcases : ∀ δ ≤ β, δ ≤ γ ∨ δ = β := by
        intro δ hδ
        by_cases h : δ = β
        · exact Or.inr h
        · refine Or.inl ?_
          have hlt : δ < β := lt_of_le_of_ne hδ h
          have h1 : ordOf δ < ordOf γ + 1 := hγβ ▸ ordOf_lt_iff.mpr hlt
          exact ordOf_le_iff.mp (Order.lt_succ_iff.mp h1)
      by_cases hterm : Terminal U (lab γ) (pos γ)
      · have hstate : st β = st γ := by
          rw [state_succ_eq hξ hκ f0 hf0 (U := U) hγβ, if_pos hterm]
        have hlab : lab β = lab γ := congrArg Prod.fst hstate
        have hposEq : pos β = pos γ := congrArg Prod.snd hstate
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hposEq, hlab]
          exact Inv.B hξ hκ f0 hf0 ihγ
        · rw [hlab]
          exact Inv.A hξ hκ f0 hf0 ihγ
        · intro x
          rw [hlab]
          obtain ⟨h1, h2⟩ := Inv.C hξ hκ f0 hf0 ihγ x
          exact ⟨fun e he => (h1 e he).trans hγlt.le, h2⟩
        · intro δ hδ x
          rcases hδcases δ hδ with hδγ | rfl
          · rw [hlab]
            exact Inv.D hξ hκ f0 hf0 ihγ δ hδγ x
          · exact ⟨rfl, rfl, fun _ => rfl, fun h => absurd rfl h⟩
        · intro δ hδ x
          rcases hδcases δ hδ with hδγ | rfl
          · rw [hlab]
            exact Inv.F hξ hκ f0 hf0 ihγ δ hδγ x
          · apply trunc_eq_self
            intro e he
            rw [hlab] at he
            exact ((Inv.C hξ hκ f0 hf0 ihγ x).1 e he).trans hγlt.le
      · set label' := succLabel hξ β (lab γ) (pos γ)
          (chooseG (U := U) (lab γ) (pos γ)) with hlabel'
        have hstate : st β = (label', choosePos label') := by
          rw [state_succ_eq hξ hκ f0 hf0 (U := U) hγβ, if_neg hterm]
        have hlab : lab β = label' := congrArg Prod.fst hstate
        have hposEq : pos β = choosePos label' := congrArg Prod.snd hstate
        have hspec : ∀ x, rankOf label' x ≤ rankOf (lab γ) x ∧
            ((Good ξ (rankOf (lab γ) x) ∧
              pos γ x < chooseG (U := U) (lab γ) (pos γ) (lab γ x)) →
              rankOf label' x < rankOf (lab γ) x) ∧
            rankOf label' x < #α ∧ Normalized ξ (rankOf label' x) ∧
            (∀ e ∈ (label' x).2.2, e.1 ≤ β) ∧
            (label' x).2.2.Pairwise (fun a b => b.1 < a.1) ∧
            (label' x).1 = (lab γ x).1 ∧ (label' x).2.1 = (lab γ x).2.1 ∧
            (¬ (Good ξ (rankOf (lab γ) x) ∧
              pos γ x < chooseG (U := U) (lab γ) (pos γ) (lab γ x)) →
              label' x = lab γ x) ∧
            (¬ (Good ξ (rankOf (lab γ) x) ∧
              pos γ x < chooseG (U := U) (lab γ) (pos γ) (lab γ x)) →
              rankOf label' x = rankOf (lab γ) x) :=
          fun x => succLabel_spec hξ hγlt (Inv.A hξ hκ f0 hf0 ihγ)
            (Inv.C hξ hκ f0 hf0 ihγ)
            (chooseG_spec (U := U) (lab γ) (pos γ)).1
            (by rw [Inv.B hξ hκ f0 hf0 ihγ]; exact (choosePos_spec (lab γ)).2) x
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hposEq, hlab]
        · intro x
          rw [hlab]
          exact ⟨(hspec x).2.2.1, (hspec x).2.2.2.1⟩
        · intro x
          rw [hlab]
          exact ⟨(hspec x).2.2.2.2.1, (hspec x).2.2.2.2.2.1⟩
        · intro δ hδ x
          rcases hδcases δ hδ with hδγ | rfl
          · have hD := Inv.D hξ hκ f0 hf0 ihγ δ hδγ x
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [hlab]
              exact hD.1.trans (hspec x).2.2.2.2.2.2.1.symm
            · rw [hlab]
              exact hD.2.1.trans (hspec x).2.2.2.2.2.2.2.1.symm
            · intro heq
              rw [hlab] at heq ⊢
              have hnot : ¬ (Good ξ (rankOf (lab γ) x) ∧
                  pos γ x < chooseG (U := U) (lab γ) (pos γ) (lab γ x)) := by
                intro hcon
                have hcons : label' x = ((lab γ x).1, (lab γ x).2.1,
                    (β, Jh hξ (lab γ) (pos γ) (chooseG (U := U) (lab γ) (pos γ))
                      (lab γ x) x) :: (lab γ x).2.2) := succLabel_of_mem hξ hcon
                rw [hcons] at heq
                exact stamp_not_mem_of_le (lt_of_le_of_lt hδγ hγlt)
                  (Inv.C hξ hκ f0 hf0 (ih δ (lt_of_le_of_lt hδγ hγlt)) x).1
                  (stamp_mem_map_of_cons_eq heq)
              have hlabel'x : label' x = lab γ x :=
                (hspec x).2.2.2.2.2.2.2.2.1 hnot
              rw [(hspec x).2.2.2.2.2.2.2.2.2 hnot]
              exact hD.2.2.1 (hlabel'x.symm.trans heq)
            · intro hne
              rw [hlab] at hne ⊢
              by_cases hcon : Good ξ (rankOf (lab γ) x) ∧
                  pos γ x < chooseG (U := U) (lab γ) (pos γ) (lab γ x)
              · exact ((hspec x).2.1 hcon).trans_le
                  (Inv.rank_le hξ hκ f0 hf0 ihγ hδγ x)
              · have hlabel'x : label' x = lab γ x :=
                  (hspec x).2.2.2.2.2.2.2.2.1 hcon
                rw [(hspec x).2.2.2.2.2.2.2.2.2 hcon]
                exact hD.2.2.2 (fun heqγ => hne (hlabel'x.trans heqγ))
          · exact ⟨rfl, rfl, fun _ => rfl, fun h => absurd rfl h⟩
        · intro δ hδ x
          rcases hδcases δ hδ with hδγ | rfl
          · rw [hlab]
            by_cases hcon : Good ξ (rankOf (lab γ) x) ∧
                pos γ x < chooseG (U := U) (lab γ) (pos γ) (lab γ x)
            · rw [hlabel', succLabel_of_mem hξ hcon,
                trunc_cons_gt (lt_of_le_of_lt hδγ hγlt)]
              exact Inv.F hξ hκ f0 hf0 ihγ δ hδγ x
            · rw [(hspec x).2.2.2.2.2.2.2.2.1 hcon]
              exact Inv.F hξ hκ f0 hf0 ihγ δ hδγ x
          · apply trunc_eq_self
            intro e he
            rw [hlab] at he
            exact (hspec x).2.2.2.2.1 e he
    · -- 极限阶段
      set rec : ∀ γ : (#α).ord.ToType, γ < β → Data α ι0 ξ :=
        fun γ _ => st γ with hrec
      set L := eventualL hξ β rec with hLdef
      set r := eventualR hξ β rec with hrdef
      set C := limitClass hξ β rec with hCdef
      have hstate : st β = (limitLabelOf hξ β L r C,
          choosePos (limitLabelOf hξ β L r C)) :=
        state_limit_eq hξ hκ f0 hf0 (U := U) h0 hs
      have hlab : lab β = limitLabelOf hξ β L r C := congrArg Prod.fst hstate
      have hposEq : pos β = choosePos (limitLabelOf hξ β L r C) :=
        congrArg Prod.snd hstate
      -- 最终标签恒定：取秩最小的阶段
      have hβpos : (0 : Ordinal) < ordOf β :=
        lt_of_le_of_ne bot_le (Ne.symm h0)
      set stage0 : (#α).ord.ToType :=
        Ordinal.ToType.mk ⟨0, hβpos.trans (ordOf_lt β)⟩ with hstage0def
      have hstage0 : stage0 < β := by
        rw [← ordOf_lt_iff]
        show ordOf stage0 < ordOf β
        rw [hstage0def]
        simpa using hβpos
      have hexconst : ∀ x, ∃ γ, γ < β ∧
          ∀ δ, γ ≤ δ → δ < β → lab δ x = lab γ x := by
        intro x
        obtain ⟨m, hm, hmin⟩ := (WellFoundedRelation.wf (α := Cardinal)).has_min
          {c | ∃ γ, γ < β ∧ c = rankOf (lab γ) x}
          ⟨rankOf (lab stage0) x, stage0, hstage0, rfl⟩
        obtain ⟨γ, hγβ, rfl⟩ := hm
        refine ⟨γ, hγβ, fun δ hγδ hδβ => ?_⟩
        by_contra hne
        have hlt := (Inv.D hξ hκ f0 hf0 (ih δ hδβ) γ hγδ x).2.2.2 hne
        exact hmin _ ⟨δ, hδβ, rfl⟩ hlt
      have hex : ∀ x, ∃ γ, ∃ _ : γ < β, lab γ x = L x ∧
          r x = rankOf (lab γ) x ∧ ∀ δ, γ ≤ δ → δ < β → lab δ x = L x := by
        intro x
        rcases eventual_spec hξ β rec x with ⟨γ, hγβ, h1, h2, h3⟩ | hbad
        · exact ⟨γ, hγβ, h1, h2, h3⟩
        · exfalso
          obtain ⟨γ, hγβ, hconst⟩ := hexconst x
          exact hbad ⟨γ, hγβ, fun δ hγδ hδβ => hconst δ hγδ hδβ⟩
      choose γx hγxβ hLx hrx hconstx using hex
      have hLtrunc : ∀ γ, γ < β → ∀ x, trunc γ (L x) = lab γ x := by
        intro γ hγβ x
        by_cases hγx : γ ≤ γx x
        · rw [← hLx x]
          exact Inv.F hξ hκ f0 hf0 (ih (γx x) (hγxβ x)) γ hγx x
        · push Not at hγx
          have hlabγ : lab γ x = L x := hconstx x γ hγx.le hγβ
          rw [← hlabγ]
          exact trunc_eq_self (Inv.C hξ hκ f0 hf0 (ih γ hγβ) x).1
      have hrankL : ∀ γ, γ < β → ∀ x, lab γ x = L x →
          rankOf (lab γ) x = r x := by
        intro γ hγβ x hlabγ
        rw [hrx x]
        by_cases h : γ ≤ γx x
        · have hD := Inv.D hξ hκ f0 hf0 (ih (γx x) (hγxβ x)) γ h x
          exact (hD.2.2.1 (by rw [hLx x, hlabγ])).symm
        · push Not at h
          have hD := Inv.D hξ hκ f0 hf0 (ih γ hγβ) (γx x) h.le x
          exact hD.2.2.1 (by rw [hlabγ, hLx x])
      have hLstamps : ∀ x, (∀ e ∈ (L x).2.2, e.1 < β) ∧
          (L x).2.2.Pairwise (fun a b => b.1 < a.1) := by
        intro x
        have hC := Inv.C hξ hκ f0 hf0 (ih (γx x) (hγxβ x)) x
        refine ⟨fun e he => ?_, by rw [← hLx x]; exact hC.2⟩
        rw [← hLx x] at he
        exact lt_of_le_of_lt (hC.1 e he) (hγxβ x)
      have hr : ∀ x, r x < #α ∧ Normalized ξ (r x) := by
        intro x
        rw [hrx x]
        exact Inv.A hξ hκ f0 hf0 (ih (γx x) (hγxβ x)) x
      have hCeq : ∀ x, C (L x) = {y | ∀ γ, γ < β → lab γ y = lab γ x} := by
        intro x
        ext y
        constructor
        · intro hy γ hγβ
          obtain ⟨-, hC⟩ := hy
          rw [← hLtrunc γ hγβ x]
          exact (hC γ hγβ).symm
        · intro hy
          refine ⟨?_, fun γ hγβ => ?_⟩
          · have hmaxx : lab (max (γx x) (γx y)) x = L x :=
              hconstx x _ (le_max_left _ _) (max_lt (hγxβ x) (hγxβ y))
            have hmaxy : lab (max (γx x) (γx y)) y = L y :=
              hconstx y _ (le_max_right _ _) (max_lt (hγxβ x) (hγxβ y))
            have heq := hy _ (max_lt (hγxβ x) (hγxβ y))
            exact hmaxy.symm.trans (heq.trans hmaxx)
          · rw [hLtrunc γ hγβ x]
            exact (hy γ hγβ).symm
      have hCcard : ∀ x, #↥(C (L x)) ≤ r x := by
        intro x
        rw [hrx x]
        calc #↥(C (L x)) ≤ #{y | lab (γx x) y = lab (γx x) x} :=
              Cardinal.mk_le_mk_of_subset (fun y hy => by
                rw [hCeq x] at hy
                exact hy (γx x) (hγxβ x))
          _ = rankOf (lab (γx x)) x := rfl
      have hCmem : ∀ x y, y ∈ C (L x) → L y = L x ∧ r y = r x := by
        intro x y hy
        have hyC := hy
        obtain ⟨hLy, -⟩ := hy
        refine ⟨hLy, ?_⟩
        rw [hCeq x] at hyC
        have heq := hyC (γx y) (hγxβ y)
        have hlabγy : lab (γx y) x = L x :=
          heq.symm.trans ((hLx y).trans hLy)
        have hr1 := hrankL (γx y) (hγxβ y) x hlabγy
        rw [hrx y, rankOf_eq_of_label_eq heq]
        exact hr1
      have hCself : ∀ x, x ∈ C (L x) :=
        fun x => ⟨rfl, fun γ hγβ => hLtrunc γ hγβ x⟩
      have hspec : ∀ x, rankOf (limitLabelOf hξ β L r C) x ≤ r x ∧
          (#↥(C (L x)) = r x → rankOf (limitLabelOf hξ β L r C) x = r x ∧
            limitLabelOf hξ β L r C x = L x) ∧
          (#↥(C (L x)) ≠ r x → rankOf (limitLabelOf hξ β L r C) x < r x) ∧
          rankOf (limitLabelOf hξ β L r C) x < #α ∧
          Normalized ξ (rankOf (limitLabelOf hξ β L r C) x) ∧
          (∀ e ∈ (limitLabelOf hξ β L r C x).2.2, e.1 ≤ β) ∧
          (limitLabelOf hξ β L r C x).2.2.Pairwise (fun a b => b.1 < a.1) ∧
          (limitLabelOf hξ β L r C x).1 = (L x).1 ∧
          (limitLabelOf hξ β L r C x).2.1 = (L x).2.1 :=
        fun x => limitLabelOf_spec hξ hLstamps hr hCcard hCmem hCself x
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hposEq, hlab]
      · intro x
        rw [hlab]
        exact ⟨(hspec x).2.2.2.1, (hspec x).2.2.2.2.1⟩
      · intro x
        rw [hlab]
        exact ⟨(hspec x).2.2.2.2.2.1, (hspec x).2.2.2.2.2.2.1⟩
      · intro δ hδ x
        by_cases hδβ' : δ = β
        · subst hδβ'
          exact ⟨rfl, rfl, fun _ => rfl, fun h => absurd rfl h⟩
        have hδβ : δ < β := lt_of_le_of_ne hδ hδβ'
        refine ⟨?_, ?_, ?_, ?_⟩
        · calc (lab δ x).1 = (trunc δ (L x)).1 :=
                congrArg Prod.fst (hLtrunc δ hδβ x).symm
            _ = (L x).1 := trunc_fst δ (L x)
            _ = (lab β x).1 := by
                rw [hlab]
                exact (hspec x).2.2.2.2.2.2.2.1.symm
        · calc (lab δ x).2.1 = (trunc δ (L x)).2.1 :=
                congrArg (fun h => h.2.1) (hLtrunc δ hδβ x).symm
            _ = (L x).2.1 := trunc_snd_fst δ (L x)
            _ = (lab β x).2.1 := by
                rw [hlab]
                exact (hspec x).2.2.2.2.2.2.2.2.symm
        · intro heq
          rw [hlab] at heq ⊢
          by_cases hkeep : #↥(C (L x)) = r x
          · obtain ⟨hrankeq, hlabel'eq⟩ := (hspec x).2.1 hkeep
            rw [hrankeq]
            exact (hrankL δ hδβ x (hlabel'eq.symm.trans heq).symm).symm
          · exfalso
            rw [limitLabelOf_of_child hξ hkeep] at heq
            exact stamp_not_mem_of_le hδβ
              (Inv.C hξ hκ f0 hf0 (ih δ hδβ) x).1
              (stamp_mem_map_of_cons_eq heq)
        · intro hne
          rw [hlab] at hne ⊢
          by_cases hkeep : #↥(C (L x)) = r x
          · obtain ⟨hrankeq, hlabel'eq⟩ := (hspec x).2.1 hkeep
            have hLne : L x ≠ lab δ x := hlabel'eq ▸ hne
            have hδγx : δ < γx x := by
              by_contra h
              push Not at h
              exact hLne (hconstx x δ h hδβ).symm
            have hD := Inv.D hξ hκ f0 hf0 (ih (γx x) (hγxβ x)) δ hδγx.le x
            rw [hrankeq, hrx x]
            exact hD.2.2.2 (by rw [hLx x]; exact hLne)
          · have hranklt := (hspec x).2.2.1 hkeep
            refine hranklt.trans_le ?_
            by_cases hδγx : δ ≤ γx x
            · have hD := Inv.D hξ hκ f0 hf0 (ih (γx x) (hγxβ x)) δ hδγx x
              rw [hrx x]
              by_cases heq : lab (γx x) x = lab δ x
              · exact (hD.2.2.1 heq).le
              · exact (hD.2.2.2 heq).le
            · push Not at hδγx
              have hlabδ : lab δ x = L x := hconstx x δ hδγx.le hδβ
              rw [← hrankL δ hδβ x hlabδ]
      · intro δ hδ x
        by_cases hδβ' : δ = β
        · subst hδβ'
          apply trunc_eq_self
          intro e he
          rw [hlab] at he
          exact (hspec x).2.2.2.2.2.1 e he
        have hδβ : δ < β := lt_of_le_of_ne hδ hδβ'
        rw [hlab]
        by_cases hkeep : #↥(C (L x)) = r x
        · rw [((hspec x).2.1 hkeep).2]
          exact hLtrunc δ hδβ x
        · rw [limitLabelOf_of_child hξ hkeep, trunc_cons_gt hδβ]
          exact hLtrunc δ hδβ x

/-- 每阶段标签数小于 `κ`。 -/
theorem mk_range_lab_lt (hι0 : #ι0 < #α) (hξκ : ξ < #α) (β : (#α).ord.ToType) :
    #(range (lab β)) < #α := by
  have hinv := inv_all hξ hκ f0 hf0 (U := U) β
  set θ := ι0 × ξ.ord.ToType × List (Iic β × ξ.ord.ToType) with hθdef
  set F : θ → Hist α ι0 ξ :=
    fun p => (p.1, p.2.1, p.2.2.map fun e => (e.1.1, e.2)) with hFdef
  have hsub : range (lab β) ⊆ range F := by
    rintro h ⟨x, rfl⟩
    refine ⟨(((lab β x).1, (lab β x).2.1,
      (lab β x).2.2.map fun e : (#α).ord.ToType × ξ.ord.ToType =>
        ((⟨min e.1 β, min_le_right e.1 β⟩ : Iic β), e.2)) :
      ι0 × ξ.ord.ToType × List (Iic β × ξ.ord.ToType)), ?_⟩
    show F _ = lab β x
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show ((lab β x).2.2.map fun e : (#α).ord.ToType × ξ.ord.ToType =>
        ((⟨min e.1 β, min_le_right e.1 β⟩ : Iic β), e.2)).map
        (fun e => (e.1.1, e.2)) = (lab β x).2.2
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (lab β x).2.2]
    refine List.map_congr_left ?_
    intro e he
    exact Prod.ext (min_eq_left ((Inv.C hξ hκ f0 hf0 hinv x).1 e he)) rfl
  have hprod : #(Iic β × ξ.ord.ToType) < #α := by
    calc #(Iic β × ξ.ord.ToType) = #(Iic β) * ξ := by
          simp [Cardinal.mk_prod]
      _ < #α := mul_lt_of_lt hκ (mk_Iic_lt hκ β) hξκ
  have hθ : #θ < #α := by
    calc #θ = #ι0 * ξ * #(List (Iic β × ξ.ord.ToType)) := by
          simp [hθdef, Cardinal.mk_prod, Cardinal.mk_ord_toType, mul_assoc]
      _ < #α := mul_lt_of_lt hκ (mul_lt_of_lt hκ hι0 hξκ)
          (lt_of_le_of_lt (Cardinal.mk_list_le_max _)
            (max_lt (lt_of_le_of_lt hξ hξκ) hprod))
  exact ((Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_range_le).trans_lt hθ

include hξ hκ f0 hf0 in
/-- §3 分划下降引理：或得有限成员族，或得终局分划。 -/
theorem descent (hU : Uniform U) (hι0 : #ι0 < #α) (hξκ : ξ < #α) :
    (∃ 𝒜 : (#α).ord.ToType → Set α, (∀ β, 𝒜 β ∈ U) ∧
      ∀ x, {β | x ∈ 𝒜 β}.Finite) ∨
    (∃ (ι : Type) (label : α → ι) (rank : ι → Cardinal) (posf : α → Ordinal),
      #ι < #α ∧
      (∀ x, #{y | label y = label x} = rank (label x)) ∧
      (∀ x, rank (label x) < #α ∧ Normalized ξ (rank (label x))) ∧
      (∀ x, posf x < (rank (label x)).ord) ∧
      (∀ x y, label y = label x → posf y = posf x → y = x) ∧
      ∀ g : ι → Ordinal,
        (∀ x, Good ξ (rank (label x)) → g (label x) < (rank (label x)).ord) →
        {x | Good ξ (rank (label x)) ∧ g (label x) ≤ posf x} ∈ U) := by
  by_cases hterm : ∃ β, Terminal U (lab β) (pos β)
  · obtain ⟨β, htermβ⟩ := hterm
    have hinv := inv_all hξ hκ f0 hf0 (U := U) β
    refine Or.inr ⟨range (lab β), fun x => ⟨lab β x, mem_range_self x⟩,
      fun h => #{y | lab β y = h.1}, pos β,
      mk_range_lab_lt hξ hκ f0 hf0 hι0 hξκ β, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have hset : {y | (⟨lab β y, mem_range_self y⟩ : range (lab β)) =
          ⟨lab β x, mem_range_self x⟩} = {y | lab β y = lab β x} := by
        ext y
        simp [Subtype.ext_iff]
      rw [hset]
    · intro x
      exact Inv.A hξ hκ f0 hf0 hinv x
    · intro x
      rw [Inv.B hξ hκ f0 hf0 hinv]
      exact (choosePos_spec (lab β)).1 x
    · intro x y hlabel hpos
      refine (choosePos_spec (lab β)).2 x y (Subtype.ext_iff.mp hlabel) ?_
      rw [Inv.B hξ hκ f0 hf0 hinv] at hpos
      exact hpos
    · intro g hg
      set g' : Hist α ι0 ξ → Ordinal :=
        fun h => @dite _ (h ∈ range (lab β)) (Classical.propDecidable _) (fun hh => g ⟨h, hh⟩) (fun _ => 0) with hg'def
      have htail := htermβ g' (fun x hx => by
        show g' (lab β x) < (rankOf (lab β) x).ord
        rw [hg'def]
        simp only [dif_pos (mem_range_self x)]
        exact hg x hx)
      refine mem_of_superset htail (fun x hx => ⟨hx.1, ?_⟩)
      have h2 := hx.2
      rw [hg'def] at h2
      simp only [dif_pos (mem_range_self x)] at h2
      exact h2
  · push Not at hterm
    refine Or.inl ⟨fun β => {x | Good ξ (rankOf (lab β) x) ∧
      pos β x < chooseG (U := U) (lab β) (pos β) (lab β x)}, ?_, ?_⟩
    · intro β
      have hinv := inv_all hξ hκ f0 hf0 (U := U) β
      have hTnot : {x | Good ξ (rankOf (lab β) x) ∧
          chooseG (U := U) (lab β) (pos β) (lab β x) ≤ pos β x} ∉ U :=
        (chooseG_spec (U := U) (lab β) (pos β)).2 (hterm β)
      have hTc := (Ultrafilter.mem_or_compl_mem U _).resolve_left hTnot
      have hSc : {x | ¬ Good ξ (rankOf (lab β) x)}ᶜ ∈ U :=
        compl_mem_of_small hU (lt_of_le_of_lt
          (mk_notGood_le (Inv.A hξ hκ f0 hf0 hinv))
          (mul_lt_of_lt hκ (mk_range_lab_lt hξ hκ f0 hf0 hι0 hξκ β) hξκ))
      refine mem_of_superset (inter_mem hTc hSc) (fun x hx => ?_)
      obtain ⟨hxT, hxS⟩ := hx
      have hgood : Good ξ (rankOf (lab β) x) := by
        simpa using hxS
      exact ⟨hgood, lt_of_not_ge (fun hle => hxT ⟨hgood, hle⟩)⟩
    · intro x
      by_contra hinf
      obtain ⟨f, hfmono, hfmem⟩ := exists_strictMono_of_infinite hinf
      set σ : ℕ → (#α).ord.ToType := fun n => Ordinal.ToType.mk ⟨ordOf (f n) + 1, by
        show ordOf (f n) + 1 < (#α).ord
        rw [Cardinal.lt_ord, Ordinal.card_add_one]
        exact add_lt_of_lt hκ (Cardinal.lt_ord.mp (ordOf_lt _))
          (lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ)⟩ with hσdef
      have hσord : ∀ n, ordOf (σ n) = ordOf (f n) + 1 := fun n => ordOf_mk _
      have hσgt : ∀ n, f n < σ n := by
        intro n
        rw [← ordOf_lt_iff, hσord n]
        exact Order.lt_succ _
      have hσle : ∀ n, σ n ≤ f (n + 1) := by
        intro n
        rw [← ordOf_le_iff, hσord n]
        exact Order.succ_le_iff.mpr
          (ordOf_lt_iff.mpr (hfmono (Nat.lt_succ_self n)))
      have hdrop : ∀ n, rankOf (lab (f (n + 1))) x < rankOf (lab (f n)) x := by
        intro n
        have hinv := inv_all hξ hκ f0 hf0 (U := U) (f n)
        have hstate := state_succ_eq hξ hκ f0 hf0 (U := U) (hσord n)
        rw [if_neg (hterm (f n))] at hstate
        have hlabσ : lab (σ n) = succLabel hξ (σ n) (lab (f n)) (pos (f n))
            (chooseG (U := U) (lab (f n)) (pos (f n))) :=
          congrArg Prod.fst hstate
        have hspec := @succLabel_spec α ι0 ξ hξ (σ n) (f n) (hσgt n)
          (lab (f n)) (pos (f n)) (chooseG (U := U) (lab (f n)) (pos (f n)))
          (Inv.A hξ hκ f0 hf0 hinv)
          (Inv.C hξ hκ f0 hf0 hinv)
          (chooseG_spec (U := U) (lab (f n)) (pos (f n))).1
          (by rw [Inv.B hξ hκ f0 hf0 hinv]; exact (choosePos_spec (lab (f n))).2) x
        have hdropσ : rankOf (lab (σ n)) x < rankOf (lab (f n)) x := by
          rw [hlabσ]
          exact hspec.2.1 (hfmem n)
        exact lt_of_le_of_lt
          (Inv.rank_le hξ hκ f0 hf0 (inv_all hξ hκ f0 hf0 (U := U) (f (n + 1)))
            (hσle n) x) hdropσ
      obtain ⟨m, hm, hmin⟩ := (WellFoundedRelation.wf (α := Cardinal)).has_min
        (range fun n => rankOf (lab (f n)) x) ⟨rankOf (lab (f 0)) x, 0, rfl⟩
      obtain ⟨n, rfl⟩ := hm
      exact hmin _ ⟨n + 1, rfl⟩ (hdrop n)


end Descent

/-! ## §4：避让族与主定理 -/

/-- 有限指标的阶段列有界。 -/
theorem exists_bound_of_finite_stage (hκ : ℵ₀ ≤ #α) {ι : Type} [Finite ι]
    (f : ι → (#α).ord.ToType) : ∃ b, ∀ i, f i ≤ b := by
  by_cases hι : Nonempty ι
  · obtain ⟨i0⟩ := hι
    haveI := Fintype.ofFinite ι
    refine ⟨(Finset.image f Finset.univ).max'
      ⟨f i0, Finset.mem_image.mpr ⟨i0, Finset.mem_univ i0, rfl⟩⟩, fun i => ?_⟩
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · exact ⟨Ordinal.ToType.mk ⟨0, Cardinal.lt_ord.mpr (by
      rw [Ordinal.card_zero]
      exact aleph0_pos.trans_le hκ)⟩,
      fun i => absurd ⟨i⟩ hι⟩

/-- 终局分划给出避让族（原文 §4 子情形 1）。 -/
theorem exists_avoidance_family_of_clause1 {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ)
    (hκ : ℵ₀ ≤ #α) (hκlt : ℵ₀ < #α) (hξκ : ξ < #α) (hU : Uniform U)
    {ι : Type} {label : α → ι} {rank : ι → Cardinal} {posf : α → Ordinal}
    (hι : #ι < #α)
    (hfiber : ∀ x, #{y | label y = label x} = rank (label x))
    (hrank : ∀ x, rank (label x) < #α ∧ Normalized ξ (rank (label x)))
    (hposlt : ∀ x, posf x < (rank (label x)).ord)
    (hposinj : ∀ x y, label y = label x → posf y = posf x → y = x)
    (hterm : ∀ g : ι → Ordinal,
      (∀ x, Good ξ (rank (label x)) → g (label x) < (rank (label x)).ord) →
      {x | Good ξ (rank (label x)) ∧ g (label x) ≤ posf x} ∈ U)
    {ℬ : Set (Set α)} (hℬ : AlmostBase U ℬ)
    (hσexists : ∀ μ : Cardinal, μ < #α → ∃ σ, μ < σ ∧ σ < #α) :
    ∃ 𝒞 : Set (Set α), #𝒞 ≤ #ℬ ∧ (∀ C ∈ 𝒞, C ∈ U) ∧
      ∀ Y : Set α, #Y ≤ ξ → ∃ C ∈ 𝒞, Disjoint C Y := by
  classical
  set Removed : Set α → Cardinal → Set α := fun B σ =>
    {x | ¬ Good ξ (rank (label x))} ∪
    {x | x ∈ B ∧ Good ξ (rank (label x)) ∧
      #{y | y ∈ B ∧ label y = label x ∧ posf y < posf x} < σ} with hRemoveddef
  have hℬgt : #α < #ℬ := mk_almostBase_gt hκ hU hℬ
  have hRemovedcard : ∀ (B : Set α) {σ : Cardinal}, σ < #α →
      #(Removed B σ) < #α := by
    intro B σ hσ
    have hsmall : #{x | ¬ Good ξ (rank (label x))} < #α := by
      have hunion : {x | ¬ Good ξ (rank (label x))} =
          ⋃ h : ι, {x | label x = h ∧ ¬ Good ξ (rank (label x))} := by
        ext x
        constructor
        · intro hx
          exact mem_iUnion.mpr ⟨label x, rfl, hx⟩
        · intro hx
          obtain ⟨h, -, hx⟩ := mem_iUnion.mp hx
          exact hx
      rw [hunion]
      refine lt_of_le_of_lt (mk_iUnion_le (b := ξ) fun h => ?_)
        (mul_lt_of_lt hκ hι hξκ)
      by_cases hne : ∃ x, label x = h ∧ ¬ Good ξ (rank (label x))
      · obtain ⟨x, hxlabel, hxgood⟩ := hne
        have hrankx : rank (label x) ≤ ξ := by
          rcases (hrank x).2 with hle | hgood
          · exact hle
          · exact absurd hgood hxgood
        calc #{x | label x = h ∧ ¬ Good ξ (rank (label x))}
            ≤ #{y | label y = label x} :=
              Cardinal.mk_le_mk_of_subset (fun y hy => hy.1.trans hxlabel.symm)
          _ = rank (label x) := hfiber x
          _ ≤ ξ := hrankx
      · have hempty : {x | label x = h ∧ ¬ Good ξ (rank (label x))} = ∅ := by
          ext x
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
          exact fun hx => hne ⟨x, hx⟩
        rw [hempty]
        simp
    have hgoodpiece : #{x | x ∈ B ∧ Good ξ (rank (label x)) ∧
        #{y | y ∈ B ∧ label y = label x ∧ posf y < posf x} < σ} < #α := by
      have hunion : {x | x ∈ B ∧ Good ξ (rank (label x)) ∧
            #{y | y ∈ B ∧ label y = label x ∧ posf y < posf x} < σ} =
          ⋃ h : ι, {x | x ∈ B ∧ label x = h ∧ Good ξ (rank (label x)) ∧
            #{y | y ∈ B ∧ label y = label x ∧ posf y < posf x} < σ} := by
        ext x
        constructor
        · intro hx
          exact mem_iUnion.mpr ⟨label x, hx.1, rfl, hx.2⟩
        · intro hx
          obtain ⟨h, hxB, -, hxgood, hxpred⟩ := mem_iUnion.mp hx
          exact ⟨hxB, hxgood, hxpred⟩
      rw [hunion]
      refine lt_of_le_of_lt (mk_iUnion_le (b := σ) fun h => ?_)
        (mul_lt_of_lt hκ hι hσ)
      -- 固定细胞内以前驱基数单射进 σ.ord.ToType（typein）
      set S : Set α := {y | y ∈ B ∧ label y = h} with hSdef
      set r : S → S → Prop := fun a b => posf a.1 < posf b.1 with hrdef
      have hinj : Function.Injective (fun y : S => posf y.1) := by
        intro a b hab
        exact Subtype.ext (hposinj a.1 b.1 (b.2.2.trans a.2.2.symm) hab.symm).symm
      haveI : IsWellOrder S r := hinj.isWellOrder (· < ·)
      calc #{x | x ∈ B ∧ label x = h ∧ Good ξ (rank (label x)) ∧
              #{y | y ∈ B ∧ label y = label x ∧ posf y < posf x} < σ}
          ≤ #(σ.ord.ToType) :=
            Cardinal.mk_le_of_injective
              (f := fun x => Ordinal.ToType.mk
                ⟨Ordinal.typein r ⟨x.1, x.2.1, x.2.2.1⟩, by
                  show (Ordinal.typein r ⟨x.1, x.2.1, x.2.2.1⟩ : Ordinal) < σ.ord
                  rw [Cardinal.lt_ord, Ordinal.card_typein]
                  have heq : #{y : S // r y ⟨x.1, x.2.1, x.2.2.1⟩} =
                      #{y | y ∈ B ∧ label y = label x.1 ∧ posf y < posf x.1} := by
                    apply Cardinal.mk_congr
                    exact { toFun := fun y => ⟨y.1.1, y.1.2.1,
                              y.1.2.2.trans x.2.2.1.symm, y.2⟩
                            invFun := fun y => ⟨⟨y.1, y.2.1,
                              y.2.2.1.trans x.2.2.1⟩, y.2.2.2⟩
                            left_inv := fun y => by
                              apply Subtype.ext
                              apply Subtype.ext
                              rfl
                            right_inv := fun y => by
                              apply Subtype.ext
                              rfl }
                  rw [heq]
                  exact x.2.2.2.2⟩)
              (fun x y hxy => by
                have h1 := congrArg ordOf hxy
                simp only [ordOf_mk] at h1
                have h2 : (⟨x.1, x.2.1, x.2.2.1⟩ : S) = ⟨y.1, y.2.1, y.2.2.1⟩ :=
                  Ordinal.typein_injective r h1
                exact Subtype.ext (congrArg (fun z : S => z.1) h2))
        _ = σ := Cardinal.mk_ord_toType _
    calc #(Removed B σ)
        ≤ #{x | ¬ Good ξ (rank (label x))} +
          #{x | x ∈ B ∧ Good ξ (rank (label x)) ∧
            #{y | y ∈ B ∧ label y = label x ∧ posf y < posf x} < σ} :=
          Cardinal.mk_union_le _ _
      _ < #α := add_lt_of_lt hκ hsmall hgoodpiece
  refine ⟨range (fun p : ℬ × (#α).ord.ToType =>
      p.1.1 \ Removed p.1.1 (max ℵ₀ (ordOf p.2).card)), ?_, ?_, ?_⟩
  · calc #(range (fun p : ℬ × (#α).ord.ToType =>
            p.1.1 \ Removed p.1.1 (max ℵ₀ (ordOf p.2).card)))
        ≤ #(ℬ × (#α).ord.ToType) := Cardinal.mk_range_le
      _ = #ℬ * #α := by simp [Cardinal.mk_prod]
      _ = #ℬ := mul_eq_left (hκ.trans hℬgt.le) hℬgt.le
          (ne_of_gt (aleph0_pos.trans_le hκ))
  · rintro C ⟨⟨⟨B, hB⟩, β⟩, rfl⟩
    refine mem_of_superset (inter_mem (hℬ.1 B hB)
      (compl_mem_of_small hU (hRemovedcard B
        (max_lt hκlt (Cardinal.lt_ord.mp (ordOf_lt β))))))
      (fun x hx => ⟨hx.1, hx.2⟩)
  · intro Y hY
    -- 选 g 界住 Y 在各 good 细胞中的位置
    have hg : ∃ g : ι → Ordinal,
        (∀ h, Good ξ (rank h) → g h < (rank h).ord) ∧
        ∀ y ∈ Y, Good ξ (rank (label y)) → posf y < g (label y) := by
      have hper : ∀ h : ι, ∃ gh : Ordinal,
          (Good ξ (rank h) → gh < (rank h).ord) ∧
          ∀ y ∈ Y, label y = h → Good ξ (rank (label y)) → posf y < gh := by
        intro h
        by_cases hgood : Good ξ (rank h)
        · by_cases hne : ((Y ∩ {y | label y = h}) : Set α).Nonempty
          · haveI : Nonempty ↥((Y ∩ {y | label y = h}) : Set α) := hne.to_subtype
            haveI : Nonempty ξ.ord.ToType :=
              nonempty_ord_toType (aleph0_pos.trans_le hξ)
            obtain ⟨f, hf⟩ := exists_surjective_of_mk_le
              (β := ↥((Y ∩ {y | label y = h}) : Set α)) (γ := ξ.ord.ToType)
              (by
                rw [Cardinal.mk_ord_toType]
                exact le_trans (Cardinal.mk_le_mk_of_subset inter_subset_left) hY)
            obtain ⟨b, hb⟩ := hgood.2 (fun t => Ordinal.ToType.mk
              ⟨posf (f t).1, by
                have h1 := hposlt (f t).1
                rwa [(f t).2.2] at h1⟩)
            refine ⟨ordOf b, fun _ => ordOf_lt b, fun y hyY hylabel _ => ?_⟩
            obtain ⟨t, ht⟩ := hf ⟨y, hyY, hylabel⟩
            have hposy : posf y = posf (f t).1 :=
              congrArg (fun z => posf z.1) ht.symm
            rw [hposy]
            have hlt := hb t
            have h2 : ordOf (Ordinal.ToType.mk
                ⟨posf (f t).1, by
                  have h1 := hposlt (f t).1
                  rwa [(f t).2.2] at h1⟩ : (rank h).ord.ToType) < ordOf b :=
              ordOf_lt_iff.mpr hlt
            simpa using h2
          · refine ⟨0, fun _ => ?_, fun y hyY hylabel _ => ?_⟩
            · rw [Cardinal.lt_ord, Ordinal.card_zero]
              exact (aleph0_pos.trans_le hξ).trans hgood.1
            · exact absurd ⟨y, hyY, hylabel⟩ hne
        · refine ⟨0, fun hcon => absurd hcon hgood, fun y _ hylabel hgood' => ?_⟩
          exact absurd (hylabel ▸ hgood') hgood
      choose g hg1 hg2 using hper
      exact ⟨g, hg1, fun y hyY hgood => hg2 (label y) y hyY rfl hgood⟩
    obtain ⟨g, hg1, hg2⟩ := hg
    have hT : {x | Good ξ (rank (label x)) ∧ g (label x) ≤ posf x} ∈ U :=
      hterm g (fun x hx => hg1 (label x) hx)
    obtain ⟨B, hB, hsmall⟩ := hℬ.2 _ hT
    obtain ⟨σ0, hσ0gt, hσ0lt⟩ := hσexists _ hsmall
    set σ : Cardinal := max ℵ₀ σ0 with hσdef
    have hσ : ℵ₀ ≤ σ ∧ σ < #α :=
      ⟨le_max_left _ _, max_lt hκlt hσ0lt⟩
    have hμσ : #↥(B \ {x | Good ξ (rank (label x)) ∧
        g (label x) ≤ posf x}) < σ :=
      lt_of_lt_of_le hσ0gt (le_max_right _ _)
    set βσ : (#α).ord.ToType :=
      Ordinal.ToType.mk ⟨σ.ord, by
        show σ.ord < (#α).ord
        rw [Cardinal.lt_ord, Cardinal.card_ord]
        exact hσ.2⟩ with hβσdef
    have hβσ : max ℵ₀ (ordOf βσ).card = σ := by
      simp [hβσdef, Cardinal.card_ord, max_eq_right hσ.1]
    refine ⟨B \ Removed B σ, ⟨⟨⟨B, hB⟩, βσ⟩, by
      show B \ Removed B (max ℵ₀ (ordOf βσ).card) = B \ Removed B σ
      rw [hβσ]⟩, ?_⟩
    rw [Set.disjoint_left]
    intro x hxC hxY
    obtain ⟨hxB, hxR⟩ := hxC
    have hgood : Good ξ (rank (label x)) := by
      by_contra hnot
      exact hxR (Or.inl hnot)
    have hpred : σ ≤ #{y | y ∈ B ∧ label y = label x ∧ posf y < posf x} :=
      le_of_not_gt (fun hlt => hxR (Or.inr ⟨hxB, hgood, hlt⟩))
    have hxT : x ∈ {x | Good ξ (rank (label x)) ∧ g (label x) ≤ posf x} := by
      refine ⟨hgood, le_of_not_gt (fun hlt => ?_)⟩
      have hsub : {y | y ∈ B ∧ label y = label x ∧ posf y < posf x} ⊆
          B \ {x | Good ξ (rank (label x)) ∧ g (label x) ≤ posf x} := by
        intro y hy
        refine ⟨hy.1, fun hyT => ?_⟩
        have hgy : g (label y) ≤ posf y := hyT.2
        rw [hy.2.1] at hgy
        exact absurd (lt_of_le_of_lt hgy (lt_trans hy.2.2 hlt)) (lt_irrefl _)
      have hle : #{y | y ∈ B ∧ label y = label x ∧ posf y < posf x} ≤
          #↥(B \ {x | Good ξ (rank (label x)) ∧ g (label x) ≤ posf x}) :=
        Cardinal.mk_le_mk_of_subset hsub
      have hltσ := hμσ
      exact absurd (lt_of_le_of_lt hpred (lt_of_le_of_lt hle hltσ)) (lt_irrefl σ)
    exact absurd (hg2 x hxY hgood) (not_lt.mpr hxT.2)

/-- 避让族存在（原文 §1 化归 + §3–§4）。 -/
theorem exists_avoidance (hκ : ℵ₀ ≤ #α) (hU : Uniform U)
    {ℬ : Set (Set α)} (hℬ : AlmostBase U ℬ) :
    ∃ 𝒞 : Set (Set α), #𝒞 ≤ #ℬ ∧ (∀ C ∈ 𝒞, C ∈ U) ∧
      ∀ Y : Set α, #Y < #α → ∃ C ∈ 𝒞, Disjoint C Y := by
  classical
  have hℬgt : #α < #ℬ := mk_almostBase_gt hκ hU hℬ
  by_cases hreg : ∀ (ι : Type) (f : ι → (#α).ord.ToType), #ι < #α →
      ∃ b, ∀ i, f i ≤ b
  · -- 正则情形：尾集
    obtain ⟨eα⟩ : Nonempty (α ≃ (#α).ord.ToType) :=
      Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType])
    refine ⟨range (fun β : (#α).ord.ToType => {x | β < eα x}), ?_, ?_, ?_⟩
    · calc #(range (fun β : (#α).ord.ToType => {x | β < eα x}))
          ≤ #((#α).ord.ToType) := Cardinal.mk_range_le
        _ = #α := Cardinal.mk_ord_toType _
        _ ≤ #ℬ := hℬgt.le
    · rintro C ⟨β, rfl⟩
      have hcompl : {x | β < eα x} = {x | eα x ≤ β}ᶜ := by
        ext x
        simp [not_le]
      show {x | β < eα x} ∈ U
      rw [hcompl]
      refine compl_mem_of_small hU (lt_of_le_of_lt ?_ (mk_Iic_lt hκ β))
      exact Cardinal.mk_le_of_injective
        (f := fun x : {x | eα x ≤ β} => (⟨eα x.1, x.2⟩ : Iic β))
        (fun x y h => Subtype.ext (eα.injective (Subtype.ext_iff.mp h)))
    · intro Y hY
      obtain ⟨b, hb⟩ := hreg ↥Y (fun y => eα y.1) hY
      refine ⟨{x | b < eα x}, ⟨b, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      intro x hx hxY
      exact absurd (hb ⟨x, hxY⟩) (not_le.mpr hx)
  · -- 奇异情形
    push Not at hreg
    obtain ⟨ι, f, hι, hf⟩ := hreg
    have hκlt : ℵ₀ < #α := by
      by_contra h
      have hα : #α = ℵ₀ := le_antisymm (le_of_not_gt h) hκ
      haveI : Finite ι := Cardinal.mk_lt_aleph0_iff.mp (hα ▸ hι)
      obtain ⟨b, hb⟩ := exists_bound_of_finite_stage hκ f
      obtain ⟨i, hi⟩ := hf b
      exact absurd (hb i) (not_le.mpr hi)
    haveI : Nonempty ι := by
      obtain ⟨i, -⟩ := hf (Ordinal.ToType.mk ⟨0, Cardinal.lt_ord.mpr (by
        rw [Ordinal.card_zero]
        exact aleph0_pos.trans_le hκ)⟩)
      exact ⟨i⟩
    set ξi : ι → Cardinal := fun i => max ℵ₀ (ordOf (f i)).card with hξidef
    have hξi : ∀ i, ℵ₀ ≤ ξi i := fun i => le_max_left _ _
    have hξiκ : ∀ i, ξi i < #α := fun i =>
      max_lt hκlt (Cardinal.lt_ord.mp (ordOf_lt (f i)))
    have hdesc : ∀ i, (∃ 𝒜 : (#α).ord.ToType → Set α, (∀ β, 𝒜 β ∈ U) ∧
          ∀ x, {β | x ∈ 𝒜 β}.Finite) ∨
        (∃ (ι' : Type) (label : α → ι') (rank : ι' → Cardinal)
          (posf : α → Ordinal), #ι' < #α ∧
          (∀ x, #{y | label y = label x} = rank (label x)) ∧
          (∀ x, rank (label x) < #α ∧ Normalized (ξi i) (rank (label x))) ∧
          (∀ x, posf x < (rank (label x)).ord) ∧
          (∀ x y, label y = label x → posf y = posf x → y = x) ∧
          ∀ g : ι' → Ordinal,
            (∀ x, Good (ξi i) (rank (label x)) →
              g (label x) < (rank (label x)).ord) →
            {x | Good (ξi i) (rank (label x)) ∧ g (label x) ≤ posf x} ∈ U) :=
      fun i => descent (hξi i) hκ f
        (fun b => by obtain ⟨j, hj⟩ := hf b; exact ⟨j, hj.le⟩) hU hι (hξiκ i)
    by_cases hcl2 : ∃ i : ι, ∃ 𝒜 : (#α).ord.ToType → Set α,
        (∀ β, 𝒜 β ∈ U) ∧ ∀ x, {β | x ∈ 𝒜 β}.Finite
    · obtain ⟨i, 𝒜, h𝒜mem, h𝒜fin⟩ := hcl2
      refine ⟨range 𝒜, ?_, ?_, ?_⟩
      · calc #(range 𝒜) ≤ #((#α).ord.ToType) := Cardinal.mk_range_le
          _ = #α := Cardinal.mk_ord_toType _
          _ ≤ #ℬ := hℬgt.le
      · rintro C ⟨β, rfl⟩
        exact h𝒜mem β
      · intro Y hY
        have hunion : #(⋃ y : Y, {β | y.1 ∈ 𝒜 β}) < #α := by
          refine lt_of_le_of_lt (mk_iUnion_le (b := ℵ₀) fun y => ?_)
            (mul_lt_of_lt hκ hY hκlt)
          exact (Cardinal.mk_lt_aleph0_iff.mpr
            (Set.finite_coe_iff.mpr (h𝒜fin y.1))).le
        obtain ⟨β, hβ⟩ : ∃ β, β ∉ ⋃ y : Y, {β | y.1 ∈ 𝒜 β} := by
          by_contra h
          push Not at h
          have hle : #((#α).ord.ToType) ≤ #(⋃ y : Y, {β | y.1 ∈ 𝒜 β}) := by
            calc #((#α).ord.ToType) = #(univ : Set (#α).ord.ToType) := by simp
              _ ≤ #(⋃ y : Y, {β | y.1 ∈ 𝒜 β}) :=
                  Cardinal.mk_le_mk_of_subset (fun β _ => h β)
          rw [Cardinal.mk_ord_toType] at hle
          exact absurd (lt_of_le_of_lt hle hunion) (lt_irrefl _)
        refine ⟨𝒜 β, ⟨β, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        intro x hx hxY
        exact hβ (mem_iUnion.mpr ⟨⟨x, hxY⟩, hx⟩)
    · have hcl2' : ∀ i : ι, ¬ ∃ 𝒜 : (#α).ord.ToType → Set α,
            (∀ β, 𝒜 β ∈ U) ∧ ∀ x, {β | x ∈ 𝒜 β}.Finite :=
          fun i h => hcl2 ⟨i, h⟩
      have hcl1 : ∀ i, ∃ (ι' : Type) (label : α → ι') (rank : ι' → Cardinal)
            (posf : α → Ordinal), #ι' < #α ∧
            (∀ x, #{y | label y = label x} = rank (label x)) ∧
            (∀ x, rank (label x) < #α ∧ Normalized (ξi i) (rank (label x))) ∧
            (∀ x, posf x < (rank (label x)).ord) ∧
            (∀ x y, label y = label x → posf y = posf x → y = x) ∧
            ∀ g : ι' → Ordinal,
              (∀ x, Good (ξi i) (rank (label x)) →
                g (label x) < (rank (label x)).ord) →
              {x | Good (ξi i) (rank (label x)) ∧ g (label x) ≤ posf x} ∈ U :=
        fun i => (hdesc i).resolve_left (hcl2' i)
      choose ι' label rank posf hι' hfiber hrank hposlt hposinj hterm using hcl1
      have hσexists : ∀ μ : Cardinal, μ < #α → ∃ σ, μ < σ ∧ σ < #α := by
        intro μ hμ
        by_contra h
        push Not at h
        have hsucc : Order.succ μ = #α :=
          le_antisymm (Order.succ_le_iff.mpr hμ)
            (h (Order.succ μ) (Order.lt_succ μ))
        obtain ⟨eα⟩ : Nonempty (α ≃ (#α).ord.ToType) :=
          Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType])
        have hunion : (univ : Set α) = ⋃ i, {x | eα x < f i} := by
          ext x
          constructor
          · intro _
            obtain ⟨i, hi⟩ := hf (eα x)
            exact mem_iUnion.mpr ⟨i, hi⟩
          · intro _
            exact mem_univ x
        have hle : #α ≤ #ι * μ := by
          calc #α = #(univ : Set α) := by simp
            _ = #(⋃ i, {x | eα x < f i}) := by rw [hunion]
            _ ≤ #ι * μ := mk_iUnion_le (fun i => by
                calc #{x | eα x < f i} ≤ #(Iio (f i)) :=
                      Cardinal.mk_le_of_injective
                        (f := fun x : {x | eα x < f i} =>
                          (⟨eα x.1, x.2⟩ : Iio (f i)))
                        (fun x y hxy => Subtype.ext
                          (eα.injective (Subtype.ext_iff.mp hxy)))
                  _ = (ordOf (f i)).card := mk_Iio_ord _
                  _ ≤ μ := by
                      have h1 : (ordOf (f i)).card < Order.succ μ := by
                        rw [hsucc]
                        exact Cardinal.lt_ord.mp (ordOf_lt (f i))
                      exact Order.lt_succ_iff.mp h1)
        exact absurd (lt_of_le_of_lt hle (mul_lt_of_lt hκ hι hμ)) (lt_irrefl _)
      have hfam : ∀ i, ∃ 𝒞 : Set (Set α), #𝒞 ≤ #ℬ ∧ (∀ C ∈ 𝒞, C ∈ U) ∧
          ∀ Y : Set α, #Y ≤ ξi i → ∃ C ∈ 𝒞, Disjoint C Y :=
        fun i => exists_avoidance_family_of_clause1 (hξi i) hκ hκlt (hξiκ i) hU
          (hι' i) (hfiber i) (hrank i) (hposlt i) (hposinj i) (hterm i) hℬ
          hσexists
      choose 𝒞 h𝒞card h𝒞mem h𝒞avoid using hfam
      refine ⟨⋃ i, 𝒞 i, ?_, ?_, ?_⟩
      · calc #(⋃ i, 𝒞 i) ≤ #ι * #ℬ := mk_iUnion_le h𝒞card
          _ = #ℬ := by
              rw [mul_comm]
              exact Cardinal.mul_eq_left (hκ.trans hℬgt.le)
                (hι.le.trans hℬgt.le) (by simp [Cardinal.mk_ne_zero_iff])
      · intro C hC
        obtain ⟨i, hCi⟩ := mem_iUnion.mp hC
        exact h𝒞mem i C hCi
      · intro Y hY
        obtain ⟨i, hi⟩ := hf (Ordinal.ToType.mk ⟨(#Y).ord, by
          show (#Y).ord < (#α).ord
          rw [Cardinal.lt_ord, Cardinal.card_ord]
          exact hY⟩)
        have hYξ : #Y ≤ ξi i := by
          refine le_trans ?_ (le_max_right _ _)
          have h1 : (#Y).ord ≤ ordOf (f i) := by
            have h2 : Ordinal.ToType.mk ⟨(#Y).ord, by
                show (#Y).ord < (#α).ord
                rw [Cardinal.lt_ord, Cardinal.card_ord]
                exact hY⟩ < f i := hi
            have h3 := ordOf_lt_iff.mpr h2
            simpa using h3.le
          calc #Y = (#Y).ord.card := (Cardinal.card_ord _).symm
            _ ≤ (ordOf (f i)).card := Ordinal.card_le_card h1
        obtain ⟨C, hC, hdisj⟩ := h𝒞avoid i Y hYξ
        exact ⟨C, mem_iUnion.mpr ⟨i, hC⟩, hdisj⟩

/-- 模小基可改造成精确基且基数不增。 -/
theorem exists_exactBase_of_almostBase (hκ : ℵ₀ ≤ #α) (hU : Uniform U)
    {ℬ : Set (Set α)} (hℬ : AlmostBase U ℬ) :
    ∃ ℰ : Set (Set α), ExactBase U ℰ ∧ #ℰ ≤ #ℬ := by
  classical
  obtain ⟨𝒞, h𝒞card, h𝒞mem, h𝒞avoid⟩ := exists_avoidance hκ hU hℬ
  have hℬgt : #α < #ℬ := mk_almostBase_gt hκ hU hℬ
  obtain ⟨C0, hC0, -⟩ := h𝒞avoid ∅ (by
    simp [aleph0_pos.trans_le hκ])
  refine ⟨range (fun p : ℬ × 𝒞 => p.1.1 ∩ p.2.1), ⟨?_, ?_⟩, ?_⟩
  · rintro E ⟨⟨⟨B, hB⟩, ⟨C, hC⟩⟩, rfl⟩
    exact inter_mem (hℬ.1 B hB) (h𝒞mem C hC)
  · intro A hA
    obtain ⟨B, hB, hsmall⟩ := hℬ.2 A hA
    obtain ⟨C, hC, hdisj⟩ := h𝒞avoid (B \ A) hsmall
    refine ⟨B ∩ C, ⟨⟨⟨B, hB⟩, ⟨C, hC⟩⟩, rfl⟩, fun x hx => ?_⟩
    by_contra hxA
    exact Set.disjoint_left.mp hdisj hx.2 ⟨hx.1, hxA⟩
  · calc #(range (fun p : ℬ × 𝒞 => p.1.1 ∩ p.2.1))
        ≤ #(ℬ × 𝒞) := Cardinal.mk_range_le
      _ = #ℬ * #𝒞 := by simp [Cardinal.mk_prod]
      _ = #ℬ := mul_eq_left (hκ.trans hℬgt.le) h𝒞card (by
          haveI : Nonempty 𝒞 := ⟨⟨C0, hC0⟩⟩
          simp [Cardinal.mk_ne_zero_iff])

/-- 主定理：一致超滤子的精确特征等于模小特征（Gitik 问题 4）。 -/
theorem chi_eq_chiStar (hκ : ℵ₀ ≤ #α) (hU : Uniform U) :
    chi U = chiStar U := by
  have hbdd : BddBelow {c : Cardinal | ∃ ℬ, AlmostBase U ℬ ∧ #ℬ = c} :=
    ⟨0, fun c _ => bot_le⟩
  have hbdd' : BddBelow {c : Cardinal | ∃ ℬ, ExactBase U ℬ ∧ #ℬ = c} :=
    ⟨0, fun c _ => bot_le⟩
  have hneStar : {c : Cardinal | ∃ ℬ, AlmostBase U ℬ ∧ #ℬ = c}.Nonempty :=
    ⟨#{A | A ∈ U}, {A | A ∈ U}, ⟨fun B hB => hB, fun A hA => ⟨A, hA, by simp [aleph0_pos.trans_le hκ]⟩⟩, rfl⟩
  have hne : {c : Cardinal | ∃ ℬ, ExactBase U ℬ ∧ #ℬ = c}.Nonempty :=
    ⟨#{A | A ∈ U}, {A | A ∈ U}, ⟨fun B hB => hB, fun A hA => ⟨A, hA, subset_rfl⟩⟩, rfl⟩
  apply le_antisymm
  · obtain ⟨ℬ, hℬ, hℬcard⟩ := csInf_mem hneStar
    obtain ⟨ℰ, hℰ, hℰcard⟩ := exists_exactBase_of_almostBase hκ hU hℬ
    calc chi U ≤ #ℰ := csInf_le hbdd' ⟨ℰ, hℰ, rfl⟩
      _ ≤ #ℬ := hℰcard
      _ = chiStar U := hℬcard
  · obtain ⟨ℬ, hℬ, hℬcard⟩ := csInf_mem hne
    have hℬalmost : AlmostBase U ℬ :=
      ⟨hℬ.1, fun A hA => by
        obtain ⟨B, hB, hBA⟩ := hℬ.2 A hA
        refine ⟨B, hB, ?_⟩
        have hdiff : B \ A = ∅ := diff_eq_empty.mpr hBA
        rw [hdiff]
        simp [aleph0_pos.trans_le hκ]⟩
    calc chiStar U ≤ #ℬ := csInf_le hbdd ⟨ℬ, hℬalmost, rfl⟩
      _ = chi U := hℬcard


end Gec
