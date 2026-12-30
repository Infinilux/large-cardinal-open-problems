import Mitchell.Answer

/-! # Both orientations of the two tree questions -/
namespace Mitchell
universe u v
variable {lam : V.{u}}

def Induced (lam : V.{u}) {P : Type v} (r : P → P → Prop) : Prop :=
  ∃ E : P → RankExtender lam,
    Function.Injective (fun s => (E s).code) ∧
    Function.Injective (fun s => (E s).crit) ∧
    ∀ s t, (E t).target (E s).code ↔ r s t

def ProperPrefix (s t : List Bool) : Prop := ∃ u, u ≠ [] ∧ t = s ++ u

theorem prefix_strict : Strict ProperPrefix where
  irrefl s := by
    rintro ⟨u, hu, e⟩
    have k := congrArg List.length e
    rw [List.length_append] at k
    exact hu (List.length_eq_zero_iff.mp (by omega))
  trans := by
    rintro a b c ⟨s, hs, rfl⟩ ⟨t, _, rfl⟩
    exact ⟨s ++ t, fun e => hs (List.append_eq_nil_iff.mp e).1, List.append_assoc ..⟩

def bits : List Bool → Nat
  | [] => 0
  | false :: s => 2 * bits s + 1
  | true :: s => 2 * bits s + 2

theorem bits_injective : Function.Injective bits := by
  intro a
  induction a with
  | nil =>
    rintro (_|⟨_|_,s⟩) h
    · rfl
    all_goals simp only [bits] at h; omega
  | cons x a ih =>
    intro b h
    cases b with
    | nil => cases x <;> simp only [bits] at h <;> omega
    | cons y b =>
      cases x <;> cases y <;> simp only [bits] at h
      · rw [ih (show bits a = bits b by omega)]
      · omega
      · omega
      · rw [ih (show bits a = bits b by omega)]

/-- Ben-Neria–Müller 5.1, on actual finite binary strings. -/
theorem question_5_1 (E₀ : RankExtender lam) :
    Induced lam ProperPrefix ∧ Induced lam (fun s t => ProperPrefix t s) :=
  ⟨from_one_extender E₀ ⟨bits,bits_injective⟩ prefix_strict,
    from_one_extender E₀ ⟨bits,bits_injective⟩ prefix_strict.dual⟩

/-- Ben-Neria–Müller 5.2. The restriction to tree orders is unnecessary. -/
theorem question_5_2 (E₀ : RankExtender lam) (r : Nat → Nat → Prop) (hr : Strict r) :
    Induced lam r ∧ Induced lam (fun s t => r t s) :=
  ⟨from_one_extender E₀ ⟨id, fun _ _ h => h⟩ hr,
    from_one_extender E₀ ⟨id, fun _ _ h => h⟩ hr.dual⟩

end Mitchell
