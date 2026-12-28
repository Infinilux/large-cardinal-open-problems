import KiharaNgSolecki
import Mathlib.SetTheory.Cardinal.SchroederBernstein

namespace KiharaNg
open Set
open Classical
universe v

noncomputable def omegaCode : Omega ≃ ℕ := by
  let f := (Countable.exists_injective_nat Omega).choose
  have hf : Function.Injective f := (Countable.exists_injective_nat Omega).choose_spec
  exact Classical.choice (Function.Embedding.antisymm ⟨f,hf⟩ ⟨omegaBit,omegaBit_injective⟩)

noncomputable def finiteIdeal : IdealOn ℕ where
  small := Set.Finite
  finite := fun h => h
  mono := fun h hB => hB.subset h
  union := Set.Finite.union
  proper := Set.infinite_univ

/-- A two-level query suffices for every ideal that extends the finite
ideal on a countably infinite base. The proof uses the actual Rado
random graph and the same fixed embedding for every requested output. -/
theorem random_below_countable_ideal {β : Type v} (J : IdealOn β) (e : β ≃ ℕ)
    (G : SimpleGraph ℕ) (hG : Rado G) : GameReduce (randomIdeal G hG) J := by
  classical
  let code : PrefixCode β ℕ := {
    stop := {s | s.length=2}
    out := fun s => match s with | [a,b] => rowEmbedding hG (e a,e b) | _ => 0
    antichain := by
      intro s hs t ht hp
      exact hp.eq_of_length (hs.trans ht.symm) }
  refine ⟨code,?_⟩
  intro A hA
  have hsmall : RandomSmall G Aᶜ := hA
  have hs := random_preimage_rowSmall hG hsmall
  let B := rowEmbedding hG ⁻¹' Aᶜ
  let Good : Set β := {a | (RowSection B (e a)).Finite}
  have goodBig : Big J Good := J.finite (by
    have hh : Goodᶜ = e ⁻¹' {i | ¬ (RowSection B i).Finite} := rfl
    rw [hh]
    exact hs.preimage e.injective.injOn)
  let Next : β → Set β := fun a => {b | rowEmbedding hG (e a,e b)∈A}
  have nextBig (a : β) (ha : a ∈ Good) : Big J (Next a) := J.finite (by
    have hh : (Next a)ᶜ = e ⁻¹' RowSection B (e a) := rfl
    rw [hh]
    exact ha.preimage e.injective.injOn)
  let p : List β → Set β := fun s => match s with
    | [] => Good
    | [a] => if a∈Good then Next a else univ
    | _ => univ
  have hp : ∀ s, Big J (p s) := by
    intro s
    obtain _ | ⟨a,_|⟨b,s⟩⟩ := s
    · exact goodBig
    · by_cases ha : a∈Good
      · simpa [p,ha] using nextBig a ha
      · simpa [p,ha] using big_univ J
    · exact big_univ J
  refine ⟨policyTree J p hp,?_⟩
  intro x hx
  have h0 := branch_policy hx 0
  have hxgood : x 0 ∈ Good := by simpa [p] using h0
  have h1 := branch_policy hx 1
  have hxnext : x 1 ∈ Next (x 0) := by
    rw [show pref x 1 = [x 0] by simp [prefix_succ]] at h1
    simpa [p,hxgood] using h1
  refine ⟨2,by simp [code],?_⟩
  have hp2 : pref x 2 = [x 0,x 1] := by rw [show 2=1+1 by decide,prefix_succ,prefix_succ]; simp
  simpa [code,hp2,Next] using hxnext

/-- The exact affirmative answer to Problem 5; the two-step strategy
is on the actual countable set of measure-half clopens. -/
theorem random_game_below_solecki (G : SimpleGraph ℕ) (hG : Rado G) :
    GameReduce (randomIdeal G hG) soleckiIdeal :=
  random_below_countable_ideal soleckiIdeal omegaCode G hG

theorem random_game_below_finite (G : SimpleGraph ℕ) (hG : Rado G) :
    GameReduce (randomIdeal G hG) finiteIdeal :=
  random_below_countable_ideal finiteIdeal (Equiv.refl ℕ) G hG

theorem finite_game_below_random (G : SimpleGraph ℕ) (hG : Rado G) :
    GameReduce finiteIdeal (randomIdeal G hG) :=
  katetov_game ⟨id,fun _ h => (randomIdeal G hG).finite h⟩

theorem finite_game_below_solecki : GameReduce finiteIdeal soleckiIdeal :=
  katetov_game ⟨omegaCode,fun _ h => soleckiIdeal.finite (h.preimage omegaCode.injective.injOn)⟩

end KiharaNg

#print axioms KiharaNg.random_game_below_solecki
