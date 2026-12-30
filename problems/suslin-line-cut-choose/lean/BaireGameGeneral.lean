import StationaryBaireGameLower
import StoneCechCutAndChoose

namespace BaireGames
open Set Function Cardinal Order CubeGames
open scoped Cardinal Topology
noncomputable section

section Transfer
variable {X Y I J : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [LinearOrder I] [LinearOrder J]

def pullStrategy {q : X→Y} (hq : Continuous q) (σ : Strategy Y J) : Strategy X J :=
  fun j h => ⟨q ⁻¹' (σ j h : Set Y),(σ j h).2.preimage hq⟩

lemma pulled_outcome {q : X→Y} (hq : Continuous q) (σ : Strategy Y J) (h : J→Bool) :
    outcome (pullStrategy hq σ) h=q ⁻¹' outcome σ h := by
  ext x
  constructor <;> intro hx j <;> specialize hx j
  · cases he : h j <;> simpa [he,pullStrategy] using hx
  · cases he : h j <;> simpa [he,pullStrategy] using hx

lemma pull_wins {q : X→Y} (hq : Continuous q) (hi : Injective q)
    {σ : Strategy Y J} {T : Set X} (hσ : WinsMembership σ (q '' T)) :
    WinsMembership (pullStrategy hq σ) T := by
  intro h
  rw [pulled_outcome]
  rcases hσ h with h₁|h₂
  · left
    intro x hx
    obtain ⟨y,hy,he⟩ := h₁ hx
    exact hi he ▸ hy
  · right
    intro x hx hxT
    exact h₂ hx ⟨x,hxT,rfl⟩

def extendStrategy {e : I→J} (he : StrictMono e) (σ : Strategy X I) : Strategy X J :=
  fun j past => by
    classical
    exact if h : j∈range e then
      σ h.choose (fun i=>past ⟨e i.1,(he i.2).trans_eq h.choose_spec⟩)
    else ⟨univ,isOpen_univ⟩

lemma extendStrategy_at {e : I→J} (he : StrictMono e) (σ : Strategy X I)
    (i : I) (past : {j : J // j<e i}→Bool) :
    extendStrategy he σ (e i) past =
      σ i (fun k=>past ⟨e k.1,he k.2⟩) := by
  classical
  unfold extendStrategy
  have h : e i∈range e := ⟨i,rfl⟩
  rw [dite_eq_left h]
  have h' : h.choose=i := he.injective h.choose_spec
  have dep : ∀ (k : I) (hk : e k=e i), k=i →
      σ k (fun t=>past ⟨e t.1,(he t.2).trans_eq hk⟩) =
      σ i (fun t=>past ⟨e t.1,he t.2⟩) := by
    intro k hk hki
    subst k
    rfl
  exact dep h.choose h.choose_spec h'

lemma extend_outcome {e : I→J} (he : StrictMono e) (σ : Strategy X I)
    (h : J→Bool) : outcome (extendStrategy he σ) h ⊆ outcome σ (h ∘ e) := by
  intro x hx i
  have hx' := hx (e i)
  change x ∈ (if h (e i) then (extendStrategy he σ (e i) _ : Set X)
    else (extendStrategy he σ (e i) _ : Set X)ᶜ) at hx'
  rw [extendStrategy_at] at hx'
  exact hx'

lemma extend_wins {e : I→J} (he : StrictMono e) {σ : Strategy X I} {T : Set X}
    (hσ : WinsMembership σ T) : WinsMembership (extendStrategy he σ) T := by
  intro h
  rcases hσ (h∘e) with h₁|h₂
  · exact Or.inl ((extend_outcome he σ h).trans h₁)
  · exact Or.inr ((extend_outcome he σ h).trans h₂)

lemma ordinal_extend_wins {α β : Ordinal.{0}} (h : β≤α)
    {σ : Strategy X β.ToType} {T : Set X} (hσ : WinsMembership σ T) :
    ∃ τ : Strategy X α.ToType,WinsMembership τ T := by
  have h' : Ordinal.type ((·<·) : β.ToType→β.ToType→Prop) ≤
      Ordinal.type ((·<·) : α.ToType→α.ToType→Prop) := by
    rw [Ordinal.type_toType,Ordinal.type_toType]
    exact h
  obtain ⟨e⟩ := Ordinal.type_le_iff'.1 h'
  have he : StrictMono e := fun _ _ hij => e.map_rel_iff.2 hij
  exact ⟨extendStrategy he σ,extend_wins he hσ⟩

end Transfer

section FiniteGames
variable {X : Type} [TopologicalSpace X] [Nonempty X]

lemma finite_opens_constant (T : Finset (Set X)) (hT : ∀U∈T,IsOpen U) :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ ∀U∈T,W⊆U ∨ W⊆Uᶜ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨univ,isOpen_univ,univ_nonempty,by simp⟩
  | @insert U T hnot IH =>
    obtain ⟨W,hW,hne,hw⟩ := IH (fun V hV=>hT V (Finset.mem_insert_of_mem hV))
    by_cases h : (W∩U).Nonempty
    · refine ⟨W∩U,hW.inter (hT _ (Finset.mem_insert_self _ _)),h,?_⟩
      intro V hV
      rcases Finset.mem_insert.1 hV with he|hV
      · exact Or.inl (he ▸ inter_subset_right)
      · exact (hw V hV).imp (inter_subset_left.trans) (inter_subset_left.trans)
    · refine ⟨W,hW,hne,?_⟩
      intro V hV
      rcases Finset.mem_insert.1 hV with he|hV
      · exact Or.inr (he ▸ fun x hx hu=>h ⟨x,hx,hu⟩)
      · exact hw V hV

lemma finite_game_lower {J : Type} [LinearOrder J] [WellFoundedLT J] [Finite J]
    {Y : Set X} (hmixed : ∀ W : Set X,IsOpen W → W.Nonempty →
      (W∩Y).Nonempty ∧ (W∩Yᶜ).Nonempty) (σ : Strategy X J) :
    ¬WinsMembership σ Y := by
  let D := Σ j : J, {i : J // i<j}→Bool
  let g : D→Set X := fun p=>σ p.1 p.2
  let T : Finset (Set X) := (Set.finite_range g).toFinset
  have hT : ∀ U∈T,IsOpen U := by
    intro U hU
    obtain ⟨p,rfl⟩ := (Set.Finite.mem_toFinset _).1 hU
    exact (σ p.1 p.2).2
  obtain ⟨W,hW,hne,hconstant⟩ := finite_opens_constant T hT
  obtain ⟨x,hx⟩ := hne
  let h := history σ x
  have hxout : x∈outcome σ h := history_outcome σ x
  have hWout : W⊆outcome σ h := by
    intro y hy j
    let U : Set X := σ j (fun i=>h i.1)
    have hU : U∈T := (Set.Finite.mem_toFinset _).2 ⟨⟨j,fun i=>h i.1⟩,rfl⟩
    have hx' := hxout j
    change x∈(if h j then U else Uᶜ) at hx'
    change y∈(if h j then U else Uᶜ)
    rcases hconstant U hU with hin|hout
    · cases he : h j with
      | true => exact hin hy
      | false =>
        have hnot : x∉U := by simpa [he] using hx'
        exact False.elim (hnot (hin hx))
    · cases he : h j with
      | true =>
        have hin' : x∈U := by simpa [he] using hx'
        exact False.elim ((hout hx) hin')
      | false => exact hout hy
  obtain ⟨⟨a,ha,haT⟩,⟨b,hb,hbT⟩⟩ := hmixed W hW ⟨x,hx⟩
  intro hw
  rcases hw h with hyes|hno
  · exact hbT (hyes (hWout hb))
  · exact hno (hWout ha) haT

end FiniteGames

section DiscreteProduct
variable {A : Type} [TopologicalSpace A] [DiscreteTopology A]

def eventuallyConst (a : A) : Set (ℕ→A) :=
  {x | ∃ n : ℕ,∀ k≥n,x k=a}

omit [DiscreteTopology A] in
lemma eventuallyConst_mixed {a b : A} (hab : a≠b) :
    ∀ W : Set (ℕ→A),IsOpen W → W.Nonempty →
      (W∩eventuallyConst a).Nonempty ∧ (W∩(eventuallyConst a)ᶜ).Nonempty := by
  intro W hW hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨n,hn⟩ := open_localized hW hx
  let y : ℕ→A := fun k=>if k<n then x k else a
  let z : ℕ→A := fun k=>if k<n then x k else b
  refine ⟨⟨y,hn _ (fun k hk=>by simp [y,hk]),
    ⟨n,fun k hk=>by simp [y,not_lt_of_ge hk]⟩⟩,
    ⟨z,hn _ (fun k hk=>by simp [z,hk]),?_⟩⟩
  rintro ⟨m,hm⟩
  have he := hm (max n m) (le_max_right _ _)
  simp only [z,ite_eq_right (not_lt_of_ge (le_max_left n m))] at he
  exact hab he.symm

/-- A separator family of size μ: encode one letter as μ bits and ask
all countably many coordinate/bit questions. -/
lemma product_upper {μ : Cardinal.{0}} (hm : ℵ₀≤μ) (hA : #A≤2^μ) :
    ∃ σ : Strategy (ℕ→A) μ.ord.ToType,WinsSeparation σ := by
  let J := μ.ord.ToType
  have hJ : #J=μ := by rw [Cardinal.mk_toType,Cardinal.card_ord]
  let e : A ↪ (J→Bool) := Classical.choice ((Cardinal.le_def _ _).1 (by
    rw [bitHistory_card,hJ]
    exact hA))
  let v : J ≃ ℕ×J := Classical.choice (Cardinal.eq.mp (by
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat,hJ,
      Cardinal.aleph0_mul_eq hm]))
  let σ : Strategy (ℕ→A) J := fun j _ =>
    ⟨{x | e (x (v j).1) (v j).2=true}, by
      change IsOpen ((fun x : ℕ→A => x (v j).1) ⁻¹' {a : A | e a (v j).2=true})
      exact (isOpen_discrete _).preimage (continuous_apply (v j).1)⟩
  refine ⟨σ,?_⟩
  intro h x hx y hy
  funext n
  apply e.injective
  funext k
  obtain ⟨j,hj⟩ := v.surjective (n,k)
  have hx' := hx j
  have hy' := hy j
  change x∈(if h j then {z | e (z (v j).1) (v j).2=true} else
    {z | e (z (v j).1) (v j).2=true}ᶜ) at hx'
  change y∈(if h j then {z | e (z (v j).1) (v j).2=true} else
    {z | e (z (v j).1) (v j).2=true}ᶜ) at hy'
  rw [hj] at hx' hy'
  cases he : h j with
  | false =>
    have h₁ : e (x n) k=false := by simpa [he,Bool.not_eq_true] using hx'
    have h₂ : e (y n) k=false := by simpa [he,Bool.not_eq_true] using hy'
    exact h₁.trans h₂.symm
  | true =>
    have h₁ : e (x n) k=true := by simpa [he] using hx'
    have h₂ : e (y n) k=true := by simpa [he] using hy'
    exact h₁.trans h₂.symm

end DiscreteProduct

end
end BaireGames
