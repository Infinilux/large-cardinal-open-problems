import Mathlib.ModelTheory.Fraisse
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Countable.Basic

open FirstOrder FirstOrder.Language MeasureTheory Set Filter
open scoped Classical ENNReal
namespace InvariantMeasureSeparator
noncomputable section
universe u v w

/-- Actual relational structure space, represented by the Boolean values
of all relation instances, including repeated arguments. -/
abbrev Atom (L : Language.{u,v}) (X : Type w) := Σ n : ℕ, L.Relations n × (Fin n → X)
abbrev Space (L : Language.{u,v}) (X : Type w) := Atom L X → Bool

def action {L : Language.{u,v}} {X : Type w} (e : Equiv.Perm X) (M : Space L X) : Space L X :=
  fun a => M ⟨a.1,a.2.1,e ∘ a.2.2⟩

theorem action_measurable {L : Language.{u,v}} {X : Type w} (e : Equiv.Perm X) :
    Measurable (action (L:=L) e) := Measurable.of_eval (fun _ => measurable_pi_apply _)

def Invariant {L : Language.{u,v}} {X : Type w} (μ : Measure (Space L X)) : Prop :=
  ∀ e : Equiv.Perm X, μ.map (action e) = μ

/-- Pair packets: the n-th packet contains n+1 pairs of disjoint blocks. -/
abbrev PacketIndex := Σ n : ℕ, Fin (n+1) × Bool
abbrev Labels (m : ℕ) := PacketIndex × Fin m

variable {L : Language.{u,v}} {X : Type w} {m k : ℕ}
variable (r : L.Relations k) (slot : Fin k → Fin m) (labels : Labels m ↪ X)

def block (n : ℕ) (i : Fin (n+1)) (b : Bool) : Fin m → X :=
  fun j => labels (⟨n,i,b⟩,j)

def bit (M : Space L X) (n : ℕ) (i : Fin (n+1)) (b : Bool) : Bool :=
  M ⟨k,r,block labels n i b ∘ slot⟩

def flip (s b : Bool) : Bool := if s then !b else b

@[simp] theorem flip_false (b : Bool) : flip false b = b := rfl

theorem flip_self (s b : Bool) : flip s (flip s b) = b := by cases s <;> cases b <;> rfl

def event (n : ℕ) (σ : Fin (n+1) → Bool) : Set (Space L X) :=
  {M | ∀ i b, bit r slot labels M n i b = flip (σ i) b}

def packet (n : ℕ) : Set (Space L X) := event r slot labels n (fun _ => false)

def Gamma : Set (Space L X) := {M | ∀ N : ℕ, ∃ n ≥ N, M ∈ packet r slot labels n}

theorem event_measurable (n : ℕ) (σ : Fin (n+1) → Bool) : MeasurableSet (event r slot labels n σ) := by
  have he : event r slot labels n σ =
      ⋂ i : Fin (n+1), ⋂ b : Bool, {M | bit r slot labels M n i b = flip (σ i) b} := by
    ext M; simp [event]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro b
  change MeasurableSet ((fun M : Space L X => M ⟨k,r,block labels n i b ∘ slot⟩) ⁻¹' {flip (σ i) b})
  exact (measurableSet_singleton _).preimage (measurable_pi_apply _)

theorem gamma_measurable : MeasurableSet (Gamma r slot labels) := by
  have he : Gamma r slot labels = ⋂ N : ℕ, ⋃ n : {n : ℕ // N ≤ n}, packet r slot labels n.val := by
    ext M
    simp [Gamma,Subtype.exists]
  rw [he]
  exact MeasurableSet.iInter (fun N => MeasurableSet.iUnion (fun n => event_measurable r slot labels n.val _))

/-- Any chosen direction flips on a finite packet are induced by an
actual permutation of the vertex domain (possibly uncountable). -/
theorem flip_permutation (n : ℕ) (σ : Fin (n+1) → Bool) :
    ∃ e : Equiv.Perm X, ∀ i b j, e (block labels n i b j) = block labels n i (flip (σ i) b) j := by
  let ι := (Fin (n+1) × Bool) × Fin m
  let f : ι → X := fun p => block labels n p.1.1 p.1.2 p.2
  let g : ι → X := fun p => block labels n p.1.1 (flip (σ p.1.1) p.1.2) p.2
  have hf : Function.Injective f := by
    rintro ⟨⟨i,b⟩,j⟩ ⟨⟨i',b'⟩,j'⟩ h
    have h' := labels.injective h
    simp at h'
    rcases h' with ⟨⟨h1,h2⟩,h3⟩
    subst i'; subst b'; subst j'; rfl
  have hg : Function.Injective g := by
    rintro ⟨⟨i,b⟩,j⟩ ⟨⟨i',b'⟩,j'⟩ h
    have h' := labels.injective h
    simp at h'
    rcases h' with ⟨⟨h1,h2⟩,h3⟩
    subst i'; subst j'
    have he := congrArg (flip (σ i)) h2
    simp only [flip_self] at he
    subst b'; rfl
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨e,fun i b j => he ((i,b),j)⟩

theorem event_preimage (n : ℕ) (σ : Fin (n+1) → Bool) (e : Equiv.Perm X)
    (he : ∀ i b j, e (block labels n i b j) = block labels n i (flip (σ i) b) j) :
    action (L:=L) e ⁻¹' packet r slot labels n = event r slot labels n σ := by
  have hbit (M : Space L X) (i : Fin (n+1)) (b : Bool) :
      bit r slot labels (action e M) n i b = bit r slot labels M n i (flip (σ i) b) := by
    unfold bit action
    congr 2
    change (r,e ∘ block labels n i b ∘ slot) = (r,block labels n i (flip (σ i) b) ∘ slot)
    have hh : e ∘ block labels n i b ∘ slot = block labels n i (flip (σ i) b) ∘ slot :=
      funext (fun j => he i b (slot j))
    rw [hh]
  ext M
  change (∀ i b, bit r slot labels (action e M) n i b = flip false b) ↔
    (∀ i b, bit r slot labels M n i b = flip (σ i) b)
  simp only [hbit,flip_false]
  constructor
  · intro h i b
    simpa only [flip_self] using h i (flip (σ i) b)
  · intro h i b
    simpa only [flip_self] using h i (flip (σ i) b)

theorem event_disjoint (n : ℕ) : Pairwise (Function.onFun Disjoint (event r slot labels n)) := by
  intro σ τ hne
  apply Set.disjoint_left.mpr
  intro M hσ hτ
  apply hne
  funext i
  have h1 := hσ i false
  have h2 := hτ i false
  have he := h1.symm.trans h2
  cases hσi : σ i <;> cases hτi : τ i <;> simp_all [flip]

theorem event_same_measure (μ : Measure (Space L X)) (hμ : Invariant μ) (n : ℕ) (σ : Fin (n+1) → Bool) :
    μ (event r slot labels n σ) = μ (packet r slot labels n) := by
  obtain ⟨e,he⟩ := flip_permutation labels n σ
  rw [← event_preimage r slot labels n σ e he]
  have hh := Measure.map_apply (μ:=μ) (s:=packet r slot labels n) (action_measurable e) (event_measurable r slot labels n _)
  rw [← hh,hμ e]

theorem packet_measure_bound (μ : Measure (Space L X)) [IsProbabilityMeasure μ] (hμ : Invariant μ)
    (n : ℕ) : μ (packet r slot labels n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  have hle : μ (⋃ σ : Fin (n+1) → Bool, event r slot labels n σ) ≤ 1 := by
    calc _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
         _ = 1 := measure_univ
  rw [measure_iUnion (event_disjoint r slot labels n) (event_measurable r slot labels n)] at hle
  have hm := event_same_measure r slot labels μ hμ n
  simp only [hm,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hle
  have hpos : (2:ℝ≥0∞)^n ≠ 0 := by positivity
  have hfin : (2:ℝ≥0∞)^n ≠ ∞ := by simp
  have hle' : μ (packet r slot labels n) * (2:ℝ≥0∞)^n ≤ 1 := by
    apply le_trans _ hle
    rw [mul_comm]
    gcongr <;> norm_num
  rw [← ENNReal.inv_pow, ← one_div]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin)).mpr hle'

theorem gamma_null (μ : Measure (Space L X)) [IsProbabilityMeasure μ] (hμ : Invariant μ) :
    μ (Gamma r slot labels) = 0 := by
  have hs : (∑' n, μ (packet r slot labels n)) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (tsum_le_tsum (packet_measure_bound r slot labels μ hμ))
    rw [ENNReal.tsum_geometric]
    norm_num
  have h := ae_eventually_notMem (μ:=μ) hs
  have h' : ∀ᵐ M ∂μ, M ∉ Gamma r slot labels := h.mono (fun M hM hG => by
    obtain ⟨N,hN⟩ := eventually_atTop.mp hM
    obtain ⟨n,hn,hp⟩ := hG N
    exact hN n hn hp)
  simpa using ae_iff.mp h'

#print axioms flip_permutation
#print axioms gamma_measurable
#print axioms gamma_null
end
end InvariantMeasureSeparator
