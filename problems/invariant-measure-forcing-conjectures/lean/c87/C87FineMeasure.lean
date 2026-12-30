import C87GroundTests

open FirstOrder FirstOrder.Language CategoryTheory Set MeasureTheory Filter
open scoped Classical ENNReal
namespace InvariantMeasureSeparator
namespace Fine
noncomputable section
universe u v w z
variable {Y : Type z} [MeasurableSpace Y]
/-- The positive measurable-set presentation of random forcing, ordered by
inclusion. Passing to equality modulo null sets gives the measure algebra. -/
abbrev Positive (μ : Measure Y) := {A : Set Y // MeasurableSet A ∧ 0<μ A}

def RandomDense (μ : Measure Y) (D : Set (Positive μ)) : Prop :=
  ∀ p : Positive μ, ∃ q : Positive μ, q.val ⊆ p.val ∧ q∈D

def RandomMeets (μ : Measure Y) (G : Set (Positive μ)) : Prop :=
  ∀ D, RandomDense μ D → ∃ p∈G, p∈D

def RandomDirected (μ : Measure Y) (G : Set (Positive μ)) : Prop :=
  ∀ p∈G, ∀ q∈G, ∃ r∈G, r.val⊆p.val ∧ r.val⊆q.val

def Reads {μ : Measure Y} (G : Set (Positive μ)) (A : Set Y) : Prop :=
  ∃ p∈G, p.val⊆A

/-- Dense two-way Boolean decisions are made by any random generic. -/
theorem complement_decisions_dense (μ : Measure Y) (A : Set Y) (ha : MeasurableSet A) :
    RandomDense μ {p | p.val⊆A ∨ p.val⊆Aᶜ} := by
  intro p
  by_cases h : 0<μ (p.val ∩ A)
  · exact ⟨⟨p.val∩A,p.property.1.inter ha,h⟩,Set.inter_subset_left,Or.inl Set.inter_subset_right⟩
  · have hzero : μ (p.val∩A)=0 := le_antisymm (not_lt.mp h) bot_le
    have hunion : p.val = (p.val∩A) ∪ (p.val∩Aᶜ) := by ext x; simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_compl_iff]; tauto
    have hl := measure_union_le (μ:=μ) (p.val∩A) (p.val∩Aᶜ)
    rw [← hunion,hzero,zero_add] at hl
    exact ⟨⟨p.val∩Aᶜ,p.property.1.inter ha.compl,p.property.2.trans_le hl⟩,
      Set.inter_subset_left,Or.inr Set.inter_subset_right⟩

theorem read_disjoint {μ : Measure Y} {G : Set (Positive μ)}
    (hd : RandomDirected μ G) {A B : Set Y} (hab : Disjoint A B) (ha : Reads G A) : ¬Reads G B := by
  rintro ⟨q,hq,hqB⟩
  obtain ⟨p,hp,hpA⟩ := ha
  obtain ⟨r,_,hrp,hrq⟩ := hd p hp q hq
  have he : r.val=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx =>
    Set.disjoint_left.mp hab (hpA (hrp hx)) (hqB (hrq hx)))
  have hpos := r.property.2
  rw [he,measure_empty] at hpos
  exact (lt_irrefl 0) hpos

theorem read_compl {μ : Measure Y} {G : Set (Positive μ)}
    (hm : RandomMeets μ G) (hd : RandomDirected μ G) (A : Set Y) (ha : MeasurableSet A) :
    Reads G Aᶜ ↔ ¬Reads G A := by
  constructor
  · exact read_disjoint hd (Set.disjoint_left.mpr (fun _ h₁ h₂ => h₁ h₂))
  · intro hn
    obtain ⟨p,hp,h⟩ := hm _ (complement_decisions_dense μ A ha)
    rcases h with h|h
    · exact (hn ⟨p,hp,h⟩).elim
    · exact ⟨p,hp,h⟩

/-- Countable disjunction decisions: either one named disjunct is forced,
or their entire union is excluded. This is a dense set of conditions. -/
theorem union_decisions_dense (μ : Measure Y) (f : ℕ → Set Y)
    (hf : ∀ n, MeasurableSet (f n)) :
    RandomDense μ {p | (∃ n, p.val⊆f n) ∨ p.val⊆(⋃n,f n)ᶜ} := by
  intro p
  by_cases h : ∃ n, 0 < μ (p.val ∩ f n)
  · obtain ⟨n,hn⟩ := h
    exact ⟨⟨p.val∩f n,p.property.1.inter (hf n),hn⟩,Set.inter_subset_left,Or.inl ⟨n,Set.inter_subset_right⟩⟩
  · have hz (n : ℕ) : μ (p.val∩f n)=0 := le_antisymm (not_lt.mp (fun hp => h ⟨n,hp⟩)) bot_le
    have hzu : μ (p.val∩⋃n,f n)=0 := by
      rw [Set.inter_iUnion]
      exact le_antisymm ((measure_iUnion_le _).trans (by simp [hz])) bot_le
    have hu : p.val = (p.val∩⋃n,f n) ∪ (p.val∩(⋃n,f n)ᶜ) := by
      ext x; simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_compl_iff]; tauto
    have hl := measure_union_le (μ:=μ) (p.val∩⋃n,f n) (p.val∩(⋃n,f n)ᶜ)
    rw [← hu,hzu,zero_add] at hl
    exact ⟨⟨p.val∩(⋃n,f n)ᶜ,p.property.1.inter (MeasurableSet.iUnion hf).compl,p.property.2.trans_le hl⟩,
      Set.inter_subset_left,Or.inr Set.inter_subset_right⟩

theorem read_union {μ : Measure Y} {G : Set (Positive μ)}
    (hm : RandomMeets μ G) (hd : RandomDirected μ G) (f : ℕ → Set Y)
    (hf : ∀ n, MeasurableSet (f n)) : Reads G (⋃n,f n) ↔ ∃ n, Reads G (f n) := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := hm _ (union_decisions_dense μ f hf)
    rcases he with ⟨n,hn⟩ | hn
    · exact ⟨n,p,hp,hn⟩
    · have hdis : Disjoint (⋃ n, f n) (⋃n,f n)ᶜ := Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂ h₁)
      exact (read_disjoint hd hdis h ⟨p,hp,hn⟩).elim
  · rintro ⟨n,p,hp,hn⟩
    exact ⟨p,hp,hn.trans (Set.subset_iUnion f n)⟩

/-- Measure-algebra ordering of positive measurable representatives. -/
def ModLE (μ : Measure Y) (p q : Positive μ) : Prop := μ (p.val \ q.val)=0

def ModDense (μ : Measure Y) (D : Set (Positive μ)) : Prop :=
  ∀ p : Positive μ, ∃ q : Positive μ, ModLE μ q p ∧ q∈D

def ModMeets (μ : Measure Y) (G : Set (Positive μ)) : Prop :=
  ∀ D, ModDense μ D → ∃ p∈G, p∈D

def ModDirected (μ : Measure Y) (G : Set (Positive μ)) : Prop :=
  ∀ p∈G, ∀ q∈G, ∃ r∈G, ModLE μ r p ∧ ModLE μ r q

def ModSaturated (μ : Measure Y) (G : Set (Positive μ)) : Prop :=
  ∀ p∈G, ∀ q : Positive μ, ModLE μ p q → ModLE μ q p → q∈G

/-- A dense family in the positive-set presentation is also dense in the
measure-algebra ordering. -/
theorem mod_meets_random {μ : Measure Y} {G : Set (Positive μ)} (h : ModMeets μ G) :
    RandomMeets μ G := by
  intro D hd
  apply h D
  intro p
  obtain ⟨q,hq,hD⟩ := hd p
  exact ⟨q,by simp [ModLE,Set.sdiff_eq_empty.mpr hq],hD⟩

/-- Pull back a measure-algebra directed family through equivalence modulo
null sets. The lifted family is directed for actual inclusion. -/
theorem mod_directed_random {μ : Measure Y} {G : Set (Positive μ)}
    (hd : ModDirected μ G) (hs : ModSaturated μ G) : RandomDirected μ G := by
  intro p hp q hq
  obtain ⟨r,hr,hp',hq'⟩ := hd p hp q hq
  let A := r.val ∩ p.val ∩ q.val
  have hz : μ (r.val \ A) = 0 := by
    have hsub : r.val \ A ⊆ (r.val \ p.val) ∪ (r.val \ q.val) := by
      intro x hx
      simp only [A,Set.mem_sdiff,Set.mem_inter_iff,Set.mem_union] at *
      tauto
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hp',hq',zero_add]))) bot_le
  have hpos : 0<μ A := by
    have he : r.val = (r.val \ A) ∪ A := by
      ext x
      simp only [A,Set.mem_sdiff,Set.mem_inter_iff,Set.mem_union]
      tauto
    have hle := measure_union_le (μ:=μ) (r.val\A) A
    rw [← he,hz,zero_add] at hle
    exact r.property.2.trans_le hle
  let s : Positive μ := ⟨A,(r.property.1.inter p.property.1).inter q.property.1,hpos⟩
  have hr's : ModLE μ r s := hz
  have hsr : ModLE μ s r := by
    have hsub : s.val⊆r.val := fun _ hx => hx.1.1
    simp [ModLE,Set.sdiff_eq_empty.mpr hsub]
  exact ⟨s,hs r hr s hr's hsr,fun _ hx => hx.1.2,fun _ hx => hx.2⟩

theorem read_compl_local {μ : Measure Y} {G : Set (Positive μ)} (hd : RandomDirected μ G)
    (A : Set Y) (hdec : ∃ p∈G, p.val⊆A ∨ p.val⊆Aᶜ) : Reads G Aᶜ ↔ ¬Reads G A := by
  have hdis : Disjoint Aᶜ A := Set.disjoint_left.mpr (fun _ h1 h2 => h1 h2)
  constructor
  · exact read_disjoint hd hdis
  · intro hn
    obtain ⟨p,hp,h⟩ := hdec
    rcases h with h|h
    · exact (hn ⟨p,hp,h⟩).elim
    · exact ⟨p,hp,h⟩

theorem read_union_local {μ : Measure Y} {G : Set (Positive μ)} (hd : RandomDirected μ G)
    (f : ℕ → Set Y) (hdec : ∃ p∈G, (∃ n, p.val⊆f n) ∨ p.val⊆(⋃n,f n)ᶜ) :
    Reads G (⋃n,f n) ↔ ∃ n, Reads G (f n) := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := hdec
    rcases he with ⟨n,hn⟩ | hn
    · exact ⟨n,p,hp,hn⟩
    · have hdis : Disjoint (⋃ n, f n) (⋃n,f n)ᶜ := Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂ h₁)
      exact (read_disjoint hd hdis h ⟨p,hp,hn⟩).elim
  · rintro ⟨n,p,hp,hn⟩
    exact ⟨p,hp,hn.trans (Set.subset_iUnion f n)⟩


variable {L : Language.{u,v}} {X : Type w}
variable (read : Y → Space L X)

/-- Code-specific decision tests in the full source measurable space,
not merely the countable-cylinder subalgebra. -/
def codeTests (μ : Measure Y) : Code L X → Set (Set (Positive μ))
  | .empty => ∅
  | .atom _ => ∅
  | .compl c => insert {p | p.val ⊆ read ⁻¹' denote c ∨ p.val ⊆ (read ⁻¹' denote c)ᶜ} (codeTests μ c)
  | .union f => insert {p | (∃ n, p.val ⊆ read ⁻¹' denote (f n)) ∨ p.val ⊆ (⋃ n, read ⁻¹' denote (f n))ᶜ}
      (⋃ n, codeTests μ (f n))

theorem codeTests_countable (μ : Measure Y) (c : Code L X) : (codeTests read μ c).Countable := by
  induction c with
  | empty => exact Set.countable_empty
  | atom _ => exact Set.countable_empty
  | compl c ih => exact ih.insert _
  | union f ih => exact (Set.countable_iUnion ih).insert _

theorem codeTests_random_dense (μ : Measure Y) (hf : Measurable read) (c : Code L X) :
    ∀ D∈codeTests read μ c, RandomDense μ D := by
  induction c with
  | empty => simp [codeTests]
  | atom _ => simp [codeTests]
  | compl c ih =>
      intro D hD
      rcases Set.mem_insert_iff.mp hD with rfl|hD
      · exact complement_decisions_dense μ (read ⁻¹' denote c) ((code_measurable c).preimage hf)
      · exact ih _ hD
  | union f ih =>
      intro D hD
      rcases Set.mem_insert_iff.mp hD with rfl|hD
      · exact union_decisions_dense μ (fun n => read ⁻¹' denote (f n)) (fun n => (code_measurable (f n)).preimage hf)
      · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hD
        exact ih n D hn

theorem codeTests_mod_dense (μ : Measure Y) (hf : Measurable read) (c : Code L X) :
    ∀ D∈codeTests read μ c, ModDense μ D := by
  intro D hD p
  obtain ⟨q,hq,he⟩ := codeTests_random_dense read μ hf c D hD p
  exact ⟨q,by simp [ModLE,Set.sdiff_eq_empty.mpr hq],he⟩

def randomReadout {μ : Measure Y} (G : Set (Positive μ)) : Space L X :=
  fun a => decide (Reads G (read ⁻¹' {M | M a=true}))

/-- Random evaluation with the entire fine σ-algebra as forcing
conditions and only the single ground code's dense decisions. -/
theorem local_code_read {μ : Measure Y} {G : Set (Positive μ)}
    (hd : RandomDirected μ G) (c : Code L X) (hm : ∀ D∈codeTests read μ c, ∃ p∈G, p∈D) :
    randomReadout read G ∈ denote c ↔ Reads G (read ⁻¹' denote c) := by
  induction c with
  | empty =>
      change randomReadout read G ∈ (∅ : Set (Space L X)) ↔ Reads G (read ⁻¹' ∅)
      rw [Set.preimage_empty]
      apply iff_of_false (Set.notMem_empty _)
      rintro ⟨p,_,hp⟩
      have hpos := p.property.2
      rw [Set.subset_empty_iff.mp hp,measure_empty] at hpos
      exact (lt_irrefl 0) hpos
  | atom a => simp [randomReadout,denote]
  | compl c ih =>
      have hdec := hm _ (Set.mem_insert _ _)
      have hsub (D) (h : D∈codeTests read μ c) := hm D (Set.mem_insert_of_mem _ h)
      change randomReadout read G ∈ (denote c)ᶜ ↔ Reads G (read ⁻¹' (denote c)ᶜ)
      rw [Set.preimage_compl,read_compl_local hd _ hdec]
      exact not_congr (ih hsub)
  | union f ih =>
      have hdec := hm _ (Set.mem_insert _ _)
      have hsub (n) (D) (h : D∈codeTests read μ (f n)) := hm D
        (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨n,h⟩))
      change randomReadout read G ∈ ⋃n,denote (f n) ↔ Reads G (read ⁻¹' (⋃n,denote (f n)))
      rw [Set.preimage_iUnion,read_union_local hd _ hdec]
      simp only [Set.mem_iUnion,ih _ (hsub _)]

theorem avoid_code_local {μ : Measure Y} {G : Set (Positive μ)}
    (hd : RandomDirected μ G) (c : Code L X) (hm : ∀ D∈codeTests read μ c, ∃ p∈G,p∈D)
    (hc : μ (read ⁻¹' denote c)=0) : randomReadout read G ∉ denote c := by
  intro h
  obtain ⟨p,_,hp⟩ := (local_code_read read hd c hm).mp h
  exact (not_le_of_gt p.property.2) ((measure_mono (μ:=μ) hp).trans_eq hc)

/-- Upward closure of the lifted source measure-algebra filter. -/
def ModUpward (μ : Measure Y) (G : Set (Positive μ)) : Prop :=
  ∀ p∈G, ∀ q : Positive μ, ModLE μ p q → q∈G

/-- Existence of a stronger positive condition is exactly membership of
the given positive event in an upward-closed generic filter. -/
theorem reads_iff_member {μ : Measure Y} {G : Set (Positive μ)}
    (hu : ModUpward μ G) (A : Set Y) (hA : MeasurableSet A) :
    Reads G A ↔ ∃ q∈G, q.val=A := by
  constructor
  · rintro ⟨p,hp,hsub⟩
    let q : Positive μ := ⟨A,hA,p.property.2.trans_le (measure_mono hsub)⟩
    have hpq : ModLE μ p q := by simp [ModLE,q,Set.sdiff_eq_empty.mpr hsub]
    exact ⟨q,hu p hp q hpq,rfl⟩
  · rintro ⟨q,hq,he⟩
    exact ⟨q,hq,he.le⟩

/-- Source atomic truth is membership of its atom-cylinder in the
measure-algebra filter, not an independent valuation assumption. -/
theorem random_atom_membership {μ : Measure Y} {G : Set (Positive μ)}
    (hf : Measurable read) (hu : ModUpward μ G) (a : Atom L X) :
    randomReadout read G a=true ↔ ∃ q∈G, q.val=read ⁻¹' {M | M a=true} := by
  simpa [randomReadout] using reads_iff_member hu (read ⁻¹' {M | M a=true})
    ((code_measurable (.atom a)).preimage hf)

/-- Exact code membership semantics in the source generic. -/
theorem random_code_membership {μ : Measure Y} {G : Set (Positive μ)}
    (hf : Measurable read) (hu : ModUpward μ G) (hd : ModDirected μ G) (hs : ModSaturated μ G)
    (c : Code L X) (hm : ∀ D∈codeTests read μ c, ∃ p∈G,p∈D) :
    randomReadout read G ∈ denote c ↔ ∃ q∈G, q.val=read ⁻¹' denote c :=
  (local_code_read read (mod_directed_random hd hs) c hm).trans
    (reads_iff_member hu (read ⁻¹' denote c) ((code_measurable c).preimage hf))

/-- The measurable restriction of an invariant fine-space measure is
invariant. For the source, Y is the κ-Borel structure space and read is
identity into the ordinary product measurable space. -/
theorem invariant_restriction {μ : Measure Y} (hf : Measurable read)
    (lift : Equiv.Perm X → Y → Y) (hl : ∀ e, Measurable (lift e))
    (he : ∀ e, read ∘ lift e = action e ∘ read) (hμ : ∀ e, μ.map (lift e)=μ) :
    Invariant (μ.map read) := by
  intro e
  rw [Measure.map_map (action_measurable e) hf,←he e,←Measure.map_map hf (hl e),hμ e]

end
end Fine

noncomputable section
universe u v w z
variable {L : Language.{u,v}} {X : Type w} [L.IsRelational] [Infinite X]

/-- Uniform formulation of C8.7 including random forcing on every finer
measurable structure space. The one code is chosen before the measure,
fine measurable space or the generic filter. -/
theorem conjecture87_full (K : Class L) (hh : HP K) (hj : JEP K) (hs : SAP K) (hnt : ¬Trivial K) :
    ∃ (c : Code L X) (D : ℕ → Set (Condition K X)),
      (∀ N, CohenDense (D N)) ∧
      (∀ G : Set (Condition K X), CohenDirected G → (∀ N, ∃ p∈G, p∈D N) → cohenReadout G ∈ denote c) ∧
      (∀ (Y : Type z) [MeasurableSpace Y] (read : Y → Space L X) (μ : Measure Y),
        Measurable read → IsProbabilityMeasure μ → Invariant (μ.map read) →
        μ (read ⁻¹' denote c)=0 ∧
        (Fine.codeTests read μ c).Countable ∧
        (∀ E∈Fine.codeTests read μ c, Fine.ModDense μ E) ∧
        ∀ G : Set (Fine.Positive μ), Fine.ModDirected μ G → Fine.ModSaturated μ G →
          (∀ E∈Fine.codeTests read μ c, ∃ p∈G,p∈E) → Fine.randomReadout read G ∉ denote c) := by
  obtain ⟨c,D,hD,hC,hnull,_⟩ := conjecture87 (X:=X) K hh hj hs hnt
  refine ⟨c,D,hD,hC,?_⟩
  intro Y inst read μ hf hprob hinv
  have hprob' : IsProbabilityMeasure (μ.map read) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 hprob
  have hzero := hnull (μ.map read) hprob' hinv
  rw [Measure.map_apply hf (code_measurable c)] at hzero
  exact ⟨hzero,Fine.codeTests_countable read μ c,Fine.codeTests_mod_dense read μ hf c,
    fun G hd hsat hmeet => Fine.avoid_code_local read (Fine.mod_directed_random hd hsat) c hmeet hzero⟩

#print axioms Fine.invariant_restriction
#print axioms Fine.local_code_read
#print axioms Fine.random_atom_membership
#print axioms Fine.random_code_membership
#print axioms conjecture87_full
end
end InvariantMeasureSeparator
