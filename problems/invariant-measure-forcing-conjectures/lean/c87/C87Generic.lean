import C87Code

open FirstOrder FirstOrder.Language CategoryTheory Set MeasureTheory Filter
open scoped Classical ENNReal
namespace InvariantMeasureSeparator
noncomputable section
universe u v w
variable {L : Language.{u,v}} {X : Type w}

/-- The positive measurable-set presentation of random forcing, ordered by
inclusion. Passing to equality modulo null sets gives the measure algebra. -/
abbrev Positive (μ : Measure (Space L X)) := {A : Set (Space L X) // MeasurableSet A ∧ 0<μ A}

def RandomDense (μ : Measure (Space L X)) (D : Set (Positive μ)) : Prop :=
  ∀ p : Positive μ, ∃ q : Positive μ, q.val ⊆ p.val ∧ q∈D

def RandomMeets (μ : Measure (Space L X)) (G : Set (Positive μ)) : Prop :=
  ∀ D, RandomDense μ D → ∃ p∈G, p∈D

def RandomDirected (μ : Measure (Space L X)) (G : Set (Positive μ)) : Prop :=
  ∀ p∈G, ∀ q∈G, ∃ r∈G, r.val⊆p.val ∧ r.val⊆q.val

def Reads {μ : Measure (Space L X)} (G : Set (Positive μ)) (A : Set (Space L X)) : Prop :=
  ∃ p∈G, p.val⊆A

/-- Dense two-way Boolean decisions are made by any random generic. -/
theorem complement_decisions_dense (μ : Measure (Space L X)) (A : Set (Space L X)) (ha : MeasurableSet A) :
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

theorem read_disjoint {μ : Measure (Space L X)} {G : Set (Positive μ)}
    (hd : RandomDirected μ G) {A B : Set (Space L X)} (hab : Disjoint A B) (ha : Reads G A) : ¬Reads G B := by
  rintro ⟨q,hq,hqB⟩
  obtain ⟨p,hp,hpA⟩ := ha
  obtain ⟨r,_,hrp,hrq⟩ := hd p hp q hq
  have he : r.val=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx =>
    Set.disjoint_left.mp hab (hpA (hrp hx)) (hqB (hrq hx)))
  have hpos := r.property.2
  rw [he,measure_empty] at hpos
  exact (lt_irrefl 0) hpos

theorem read_compl {μ : Measure (Space L X)} {G : Set (Positive μ)}
    (hm : RandomMeets μ G) (hd : RandomDirected μ G) (A : Set (Space L X)) (ha : MeasurableSet A) :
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
theorem union_decisions_dense (μ : Measure (Space L X)) (f : ℕ → Set (Space L X))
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

theorem read_union {μ : Measure (Space L X)} {G : Set (Positive μ)}
    (hm : RandomMeets μ G) (hd : RandomDirected μ G) (f : ℕ → Set (Space L X))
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

def randomReadout {μ : Measure (Space L X)} (G : Set (Positive μ)) : Space L X :=
  fun a => decide (Reads G {M | M a=true})

/-- The standard random-generic readout evaluates each actual countable
Borel code exactly as its positive-measurable-condition Boolean reading. -/
theorem random_code_read {μ : Measure (Space L X)} {G : Set (Positive μ)}
    (hm : RandomMeets μ G) (hd : RandomDirected μ G) (c : Code L X) :
    randomReadout G ∈ denote c ↔ Reads G (denote c) := by
  induction c with
  | empty =>
      change randomReadout G ∈ (∅ : Set (Space L X)) ↔ Reads G ∅
      apply iff_of_false (Set.notMem_empty _)
      rintro ⟨p,_,hp⟩
      have hpos := p.property.2
      rw [Set.subset_empty_iff.mp hp,measure_empty] at hpos
      exact (lt_irrefl 0) hpos
  | atom a => simp [randomReadout,denote]
  | compl c ih =>
      change randomReadout G ∈ (denote c)ᶜ ↔ Reads G (denote c)ᶜ
      rw [read_compl hm hd _ (code_measurable c)]
      exact not_congr ih
  | union f ih =>
      change randomReadout G ∈ ⋃n,denote (f n) ↔ Reads G (⋃n,denote (f n))
      rw [read_union hm hd _ (fun n => code_measurable (f n))]
      simp only [Set.mem_iUnion,ih]

theorem random_avoids_null_code {μ : Measure (Space L X)} {G : Set (Positive μ)}
    (hm : RandomMeets μ G) (hd : RandomDirected μ G) (c : Code L X) (hc : μ (denote c)=0) :
    randomReadout G ∉ denote c := by
  intro h
  obtain ⟨p,_,hp⟩ := (random_code_read hm hd c).mp h
  exact (not_le_of_gt p.property.2) ((measure_mono (μ:=μ) hp).trans_eq hc)

/- Cohen generic readings of finite labelled structures. Compatibility
means that all relation instances already decided retain their value. -/
variable {K : Class L} [L.IsRelational]

def CohenDense (D : Set (Condition K X)) : Prop :=
  ∀ p : Condition K X, ∃ q, Extends q p ∧ q∈D

def CohenMeets (G : Set (Condition K X)) : Prop :=
  ∀ D, CohenDense D → ∃ p∈G, p∈D

def CohenDirected (G : Set (Condition K X)) : Prop :=
  ∀ p∈G, ∀ q∈G, ∃ t∈G, Extends t p ∧ Extends t q

/-- The total Boolean readout is the union of positive atomic decisions;
in a generic family every finite tuple of labels occurs. -/
def cohenReadout (G : Set (Condition K X)) : Space L X :=
  fun a => decide (∃ p∈G, ∃ v : Fin a.1 → ↥p.dom,
    Subtype.val ∘ v = a.2.2 ∧ @Structure.RelMap L ↥p.dom p.str _ a.2.1 v)

omit [L.IsRelational] in
theorem cohen_readout_compatible {G : Set (Condition K X)} (hd : CohenDirected G)
    {p : Condition K X} (hp : p∈G) : Realizes (cohenReadout G) p := by
  intro n r v
  change (decide (∃ q∈G, ∃ w : Fin n → ↥q.dom,
    Subtype.val ∘ w = Subtype.val ∘ v ∧ @Structure.RelMap L ↥q.dom q.str n r w)=true) ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨q,hq,w,he,hw⟩
    obtain ⟨t,_,⟨e,he'⟩,⟨f,hf'⟩⟩ := hd p hp q hq
    have heq : e ∘ v = f ∘ w := funext (fun i => Subtype.ext ((he' (v i)).trans ((congrFun he i).symm.trans (hf' (w i)).symm)))
    have h1 := @Embedding.map_rel L ↥q.dom ↥t.dom q.str t.str f n r w
    have h2 := @Embedding.map_rel L ↥p.dom ↥t.dom p.str t.str e n r v
    rw [←heq] at h1
    exact h2.mp (h1.mpr hw)
  · intro h; exact ⟨p,hp,v,rfl,h⟩

#print axioms union_decisions_dense
#print axioms random_code_read
#print axioms cohen_readout_compatible
end
end InvariantMeasureSeparator
