import C87Generic

open FirstOrder FirstOrder.Language CategoryTheory Set MeasureTheory Filter
open scoped Classical ENNReal
namespace InvariantMeasureSeparator
noncomputable section
universe u v w
variable {L : Language.{u,v}} {X : Type w}

/-- Measure-algebra ordering of positive measurable representatives. -/
def ModLE (μ : Measure (Space L X)) (p q : Positive μ) : Prop := μ (p.val \ q.val)=0

def ModDense (μ : Measure (Space L X)) (D : Set (Positive μ)) : Prop :=
  ∀ p : Positive μ, ∃ q : Positive μ, ModLE μ q p ∧ q∈D

def ModMeets (μ : Measure (Space L X)) (G : Set (Positive μ)) : Prop :=
  ∀ D, ModDense μ D → ∃ p∈G, p∈D

def ModDirected (μ : Measure (Space L X)) (G : Set (Positive μ)) : Prop :=
  ∀ p∈G, ∀ q∈G, ∃ r∈G, ModLE μ r p ∧ ModLE μ r q

def ModSaturated (μ : Measure (Space L X)) (G : Set (Positive μ)) : Prop :=
  ∀ p∈G, ∀ q : Positive μ, ModLE μ p q → ModLE μ q p → q∈G

/-- A dense family in the positive-set presentation is also dense in the
measure-algebra ordering. -/
theorem mod_meets_random {μ : Measure (Space L X)} {G : Set (Positive μ)} (h : ModMeets μ G) :
    RandomMeets μ G := by
  intro D hd
  apply h D
  intro p
  obtain ⟨q,hq,hD⟩ := hd p
  exact ⟨q,by simp [ModLE,Set.sdiff_eq_empty.mpr hq],hD⟩

/-- Pull back a measure-algebra directed family through equivalence modulo
null sets. The lifted family is directed for actual inclusion. -/
theorem mod_directed_random {μ : Measure (Space L X)} {G : Set (Positive μ)}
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

/-- Native relational triviality: no literal on a distinct tuple can
vary in truth value. Repeated relation arguments are explicitly allowed
by `slot`. Equality literals cannot vary on an injective root tuple and
negative literals vary exactly when the positive atom varies. -/
def Trivial (K : Class L) : Prop :=
  ∀ (m k : ℕ) (r : L.Relations k) (slot : Fin k → Fin m),
    (∀ (A : Bundled.{w} L.Structure), A∈K → ∀ f : Fin m → A, Function.Injective f →
      Structure.RelMap r (f ∘ slot)) ∨
    (∀ (A : Bundled.{w} L.Structure), A∈K → ∀ f : Fin m → A, Function.Injective f →
      ¬ Structure.RelMap r (f ∘ slot))

theorem nontrivial_witness {K : Class L} (h : ¬Trivial K) :
    ∃ (m k : ℕ) (r : L.Relations k) (slot : Fin k → Fin m)
      (A : Bool → Bundled.{w} L.Structure) (roots : ∀ b, Fin m → A b),
      (∀ b, A b∈K) ∧ (∀ b, Function.Injective (roots b)) ∧
      ∀ b, Structure.RelMap r (roots b ∘ slot) ↔ b=true := by
  unfold Trivial at h
  push Not at h
  obtain ⟨m,k,r,s,⟨A0,hA0,f0,hf0,h0⟩,⟨A1,hA1,f1,hf1,h1⟩⟩ := h
  let A : Bool → Bundled.{w} L.Structure := fun b => match b with | false => A0 | true => A1
  let f : ∀ b, Fin m → A b := fun b => match b with | false => f0 | true => f1
  refine ⟨m,k,r,s,A,f,?_ ,?_ ,?_⟩
  · intro b; cases b <;> assumption
  · intro b; cases b <;> assumption
  · intro b; cases b
    · change Structure.RelMap r (f0 ∘ s) ↔ false=true
      simp [h0]
    · change Structure.RelMap r (f1 ∘ s) ↔ true=true
      simp [h1]

/- An ordinary Borel code made from finitely described atom tests and
countable Boolean operations. Every source Cohen generic satisfies it;
every source random generic for an invariant probability measure avoids
it, even without the extra concentration assumption. -/
variable [L.IsRelational] [Infinite X]

theorem conjecture87 (K : Class L) (hh : HP K) (hj : JEP K) (hs : SAP K) (hnt : ¬Trivial K) :
    ∃ (c : Code L X) (D : ℕ → Set (Condition K X)),
      (∀ N, CohenDense (D N)) ∧
      (∀ G : Set (Condition K X), CohenDirected G → (∀ N, ∃ p∈G, p∈D N) → cohenReadout G ∈ denote c) ∧
      (∀ μ : Measure (Space L X), IsProbabilityMeasure μ → Invariant μ → μ (denote c)=0) ∧
      (∀ (μ : Measure (Space L X)), IsProbabilityMeasure μ → Invariant μ →
        ∀ G : Set (Positive μ), ModDirected μ G → ModSaturated μ G → ModMeets μ G → randomReadout G ∉ denote c) := by
  obtain ⟨m,k,r,s,A,roots,hA,hroots,ht⟩ := nontrivial_witness hnt
  let en : Labels m ↪ ℕ := (nonempty_embedding_nat (Labels m)).some
  let labels : Labels m ↪ X := ⟨Infinite.natEmbedding X ∘ en,(Infinite.natEmbedding X).injective.comp en.injective⟩
  let c := gammaCode r s labels
  let D (N : ℕ) : Set (Condition K X) := {p | PacketDense labels r s N p}
  refine ⟨c,D,?_ ,?_ ,?_ ,?_⟩
  · intro N p
    exact packet_dense labels hh A roots hA hroots r s ht hj hs p N
  · intro G hd hm
    change cohenReadout G ∈ denote (gammaCode r s labels)
    rw [gammaCode_read]
    intro N
    obtain ⟨p,hp,hD⟩ := hm N
    obtain ⟨n,hn,hforce⟩ := hD
    exact ⟨n,hn,hforce _ (cohen_readout_compatible hd hp)⟩
  · intro μ hprob hinv
    let _ := hprob
    change μ (denote (gammaCode r s labels))=0
    rw [gammaCode_read]
    exact gamma_null r s labels μ hinv
  · intro μ hprob hinv G hd hsat hm
    let _ := hprob
    apply random_avoids_null_code (mod_meets_random hm) (mod_directed_random hd hsat) c
    change μ (denote (gammaCode r s labels))=0
    rw [gammaCode_read]
    exact gamma_null r s labels μ hinv

#print axioms mod_directed_random
#print axioms nontrivial_witness
#print axioms conjecture87
end
end InvariantMeasureSeparator
