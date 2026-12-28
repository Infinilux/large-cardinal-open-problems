import C87Final

open FirstOrder FirstOrder.Language CategoryTheory Set MeasureTheory Filter
open scoped Classical ENNReal
namespace InvariantMeasureSeparator
noncomputable section
universe u v w
variable {L : Language.{u,v}} {X : Type w}

/-- Only the dense decision tests belonging to an individual ground
Borel code are needed; no ambient-universe generic over itself is assumed. -/
def codeTests (μ : Measure (Space L X)) : Code L X → Set (Set (Positive μ))
  | .empty => ∅
  | .atom _ => ∅
  | .compl c => insert {p | p.val ⊆ denote c ∨ p.val ⊆ (denote c)ᶜ} (codeTests μ c)
  | .union f => insert {p | (∃ n, p.val ⊆ denote (f n)) ∨ p.val ⊆ (⋃ n, denote (f n))ᶜ}
      (⋃ n, codeTests μ (f n))

theorem codeTests_countable (μ : Measure (Space L X)) (c : Code L X) : (codeTests μ c).Countable := by
  induction c with
  | empty => exact Set.countable_empty
  | atom _ => exact Set.countable_empty
  | compl c ih => exact ih.insert _
  | union f ih => exact (Set.countable_iUnion ih).insert _

theorem codeTests_random_dense (μ : Measure (Space L X)) (c : Code L X) :
    ∀ D∈codeTests μ c, RandomDense μ D := by
  induction c with
  | empty => simp [codeTests]
  | atom _ => simp [codeTests]
  | compl c ih =>
      intro D hD
      rcases Set.mem_insert_iff.mp hD with rfl|hD
      · exact complement_decisions_dense μ (denote c) (code_measurable c)
      · exact ih _ hD
  | union f ih =>
      intro D hD
      rcases Set.mem_insert_iff.mp hD with rfl|hD
      · exact union_decisions_dense μ (fun n => denote (f n)) (fun n => code_measurable (f n))
      · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hD
        exact ih n D hn

theorem codeTests_mod_dense (μ : Measure (Space L X)) (c : Code L X) :
    ∀ D∈codeTests μ c, ModDense μ D := by
  intro D hD p
  obtain ⟨q,hq,he⟩ := codeTests_random_dense μ c D hD p
  exact ⟨q,by simp [ModLE,Set.sdiff_eq_empty.mpr hq],he⟩

theorem read_compl_local {μ : Measure (Space L X)} {G : Set (Positive μ)} (hd : RandomDirected μ G)
    (A : Set (Space L X)) (hdec : ∃ p∈G, p.val⊆A ∨ p.val⊆Aᶜ) : Reads G Aᶜ ↔ ¬Reads G A := by
  have hdis : Disjoint Aᶜ A := Set.disjoint_left.mpr (fun _ h1 h2 => h1 h2)
  constructor
  · exact read_disjoint hd hdis
  · intro hn
    obtain ⟨p,hp,h⟩ := hdec
    rcases h with h|h
    · exact (hn ⟨p,hp,h⟩).elim
    · exact ⟨p,hp,h⟩

theorem read_union_local {μ : Measure (Space L X)} {G : Set (Positive μ)} (hd : RandomDirected μ G)
    (f : ℕ → Set (Space L X)) (hdec : ∃ p∈G, (∃ n, p.val⊆f n) ∨ p.val⊆(⋃n,f n)ᶜ) :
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

theorem local_code_read {μ : Measure (Space L X)} {G : Set (Positive μ)}
    (hd : RandomDirected μ G) (c : Code L X) (hm : ∀ D∈codeTests μ c, ∃ p∈G, p∈D) :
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
      have hdec := hm _ (Set.mem_insert _ _)
      have hsub (D) (h : D∈codeTests μ c) := hm D (Set.mem_insert_of_mem _ h)
      change randomReadout G ∈ (denote c)ᶜ ↔ Reads G (denote c)ᶜ
      rw [read_compl_local hd _ hdec]
      exact not_congr (ih hsub)
  | union f ih =>
      have hdec := hm _ (Set.mem_insert _ _)
      have hsub (n) (D) (h : D∈codeTests μ (f n)) := hm D
        (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨n,h⟩))
      change randomReadout G ∈ ⋃n,denote (f n) ↔ Reads G (⋃n,denote (f n))
      rw [read_union_local hd _ hdec]
      simp only [Set.mem_iUnion,ih _ (hsub _)]

theorem avoid_code_local {μ : Measure (Space L X)} {G : Set (Positive μ)}
    (hd : RandomDirected μ G) (c : Code L X) (hm : ∀ D∈codeTests μ c, ∃ p∈G,p∈D)
    (hc : μ (denote c)=0) : randomReadout G ∉ denote c := by
  intro h
  obtain ⟨p,_,hp⟩ := (local_code_read hd c hm).mp h
  exact (not_le_of_gt p.property.2) ((measure_mono (μ:=μ) hp).trans_eq hc)

/-- Exact C8.7 with the explicit countable families of requisite dense
tests. In a generic extension, the source generics meet these ground
families. The nullity result is for every invariant probability measure. -/
theorem conjecture87_ground [L.IsRelational] [Infinite X] (K : Class L)
    (hh : HP K) (hj : JEP K) (hs : SAP K) (hnt : ¬Trivial K) :
    ∃ (c : Code L X) (D : ℕ → Set (Condition K X)),
      (∀ N, CohenDense (D N)) ∧
      (∀ G : Set (Condition K X), CohenDirected G → (∀ N, ∃ p∈G, p∈D N) → cohenReadout G ∈ denote c) ∧
      (∀ μ : Measure (Space L X), IsProbabilityMeasure μ → Invariant μ → μ (denote c)=0) ∧
      (∀ μ : Measure (Space L X), (codeTests μ c).Countable ∧ ∀ E∈codeTests μ c, ModDense μ E) ∧
      (∀ (μ : Measure (Space L X)), IsProbabilityMeasure μ → Invariant μ →
        ∀ G : Set (Positive μ), ModDirected μ G → ModSaturated μ G →
        (∀ E∈codeTests μ c, ∃ p∈G,p∈E) → randomReadout G ∉ denote c) := by
  obtain ⟨c,D,hD,hC,hnull,_⟩ := conjecture87 (X:=X) K hh hj hs hnt
  exact ⟨c,D,hD,hC,hnull,fun μ => ⟨codeTests_countable μ c,codeTests_mod_dense μ c⟩,
    fun μ hprob hinv G hd hsat hmeet => avoid_code_local (mod_directed_random hd hsat) c hmeet (hnull μ hprob hinv)⟩

#print axioms codeTests_countable
#print axioms local_code_read
#print axioms conjecture87_ground
end
end InvariantMeasureSeparator

namespace InvariantMeasureSeparator
noncomputable section
universe u v w
variable {L : Language.{u,v}} {X : Type w} [L.IsRelational]
variable {K : Class L}

omit [L.IsRelational] in
theorem nontrivial_point (hj : JEP K) (hn : ¬Trivial K) : ∃ A : Bundled.{w} L.Structure, A∈K ∧ Nonempty A := by
  obtain ⟨m,k,r,s,A,roots,hA,_,ht⟩ := nontrivial_witness hn
  by_cases hm : m=0
  · obtain ⟨P,_,⟨e⟩,⟨d⟩⟩ := hj (A false) (A true) (hA false) (hA true)
    have he : e ∘ (roots false ∘ s) = d ∘ (roots true ∘ s) := by
      funext i
      have hi := (s i).isLt
      omega
    have hF := e.map_rel r (roots false ∘ s)
    have hT := d.map_rel r (roots true ∘ s)
    rw [he] at hF
    have htrue := hT.mpr ((ht true).mpr rfl)
    have hfalse := (ht false).mp (hF.mp htrue)
    contradiction
  · exact ⟨A false,hA false,⟨roots false ⟨0,Nat.pos_of_ne_zero hm⟩⟩⟩

/-- The source Cohen conditions can densely incorporate any single vertex. -/
theorem cohen_domain_dense (hh : HP K) (hj : JEP K) (hs : SAP K) (hn : ¬Trivial K) (x : X) :
    CohenDense {p : Condition K X | x ∈ p.dom} := by
  intro p
  by_cases hx : x ∈ p.dom
  · exact ⟨p,extends_refl p,hx⟩
  obtain ⟨A,hA,⟨a⟩⟩ := nontrivial_point hj hn
  let D : Finset X := {x}
  let f : ↥D ↪ A := ⟨fun _ => a,fun y z _ => by
    apply Subtype.ext
    exact (Finset.mem_singleton.mp y.property).trans (Finset.mem_singleton.mp z.property).symm⟩
  let q : Condition K X := ⟨D,pull f,hh (@Bundled.of L.Structure ↥D (pull f)) A (inferInstanceAs (Finite ↥D)) hA ⟨pullEmbedding f⟩⟩
  have hd : Disjoint p.dom q.dom := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    have hxy : y=x := Finset.mem_singleton.mp hz
    exact hx (hxy ▸ hy)
  obtain ⟨t,ht,htp,_⟩ := combine hh hj hs p q hd
  exact ⟨t,htp,by change x ∈ t.dom; rw [ht]; exact Finset.mem_union_right _ (Finset.mem_singleton_self x)⟩

omit [L.IsRelational] in
theorem extends_dom {p q : Condition K X} (h : Extends q p) : p.dom ⊆ q.dom := by
  obtain ⟨e,he⟩ := h
  intro x hx
  have hh := (e ⟨x,hx⟩).property
  rw [he] at hh
  exact hh

/-- Every finite set of labels can be incorporated densely. This is why
full source Cohen generic union is an actual structure over all of X. -/
theorem cohen_finite_dense (hh : HP K) (hj : JEP K) (hs : SAP K) (hn : ¬Trivial K) (s : Finset X) :
    CohenDense {p : Condition K X | s ⊆ p.dom} := by
  induction s using Finset.induction_on with
  | empty => intro p; exact ⟨p,extends_refl p,Finset.empty_subset _⟩
  | insert x s _ ih =>
    intro p
    obtain ⟨q,hqp,hq⟩ := ih p
    obtain ⟨t,htq,ht⟩ := cohen_domain_dense hh hj hs hn x q
    exact ⟨t,extends_trans htq hqp,Finset.insert_subset_iff.mpr ⟨ht,hq.trans (extends_dom htq)⟩⟩

/-- Every atom on the source ground labels has its full tuple in some
condition of a source generic; its truth value agrees with the union. -/
theorem cohen_actual_union (hh : HP K) (hj : JEP K) (hs : SAP K) (hn : ¬Trivial K)
    (G : Set (Condition K X)) (hd : CohenDirected G) (hm : CohenMeets G)
    (n : ℕ) (r : L.Relations n) (v : Fin n → X) :
    ∃ p ∈ G, ∃ t : Fin n → ↥p.dom, Subtype.val ∘ t = v ∧
      (cohenReadout G ⟨n,r,v⟩=true ↔ @Structure.RelMap L ↥p.dom p.str n r t) := by
  let s : Finset X := Finset.univ.image v
  obtain ⟨p,hp,hsub⟩ := hm _ (cohen_finite_dense hh hj hs hn s)
  let t : Fin n → ↥p.dom := fun i => ⟨v i,hsub (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)⟩
  exact ⟨p,hp,t,rfl,cohen_readout_compatible hd hp n r t⟩

#print axioms cohen_actual_union
end
end InvariantMeasureSeparator
