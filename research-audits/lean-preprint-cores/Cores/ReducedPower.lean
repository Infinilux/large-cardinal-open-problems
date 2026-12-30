import Cores.Stripes

/-!
# Splitting and reaping in the reduced random algebra

An indexed family records a cardinal upper bound. For reaping we use
indices admitting a surjection onto their square (in particular all
infinite cardinals). The splitting equivalence has no size restriction.
The only comparison between different classical relational systems
used below is localization ≤_T null inclusion.
-/

namespace RandomPart.Coin
open Classical
universe u v
variable {A B C D : Type} {R : A → B → Prop} {S : C → D → Prop}

theorem dominates_join {I : Type u} {J : Type v}
    (r : Dominates R I) (s : Dominates S J) : Dominates (Join R S) (I × J) := by
  obtain ⟨f,hf⟩ := r
  obtain ⟨g,hg⟩ := s
  refine ⟨fun z => (f z.1,g z.2),?_⟩
  rintro ⟨x,t⟩
  obtain ⟨i,hi⟩ := hf x
  obtain ⟨j,hj⟩ := hg (t (f i))
  exact ⟨(i,j),hi,hj⟩

theorem unbounded_join {I : Type u} (h : Unbounded (Join R S) I) :
    Unbounded R I ∨ Unbounded S I := by
  obtain ⟨f,hf⟩ := h
  by_cases e : ∃ b, ∀ i, R (f i).1 b
  · obtain ⟨b,hb⟩ := e
    refine .inr ⟨fun i => (f i).2 b,?_⟩
    rintro ⟨d,hd⟩
    exact hf ⟨(b,d),fun i => ⟨hb i,hd i⟩⟩
  · exact .inl ⟨fun i => (f i).1,e⟩

theorem reindex {I : Type u} {J : Type v} (h : Dominates R I)
    {e : J → I} (p : ∀ i, ∃ j, e j = i) : Dominates R J := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f ∘ e,fun x => ?_⟩
  obtain ⟨i,hi⟩ := hf x
  obtain ⟨j,rfl⟩ := p i
  exact ⟨j,hi⟩

theorem join_mono (h : Tukey R S) {E F : Type} (T : E → F → Prop) :
    Tukey (Join R T) (Join S T) := by
  obtain ⟨f,g,h⟩ := h
  exact ⟨fun p => (f p.1,p.2 ∘ g),fun q => (g q.1,q.2),
    fun p q e => ⟨h _ _ e.1,e.2⟩⟩

variable {μ : Probability X}

/-- Two lower Galois–Tukey connections and a sequential upper one
for the relation on the actual quotients. -/
theorem sandwich (L : Laws μ) (dense : DenseLabels μ)
    (localize : Tukey Captured (@Included μ)) :
    Tukey (@Included μ) (QuotReap L) ∧ Tukey Classic (QuotReap L) ∧
    Tukey (QuotReap L) (Join (@Included μ) Classic) := by
  obtain ⟨q,r⟩ := quot_equiv L
  exact ⟨(null_lower L).trans r,(classic_lower μ).trans r,
    (q.trans (upper L)).trans (join_mono ((reverse dense).trans localize) Classic)⟩

theorem reaping (L : Laws μ) (dense : DenseLabels μ)
    (localize : Tukey Captured (@Included μ)) (I : Type u)
    {e : I → I × I} (pair : ∀ p, ∃ i, e i = p) :
    Dominates (QuotReap L) I ↔ Dominates Classic I ∧ Dominates (@Included μ) I := by
  obtain ⟨n,r,t⟩ := sandwich L dense localize
  exact ⟨fun h => ⟨r.d h,n.d h⟩,fun h => t.d (reindex (dominates_join h.2 h.1) pair)⟩

theorem splitting (L : Laws μ) (dense : DenseLabels μ)
    (localize : Tukey Captured (@Included μ)) (I : Type u) :
    Unbounded (QuotReap L) I ↔ Unbounded Classic I ∨ Unbounded (@Included μ) I := by
  obtain ⟨n,r,t⟩ := sandwich L dense localize
  exact ⟨fun h => (unbounded_join (t.b h)).symm,fun h => h.elim r.b n.b⟩

/-- The splitting equivalence is indexed by all types, including finite
ones. For reaping the only requirement on the index is the displayed
cardinal-arithmetic condition. -/
theorem reduced_power (L : Laws μ) (dense : DenseLabels μ)
    (localize : Tukey Captured (@Included μ)) (I : Type u) :
    (Unbounded (QuotReap L) I ↔ Unbounded Classic I ∨ Unbounded (@Included μ) I) ∧
    ((∃ e : I → I × I, ∀ p, ∃ i, e i = p) →
      (Dominates (QuotReap L) I ↔ Dominates Classic I ∧ Dominates (@Included μ) I)) := by
  refine ⟨splitting L dense localize I,?_⟩
  rintro ⟨e,p⟩
  exact reaping L dense localize I p

end RandomPart.Coin
