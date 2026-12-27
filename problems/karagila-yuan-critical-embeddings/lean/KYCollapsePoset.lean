import KYClosedDecision

/-! The concrete preparatory collapse poset: κ-small graphs of partial
functions from a ground κ⁺ carrier onto the old continuum carrier.
Its closure and the dense domain/range requirements are proved here.
Obtaining a generic extension remains external to this module. -/

namespace KYCollapsePoset
open Cardinal
universe u
variable {S T : Type u} {κ : Cardinal.{u}}

def Functional (g : Set (S × T)) : Prop :=
  ∀ ⦃s x y⦄, (s,x) ∈ g → (s,y) ∈ g → x = y

@[ext] structure Condition (κ : Cardinal.{u}) (S T : Type u) where
  graph : Set (S × T)
  size : #graph ≤ κ
  functional : Functional graph

instance : PartialOrder (Condition κ S T) where
  le p q := q.graph ⊆ p.graph
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := Condition.ext (Set.Subset.antisymm h₂ h₁)

theorem graph_size_lt_successor (p : Condition κ S T) :
    #p.graph < Order.succ κ := Order.lt_succ_iff.mpr p.size

def dom (p : Condition κ S T) : Set S := Prod.fst '' p.graph

theorem dom_size (p : Condition κ S T) : #(dom p) ≤ κ :=
  Cardinal.mk_image_le.trans p.size

theorem exists_fresh (p : Condition κ S T) (hS : κ < #S) : ∃ s, s ∉ dom p := by
  classical
  by_contra! h
  have heq : dom p = Set.univ := Set.eq_univ_of_forall h
  have hb := dom_size p
  rw [heq, Cardinal.mk_univ] at hb
  exact hS.not_ge hb

def addPair (hκ : ℵ₀ ≤ κ) (p : Condition κ S T) (s : S) (x : T)
    (fresh : s ∉ dom p) : Condition κ S T where
  graph := insert (s,x) p.graph
  size := Cardinal.mk_insert_le.trans
    (Cardinal.add_le_of_le hκ p.size (Cardinal.one_le_aleph0.trans hκ))
  functional := by
    intro a y z hy hz
    rcases Set.mem_insert_iff.mp hy with ey | hy
    · rcases Set.mem_insert_iff.mp hz with ez | hz
      · exact congrArg Prod.snd (ey.trans ez.symm)
      · have ea : a = s := congrArg Prod.fst ey
        exact (fresh ⟨(a,z),hz,ea⟩).elim
    · rcases Set.mem_insert_iff.mp hz with ez | hz
      · have ea : a = s := congrArg Prod.fst ez
        exact (fresh ⟨(a,y),hy,ea⟩).elim
      · exact p.functional hy hz

theorem addPair_below (hκ : ℵ₀ ≤ κ) (p : Condition κ S T) (s : S) (x : T)
    (fresh : s ∉ dom p) : addPair hκ p s x fresh ≤ p :=
  fun _ hx => Set.mem_insert_of_mem _ hx

theorem domain_dense (hκ : ℵ₀ ≤ κ) [Nonempty T] (s : S) (p : Condition κ S T) :
    ∃ (q : Condition κ S T), q ≤ p ∧ ∃ x, (s,x) ∈ q.graph := by
  classical
  by_cases h : s ∈ dom p
  · obtain ⟨⟨a,x⟩,hx,rfl⟩ := h
    exact ⟨p,le_rfl,x,hx⟩
  · let x : T := Classical.choice inferInstance
    exact ⟨addPair hκ p s x h, addPair_below hκ p s x h, x, Set.mem_insert _ _⟩

theorem range_dense (hκ : ℵ₀ ≤ κ) (hS : κ < #S) (x : T) (p : Condition κ S T) :
    ∃ (q : Condition κ S T), q ≤ p ∧ ∃ s, (s,x) ∈ q.graph := by
  obtain ⟨s,hs⟩ := exists_fresh p hS
  exact ⟨addPair hκ p s x hs,addPair_below hκ p s x hs,s,Set.mem_insert _ _⟩

/-- Union with the anchor supplies the lower bound even for an empty
index type. Each original graph has size at most κ, hence the union of
at most κ graphs plus the anchor still has size at most κ. -/
theorem closedThrough (hκ : ℵ₀ ≤ κ) :
    KYClosedDecision.ClosedThrough (Condition κ S T) κ := by
  intro I _ _ hI p f hanti hf
  let g := p.graph ∪ ⋃ i, (f i).graph
  have hsmall : #(⋃ i, (f i).graph) ≤ κ :=
    Cardinal.mk_iUnion_le_sum_mk.trans ((Cardinal.sum_le_sum _ (fun _ : I => κ)
      (fun i => (f i).size)).trans (by rw [Cardinal.sum_const']; exact Cardinal.mul_le_of_le hκ hI le_rfl))
  have hgsize : #g ≤ κ := (Cardinal.mk_union_le _ _).trans
    (Cardinal.add_le_of_le hκ p.size hsmall)
  have hg : Functional g := by
    intro s x y hx hy
    change (s,x) ∈ p.graph ∪ (⋃ i, (f i).graph) at hx
    change (s,y) ∈ p.graph ∪ (⋃ i, (f i).graph) at hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact p.functional hx hy
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      exact (f j).functional ((hf j) hx) hj
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact (f i).functional hi ((hf i) hy)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      rcases le_total i j with hij | hji
      · exact (f j).functional ((hanti hij) hi) hj
      · exact (f i).functional hi ((hanti hji) hj)
  let q : Condition κ S T := ⟨g,hgsize,hg⟩
  exact ⟨q,fun _ hx => Or.inl hx,fun i _ hx => Or.inr (Set.mem_iUnion.mpr ⟨i,hx⟩)⟩

/-- The generic union is a genuine surjection when the family of
conditions is downward directed and meets every dense domain/range
requirement. This is the graph computation, not existence of generic G. -/
theorem generic_union_surjective (hκ : ℵ₀ ≤ κ) (hS : κ < #S) [Nonempty T]
    (G : Set (Condition κ S T))
    (directed : ∀ p ∈ G, ∀ q ∈ G, ∃ r : Condition κ S T, r ≤ p ∧ r ≤ q)
    (meets : ∀ A : Set (Condition κ S T),
       (∀ p, ∃ q ∈ A, q ≤ p) → ∃ q ∈ G, q ∈ A) :
    ∃ f : S → T, Function.Surjective f ∧
      ∀ s x, f s = x ↔ ∃ p ∈ G, (s,x) ∈ p.graph := by
  classical
  let R (s : S) (x : T) := ∃ p ∈ G, (s,x) ∈ p.graph
  have hsingle {s x y} : R s x → R s y → x = y := by
    rintro ⟨p,hp,hpx⟩ ⟨q,hq,hqy⟩
    obtain ⟨r,hrp,hrq⟩ := directed p hp q hq
    exact r.functional (hrp hpx) (hrq hqy)
  have htotal (s : S) : ∃ x, R s x := by
    let A := {p : Condition κ S T | ∃ x, (s,x) ∈ p.graph}
    have hA : ∀ p, ∃ q ∈ A, q ≤ p := by
      intro p
      obtain ⟨q,hqp,hq⟩ := domain_dense hκ s p
      exact ⟨q,hq,hqp⟩
    obtain ⟨q,hq,⟨x,hqx⟩⟩ := meets A hA
    exact ⟨x,q,hq,hqx⟩
  let f : S → T := fun s => (htotal s).choose
  have hf (s : S) : R s (f s) := (htotal s).choose_spec
  refine ⟨f,?_,fun s x => ⟨fun heq => heq ▸ hf s,fun hx => hsingle (hf s) hx⟩⟩
  intro x
  let A := {p : Condition κ S T | ∃ s, (s,x) ∈ p.graph}
  have hA : ∀ p, ∃ q ∈ A, q ≤ p := by
    intro p
    obtain ⟨q,hqp,hq⟩ := range_dense hκ hS x p
    exact ⟨q,hq,hqp⟩
  obtain ⟨q,hq,⟨s,hs⟩⟩ := meets A hA
  exact ⟨s,hsingle (hf s) ⟨q,hq,hs⟩⟩

/-- A name for a subset of a well-ordered ground carrier of size ≤ κ
adds no new subset for the concrete collapse, provided the indicated
forcing facts hold. Ground Separation for the decision relation, rather
than an assumption that the subset itself is ground, is sufficient. -/
theorem interpreted_subset_ground {J : Type u} [LinearOrder J]
    (hκ : ℵ₀ ≤ κ) (wf : WellFounded ((· < ·) : J → J → Prop)) (hJ : #J ≤ κ)
    (D : Condition κ S T → J → Bool → Prop)
    (strengthen : ∀ ⦃q r i b⦄, r ≤ q → D q i b → D r i b)
    (dense : ∀ (q : Condition κ S T) i, ∃ r b, r ≤ q ∧ D r i b)
    (G : Set (Condition κ S T)) (X : Set J) (ground : Set (Set J))
    (meets : ∀ A : Set (Condition κ S T),
       (∀ p, ∃ q ∈ A, q ≤ p) → ∃ q ∈ G, q ∈ A)
    (sound : ∀ q ∈ G, ∀ i b, D q i b → (i ∈ X ↔ b = true))
    (separation : ∀ q, {i | D q i true} ∈ ground) :
    X ∈ ground := by
  let full : Set (Condition κ S T) := {q | ∃ f : J → Bool, ∀ i, D q i (f i)}
  have hfull (r : Condition κ S T) : ∃ q ∈ full, q ≤ r := by
    obtain ⟨q,f,hqr,hf⟩ := KYClosedDecision.decide_all_dense
      r D wf hJ (closedThrough hκ) strengthen dense
    exact ⟨q,⟨f,hf⟩,hqr⟩
  obtain ⟨q,hq,⟨f,hf⟩⟩ := meets full hfull
  have heq : X = {i | D q i true} := by
    ext i
    constructor
    · intro hi
      have hbit := (sound q hq i (f i) (hf i)).mp hi
      simpa [hbit] using hf i
    · intro hi
      exact (sound q hq i true hi).mpr rfl
  rw [heq]
  exact separation q

end KYCollapsePoset

#print axioms KYCollapsePoset.graph_size_lt_successor
#print axioms KYCollapsePoset.domain_dense
#print axioms KYCollapsePoset.range_dense
#print axioms KYCollapsePoset.closedThrough
#print axioms KYCollapsePoset.generic_union_surjective
#print axioms KYCollapsePoset.interpreted_subset_ground
