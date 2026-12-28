import ExponentialWeights
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import Mathlib.Data.Fintype.EquivFin

/-! Uniform right-test separation of arbitrary countably many nonidentity
left multipliers, via the already verified local lemma. -/
namespace InfiniteGroupRamsey
open Set Finset Function Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G]

def starts (F : ℕ→Finset G) (p : ℕ×G) : Finset G := (F p.1).image (p.2 * ·)

lemma starts_card (F : ℕ→Finset G) (p : ℕ×G) : (starts F p).card=(F p.1).card :=
  Finset.card_image_of_injective _ (fun _ _ => mul_left_cancel)

def bad (d : ℕ→G) (F : ℕ→Finset G) (p : ℕ×G) : Set (G→Bool) :=
  allFail (d p.1) (starts F p)

def supp (d : ℕ→G) (F : ℕ→Finset G) (p : ℕ×G) : Finset G :=
  support (d p.1) (starts F p)

lemma bad_supported (d : ℕ→G) (F : ℕ→Finset G) (p : ℕ×G) :
    Supported (supp d F p) (bad d F p) := allFail_supported _ _

lemma bad_mem_iff (d : ℕ→G) (F : ℕ→Finset G) (p : ℕ×G) (z : G→Bool) :
    z∈bad d F p ↔ ∀ f∈F p.1, ¬(z (p.2*f)=true ∧ z (d p.1*(p.2*f))=false) := by
  constructor
  · intro h f hf
    exact h _ (Finset.mem_image_of_mem _ hf)
  · intro h a ha
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.1 ha
    exact h f hf

lemma supp_card (d : ℕ→G) (F : ℕ→Finset G) (p : ℕ×G) :
    (supp d F p).card≤2*(F p.1).card := by
  unfold supp
  exact (support_card _ _).trans (by rw [starts_card])

lemma supp_mem_iff (d : ℕ→G) (F : ℕ→Finset G) (p : ℕ×G) {v : G} :
    v∈supp d F p ↔ ∃ f∈F p.1, v=p.2*f ∨ v=d p.1*(p.2*f) := by
  unfold supp support
  constructor
  · intro hv
    obtain ⟨u,hu,hv⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.1 hu
    exact ⟨f,hf,by simpa [edgeSupport] using hv⟩
  · rintro ⟨f,hf,hv⟩
    exact Finset.mem_biUnion.2 ⟨p.2*f,Finset.mem_image_of_mem _ hf,by simpa [edgeSupport] using hv⟩

def candidates (d : ℕ→G) (F : ℕ→Finset G) (p : ℕ×G) (j : ℕ) : Finset G :=
  (supp d F p).biUnion (fun v => (F j).image (fun f => v*f⁻¹) ∪
    (F j).image (fun f => (d j)⁻¹*v*f⁻¹))

lemma candidates_card (d : ℕ→G) (F : ℕ→Finset G) (p : ℕ×G) (j : ℕ) :
    (candidates d F p j).card ≤ 4*(F p.1).card*(F j).card := by
  unfold candidates
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ v∈supp d F p, 2*(F j).card := by
      apply Finset.sum_le_sum
      intro v hv
      have h1 := Finset.card_image_le (s:=F j) (f:=fun f => v*f⁻¹)
      have h2 := Finset.card_image_le (s:=F j) (f:=fun f => (d j)⁻¹*v*f⁻¹)
      exact (Finset.card_union_le _ _).trans (by omega)
    _ = (supp d F p).card*(2*(F j).card) := by simp
    _ ≤ (2*(F p.1).card)*(2*(F j).card) :=
      Nat.mul_le_mul_right _ (supp_card d F p)
    _ = _ := by ring

lemma overlap_candidate {d : ℕ→G} {F : ℕ→Finset G} {p q : ℕ×G}
    (h : ¬Disjoint (supp d F p) (supp d F q)) :
    q.2∈candidates d F p q.1 := by
  obtain ⟨v,hv,hvq⟩ : ∃ v∈supp d F p, v∈supp d F q := by
    by_contra hn
    apply h
    rw [Finset.disjoint_left]
    exact fun v hv hvq => hn ⟨v,hv,hvq⟩
  obtain ⟨f,hf,he⟩ := (supp_mem_iff d F q).1 hvq
  refine Finset.mem_biUnion.2 ⟨v,hv,?_⟩
  rcases he with he|he
  · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨f,hf,by rw [he]; group⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨f,hf,by rw [he]; group⟩)

def neighbors (d : ℕ→G) (F : ℕ→Finset G) (S : Finset (ℕ×G)) (p : S) : Finset S :=
  Finset.univ.filter (fun q => q≠p ∧ ¬Disjoint (supp d F p.val) (supp d F q.val))

lemma neighbor_count (d : ℕ→G) (F : ℕ→Finset G) (S : Finset (ℕ×G))
    (p : S) (j : ℕ) :
    ((neighbors d F S p).filter (fun q => q.val.1=j)).card ≤
      4*(F p.val.1).card*(F j).card := by
  classical
  apply le_trans _ (candidates_card d F p.val j)
  apply Finset.card_le_card_of_injOn (fun q : S => q.val.2)
  · intro q hq
    obtain ⟨hq,he⟩ := Finset.mem_filter.1 hq
    have hn := (Finset.mem_filter.1 hq).2.2
    rw [← he]
    exact overlap_candidate hn
  · intro q hq r hr he
    apply Subtype.ext
    exact Prod.ext ((Finset.mem_filter.1 hq).2.trans (Finset.mem_filter.1 hr).2.symm) he

lemma nonneighbors_disjoint {d : ℕ→G} {F : ℕ→Finset G} {S : Finset (ℕ×G)}
    {p : S} {J : Finset S} (hp : p∉J) (hd : Disjoint J (neighbors d F S p)) :
    Disjoint (supp d F p.val) (J.biUnion (fun q => supp d F q.val)) := by
  rw [Finset.disjoint_left]
  intro v hv he
  obtain ⟨q,hq,hvq⟩ := Finset.mem_biUnion.1 he
  have hne : q≠p := fun hh => hp (hh ▸ hq)
  have hn : q∈neighbors d F S p :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _,hne,fun h => (Finset.disjoint_left.1 h) hv hvq⟩
  exact (Finset.disjoint_left.1 hd) hq hn

lemma finite_good_labeling (d : ℕ→G) (hd : ∀ i,d i≠1) (F : ℕ→Finset G)
    (hF : ∀ i,(F i).card=sizes i) (S : Finset (ℕ×G)) : ∃ z : G→Bool,
      ∀ p∈S,z∉bad d F p := by
  classical
  let A : S→Set (G→Bool) := fun p => bad d F p.val
  let N : S→Finset S := neighbors d F S
  let w : S→ℝ := fun p => weight (sizes p.val.1)
  have hA : ∀ i, MeasurableSet (A i) := fun i => supported_measurable (bad_supported d F i.val)
  have hw : ∀ i,0<w i ∧ w i<1 :=
    fun i => ⟨weight_pos _,weight_lt_one (sizes_pos _)⟩
  have hprob : ∀ i, (bits G).real (A i)≤w i * ∏ j∈N i,(1-w j) := by
    intro i
    have hp := allFail_probability (hd i.val.1) (starts F i.val)
    rw [starts_card,hF] at hp
    exact hp.trans (lll_weight_condition (N i) (fun q => q.val.1) i.val.1
      (fun j => by
        have hh := neighbor_count d F S i j
        rw [hF,hF] at hh
        exact hh))
  have hind : ∀ i (J : Finset S), i∉J → Disjoint J (N i) →
      (bits G).real (A i∩good A J)=(bits G).real (A i)*(bits G).real (good A J) := by
    intro i J hi hn
    exact supported_independent (bad_supported d F i.val)
      (Supported.good (fun q : S => bad_supported d F q.val) J)
      (nonneighbors_disjoint hi hn)
  have hp := finite_asymmetric_local_lemma (bits G) A hA N w hw hprob hind Finset.univ
  obtain ⟨z,hz⟩ := nonempty_of_measureReal_ne_zero hp.ne'
  exact ⟨z,fun p hp => hz ⟨p,hp⟩ (Finset.mem_univ _)⟩

lemma bad_isOpen (d : ℕ→G) (F : ℕ→Finset G) (p : ℕ×G) : IsOpen (bad d F p) := by
  have he : bad d F p = ⋂ f∈F p.1, (edgeSuccess (p.2*f) (d p.1*(p.2*f)))ᶜ := by
    ext z
    simp only [bad_mem_iff,Set.mem_iInter,Set.mem_compl_iff,edgeSuccess,Set.mem_ofPred_eq]
  rw [he]
  apply isOpen_biInter_finset
  intro f hf
  have hs : edgeSuccess (p.2*f) (d p.1*(p.2*f)) =
      (fun z : G→Bool => z (p.2*f)) ⁻¹' {true} ∩
      (fun z : G→Bool => z (d p.1*(p.2*f))) ⁻¹' {false} := rfl
  rw [hs]
  exact ((isClosed_singleton.preimage (continuous_apply _)).inter
    (isClosed_singleton.preimage (continuous_apply _))).isOpen_compl

/-- All finite subfamilies are satisfiable, and the constraints are
clopen in the compact Cantor cube, even for uncountable G. -/
theorem syndetic_binary_labeling [Infinite G] (d : ℕ→G) (hd : ∀ i,d i≠1) :
    ∃ (z : G→Bool) (F : ℕ→Finset G), ∀ i g,
      ∃ f∈F i,z (g*f)=true ∧ z (d i*(g*f))=false := by
  classical
  let F := fun j => (Finset.range (sizes j)).map (Infinite.natEmbedding G)
  have hF : ∀ i,(F i).card=sizes i := by intro i; simp [F]
  have hfinite := finite_good_labeling d hd F hF
  have hglobal : ∃ z : G→Bool, ∀ p,z∉bad d F p := by
    by_contra hn
    have hc : Disjoint (Set.univ : Set (G→Bool)) (⋂ p, (bad d F p)ᶜ) := by
      rw [Set.disjoint_left]
      intro z _ hz
      apply hn
      exact ⟨z,fun p => Set.mem_iInter.1 hz p⟩
    obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subfamily_closed
      (fun p => (bad d F p)ᶜ) (fun p => (bad_isOpen d F p).isClosed_compl) hc
    obtain ⟨z,hz⟩ := hfinite S
    exact (Set.disjoint_left.1 hS) (Set.mem_univ z) (by
      simp only [Set.mem_iInter,Set.mem_compl_iff]; exact hz)
  obtain ⟨z,hz⟩ := hglobal
  refine ⟨z,F,?_⟩
  intro i g
  have h := hz (i,g)
  rw [bad_mem_iff] at h
  push Not at h
  exact h

#print axioms neighbor_count
#print axioms syndetic_binary_labeling
end
end InfiniteGroupRamsey
