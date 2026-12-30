import ExtremeWildNumbers

/-!
# Edge cover interaction (Anders–Foster-Greenwood–Garcia–Krawzik, Q7.8)

The "vertex covering" by selected edges is represented by a spanning
subgraph with no isolated vertices (an edge cover). No assumption of
proper edge colouring is made. The same actual wild-number definition
and surjective colour-family presentation as in ExtremeWildNumbers are used.
-/

namespace WildNumber
open SimpleGraph Set
open scoped Classical
noncomputable section
variable {V : Type*} {ι : Type*}

/-- Every vertex is incident to at least one selected edge. -/
def CoversVertices (W : SimpleGraph V) : Prop := ∀ v, ∃ w, W.Adj v w

theorem covers_iff_nontrivial_components (W : SimpleGraph V) :
    CoversVertices W ↔ ∀ v, ∃ w, w ≠ v ∧ W.Reachable v w := by
  constructor
  · intro h v
    obtain ⟨w,hw⟩ := h v
    exact ⟨w,hw.ne.symm,hw.reachable⟩
  · intro h v
    obtain ⟨w,hw,hr⟩ := h v
    exact hr.nonempty_neighborSet_left hw.symm

theorem connected_covers {G : SimpleGraph V} [Nontrivial V] (hG : G.Connected) :
    CoversVertices G := hG.preconnected.exists_adj_of_nontrivial

theorem covers_mono {A B : SimpleGraph V} (hle : A ≤ B) (h : CoversVertices A) :
    CoversVertices B := fun v => let ⟨w,hw⟩ := h v; ⟨w,hle hw⟩

/-- Graph obtained by deleting the edges incident to v, with v left as an
isolated vertex to retain the same underlying vertex type. Its other
components are precisely the components of G-v. -/
def avoidVertex (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ≠ v ∧ y ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem avoidVertex_le (G : SimpleGraph V) (v : V) : avoidVertex G v ≤ G := fun _ _ h => h.1

theorem avoidVertex_isolated (G : SimpleGraph V) (v : V) : ∀ w, ¬ (avoidVertex G v).Adj v w :=
  fun _ h => h.2.1 rfl

theorem avoidVertex_not_reachable {G : SimpleGraph V} {v x : V} (hx : x ≠ v) :
    ¬ (avoidVertex G v).Reachable x v := by
  intro h
  obtain ⟨w,hw⟩ := h.symm.nonempty_neighborSet_left hx.symm
  exact avoidVertex_isolated G v w hw

/-- The cut test for connectivity, using graph edges, not cardinal estimates. -/
theorem connected_iff_nontrivial_cuts (H : SimpleGraph V) [Nonempty V] :
    H.Connected ↔ ∀ A : Set V, A.Nonempty → Aᶜ.Nonempty →
      ∃ x ∈ A, ∃ y ∉ A, H.Adj x y := by
  constructor
  · exact connected_crosses H
  · intro h
    refine ⟨fun u v => ?_⟩
    by_contra hnv
    let A : Set V := {x | H.Reachable u x}
    obtain ⟨a,ha,b,hb,hab⟩ := h A ⟨u,Reachable.rfl⟩ ⟨v,hnv⟩
    exact hb ((show H.Reachable u a from ha).trans hab.reachable)

/-- The components of the induced deleted-vertex graph really are the
non-isolated-v components in the same-vertex-type representation. -/
theorem avoidVertex_reachable_iff_induce {G : SimpleGraph V} {v x y : V}
    (hx : x ≠ v) (hy : y ≠ v) :
    (avoidVertex G v).Reachable x y ↔
      (G.induce {z : V | z ≠ v}).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  constructor
  · intro hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil => exact Reachable.rfl
    | cons ha p ih =>
      exact (show (G.induce {z : V | z ≠ v}).Adj ⟨_,hx⟩ ⟨_,ha.2.2⟩ from ha.1).reachable.trans
        (ih ha.2.2 hy)
  · intro hr
    let f : G.induce {z : V | z ≠ v} →g avoidVertex G v :=
      {toFun := Subtype.val, map_rel' := fun {a b} hab => ⟨hab,a.2,b.2⟩}
    exact hr.map f

/-- For each component of G-v and each used colour there is a colour-i
edge from v into that component. -/
def CanOmitVertex {G : SimpleGraph V} (c : EdgeColoring G ι) (v : V) : Prop :=
  ∀ x : V, x ≠ v → ∀ i, ∃ y : V, y ≠ v ∧ (avoidVertex G v).Reachable x y ∧ (c.color i).Adj v y

/-- Exact individual-vertex omission criterion, first half of Q7.8. -/
theorem exists_wild_omitting_vertex_iff {G : SimpleGraph V} (hG : G.Connected)
    (c : EdgeColoring G ι) (v : V) :
    (∃ W : SimpleGraph V, Wild c W ∧ (∀ w, ¬ W.Adj v w)) ↔ CanOmitVertex c v := by
  constructor
  · rintro ⟨W,hW,homit⟩ x hx i
    let H := avoidVertex G v
    let A : Set V := {a | H.Reachable x a}
    have hv : v ∉ A := avoidVertex_not_reachable hx
    obtain ⟨a,ha,b,hb,hab⟩ :=
      connected_crosses (c.color i ⊔ W) (hW.2 i) A ⟨x,Reachable.rfl⟩ ⟨v,hv⟩
    have ha' : a ≠ v := fun h => hv (h ▸ ha)
    have habG : G.Adj a b := (sup_le (c.le i) hW.1) hab
    have hb' : b = v := by
      by_contra hne
      exact hb ((show H.Reachable x a from ha).trans
        (show H.Adj a b from ⟨habG,ha',hne⟩).reachable)
    subst b
    rcases (sup_adj _ _ _ _).mp hab with hc|hw
    · exact ⟨a,ha',ha,hc.symm⟩
    · exact False.elim (homit a hw.symm)
  · intro h
    let W := avoidVertex G v
    refine ⟨W,⟨avoidVertex_le _ _,?_⟩,avoidVertex_isolated _ _⟩
    intro i
    have : Nonempty V := hG.nonempty
    have hc (x : V) : (c.color i ⊔ W).Reachable x v := by
      by_cases hx : x = v
      · exact hx.symm ▸ Reachable.rfl
      · obtain ⟨y,_hy,hxy,hvy⟩ := h x hx i
        exact (hxy.mono le_sup_right).trans (hvy.symm.reachable.mono le_sup_left)
    exact ⟨fun x y => (hc x).trans (hc y).symm⟩

/-- Every wild subset is an edge cover exactly when no vertex passes the
component/colour omission criterion. -/
theorem all_wild_cover_iff {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι) :
    (∀ W : SimpleGraph V, Wild c W → CoversVertices W) ↔ ∀ v, ¬ CanOmitVertex c v := by
  constructor
  · intro h v hv
    obtain ⟨W,hW,homit⟩ := (exists_wild_omitting_vertex_iff hG c v).mpr hv
    obtain ⟨w,hw⟩ := h W hW v
    exact homit w hw
  · intro h W hW v
    by_contra! hm
    exact h v ((exists_wild_omitting_vertex_iff hG c v).mp ⟨W,hW,hm⟩)

/-- Explicit component/colour obstruction at each vertex. -/
theorem all_wild_cover_iff_component_obstruction {G : SimpleGraph V}
    (hG : G.Connected) (c : EdgeColoring G ι) :
    (∀ W : SimpleGraph V, Wild c W → CoversVertices W) ↔
      ∀ v : V, ∃ x : V, x ≠ v ∧ ∃ i, ∀ y,
        y ≠ v → (avoidVertex G v).Reachable x y → ¬ (c.color i).Adj v y := by
  rw [all_wild_cover_iff hG c]
  simp only [CanOmitVertex]
  push Not
  rfl

/-- Both induced sides have no isolated vertices. -/
def CoverableCut (G : SimpleGraph V) (A : Set V) : Prop :=
  A.Nonempty ∧ Aᶜ.Nonempty ∧ CoversVertices (G.induce A) ∧ CoversVertices (G.induce Aᶜ)

theorem within_cover_iff {G : SimpleGraph V} {A : Set V} :
    CoversVertices (withinGraph G A) ↔
      CoversVertices (G.induce A) ∧ CoversVertices (G.induce Aᶜ) := by
  constructor
  · intro h
    constructor
    · intro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := h x
      exact ⟨⟨y,hy.2.mp hx⟩,hy.1⟩
    · intro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := h x
      exact ⟨⟨y,fun h' => hx (hy.2.mpr h')⟩,hy.1⟩
  · rintro ⟨ha,hac⟩ x
    by_cases hx : x ∈ A
    · obtain ⟨⟨y,hy⟩,hadj⟩ := ha ⟨x,hx⟩
      exact ⟨y,hadj,⟨fun _ => hy,fun _ => hx⟩⟩
    · obtain ⟨⟨y,hy⟩,hadj⟩ := hac ⟨x,hx⟩
      exact ⟨y,hadj,⟨fun h => False.elim (hx h),fun h => False.elim (hy h)⟩⟩

/-- Every edge cover is wild exactly when every coverable nontrivial
vertex cut has an edge of each colour crossing it. -/
theorem all_covers_wild_iff {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι) :
    (∀ W : SimpleGraph V, W ≤ G → CoversVertices W → Wild c W) ↔
      ∀ A : Set V, CoverableCut G A → ∀ i, ∃ x ∈ A, ∃ y ∉ A, (c.color i).Adj x y := by
  constructor
  · intro h A hA i
    have hw := h _ (within_le G A) (within_cover_iff.mpr ⟨hA.2.2.1,hA.2.2.2⟩)
    obtain ⟨x,hx,y,hy,hxy⟩ :=
      connected_crosses _ (hw.2 i) A hA.1 hA.2.1
    refine ⟨x,hx,y,hy,?_⟩
    rcases (sup_adj _ _ _ _).mp hxy with hc|hw'
    · exact hc
    · exact False.elim (hy (hw'.2.mp hx))
  · intro h W hW hcov
    have : Nonempty V := hG.nonempty
    refine ⟨hW,fun i => (connected_iff_nontrivial_cuts _).mpr ?_⟩
    intro A ha hac
    by_cases hc : ∃ x ∈ A, ∃ y ∉ A, W.Adj x y
    · obtain ⟨x,hx,y,hy,hw⟩ := hc
      exact ⟨x,hx,y,hy,Or.inr hw⟩
    · have hcut (x y : V) (hxy : W.Adj x y) : x ∈ A ↔ y ∈ A :=
        ⟨fun hx => by_contra (fun hy => hc ⟨x,hx,y,hy,hxy⟩),
          fun hy => by_contra (fun hx => hc ⟨y,hy,x,hx,hxy.symm⟩)⟩
      have hle : W ≤ withinGraph G A := fun x y hxy => ⟨hW hxy,hcut x y hxy⟩
      have hA := within_cover_iff.mp (covers_mono hle hcov)
      obtain ⟨x,hx,y,hy,hxy⟩ := h A ⟨ha,hac,hA.1,hA.2⟩ i
      exact ⟨x,hx,y,hy,Or.inl hxy⟩

/-- The two classes coincide precisely when both structural conditions hold. -/
theorem wild_eq_covers_iff {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι) :
    (∀ W : SimpleGraph V, W ≤ G → (Wild c W ↔ CoversVertices W)) ↔
      (∀ v, ¬ CanOmitVertex c v) ∧
      (∀ A : Set V, CoverableCut G A → ∀ i, ∃ x ∈ A, ∃ y ∉ A, (c.color i).Adj x y) := by
  rw [← all_wild_cover_iff hG c, ← all_covers_wild_iff hG c]
  exact ⟨fun h => ⟨fun W hw => (h W hw.1).mp hw,fun W hW => (h W hW).mpr⟩,
    fun ⟨h₁,h₂⟩ W hw => ⟨h₁ W,h₂ W hw⟩⟩

/-- A union of connected components of W, stated without choosing
a representative for each connected component. -/
def ComponentUnion (W : SimpleGraph V) (A : Set V) : Prop :=
  ∀ x y, W.Reachable x y → (x ∈ A ↔ y ∈ A)

/-- Exact individual test: an edge set is wild iff every nontrivial union
cut of its connected components contains every colour. This is also
the cut characterization of colour-connected quotient graphs. -/
theorem wild_iff_component_cuts {G : SimpleGraph V} (hG : G.Connected)
    (c : EdgeColoring G ι) {W : SimpleGraph V} (hW : W ≤ G) :
    Wild c W ↔ ∀ A : Set V, A.Nonempty → Aᶜ.Nonempty → ComponentUnion W A →
      ∀ i, ∃ x ∈ A, ∃ y ∉ A, (c.color i).Adj x y := by
  constructor
  · intro h A ha hac hs i
    obtain ⟨x,hx,y,hy,hxy⟩ := connected_crosses _ (h.2 i) A ha hac
    refine ⟨x,hx,y,hy,?_⟩
    rcases (sup_adj _ _ _ _).mp hxy with hc|hw
    · exact hc
    · exact False.elim (hy ((hs x y hw.reachable).mp hx))
  · intro h
    have : Nonempty V := hG.nonempty
    refine ⟨hW,fun i => (connected_iff_nontrivial_cuts _).mpr ?_⟩
    intro A ha hac
    by_cases hc : ∃ x ∈ A, ∃ y ∉ A, W.Adj x y
    · obtain ⟨x,hx,y,hy,hw⟩ := hc
      exact ⟨x,hx,y,hy,Or.inr hw⟩
    · have hcut (x y : V) (hxy : W.Adj x y) : x ∈ A ↔ y ∈ A :=
        ⟨fun hx => by_contra (fun hy => hc ⟨x,hx,y,hy,hxy⟩),
          fun hy => by_contra (fun hx => hc ⟨y,hy,x,hx,hxy.symm⟩)⟩
      have hs : ComponentUnion W A := fun x y hr => reachable_preserves (· ∈ A) hcut hr
      obtain ⟨x,hx,y,hy,hxy⟩ := h A ha hac hs i
      exact ⟨x,hx,y,hy,Or.inl hxy⟩

/-- A partition is a genuine equivalence relation on the vertex set.
Its number of blocks is the cardinal of its quotient. -/
def BlockCount (s : Setoid V) : ℕ := Nat.card (Quotient s)

/-- Admissible connected-block partition. Every equivalence class induces
a connected graph, and every nontrivial union of classes has an edge of
every used colour across it. -/
def AdmissiblePartition {G : SimpleGraph V} (c : EdgeColoring G ι) (s : Setoid V) : Prop :=
  (∀ v, (G.induce {x | s.r x v}).Connected) ∧
    ∀ A : Set V, A.Nonempty → Aᶜ.Nonempty →
      (∀ x y, s.r x y → (x ∈ A ↔ y ∈ A)) →
      ∀ i, ∃ x ∈ A, ∃ y ∉ A, (c.color i).Adj x y

/-- An admissible partition has the greatest possible number of blocks. -/
def MaximumAdmissible {G : SimpleGraph V} (c : EdgeColoring G ι) (s : Setoid V) : Prop :=
  AdmissiblePartition c s ∧ ∀ t, AdmissiblePartition c t → BlockCount t ≤ BlockCount s

/-- Precisely the partition convention "no singleton block". -/
def NoSingletonBlock (s : Setoid V) : Prop := ∀ v, ∃ w, w ≠ v ∧ s.r v w

theorem partition_of_cover_iff (W : SimpleGraph V) :
    CoversVertices W ↔ NoSingletonBlock W.reachableSetoid :=
  covers_iff_nontrivial_components W

/-- Keep all graph edges internal to the given partition blocks. -/
def partitionGraph (G : SimpleGraph V) (s : Setoid V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s.r x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,s.symm h.2⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem partitionGraph_le (G : SimpleGraph V) (s : Setoid V) : partitionGraph G s ≤ G :=
  fun _ _ h => h.1

theorem partitionGraph_reachable_iff {G : SimpleGraph V} {s : Setoid V}
    (hc : ∀ v, (G.induce {x | s.r x v}).Connected) (x y : V) :
    (partitionGraph G s).Reachable x y ↔ s.r x y := by
  constructor
  · intro h
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact s.refl _
    | cons ha p ih => exact s.trans ha.2 ih
  · intro hxy
    let f : G.induce {z | s.r z x} →g partitionGraph G s := {
      toFun := Subtype.val
      map_rel' := fun {a b} hab => ⟨hab,s.trans a.2 (s.symm b.2)⟩ }
    exact ((hc x).preconnected ⟨x,s.refl x⟩ ⟨y,s.symm hxy⟩).map f

theorem admissible_reachable_iff_wild {G : SimpleGraph V} (hG : G.Connected)
    (c : EdgeColoring G ι) {W : SimpleGraph V} (hWG : W ≤ G) :
    AdmissiblePartition c W.reachableSetoid ↔ Wild c W := by
  rw [wild_iff_component_cuts hG c hWG]
  have hblocks (v : V) : (G.induce {x | W.reachableSetoid.r x v}).Connected := by
    have he : {x | W.reachableSetoid.r x v} = (W.connectedComponentMk v).supp := by
      ext x
      rw [ConnectedComponent.mem_supp_iff,ConnectedComponent.eq]
      rfl
    rw [he]
    exact Connected.mono (fun _ _ h => hWG h) (W.connectedComponentMk v).connected_toSimpleGraph
  exact ⟨fun h => h.2, fun h => ⟨hblocks,h⟩⟩

/-- For every admissible partition, there is a colour-connecting spanning
forest with exactly those components, obtained from the actual induced
blocks of G rather than posited as an abstract witness. -/
theorem admissible_partition_forest {G : SimpleGraph V} (hG : G.Connected)
    (c : EdgeColoring G ι) {s : Setoid V} (hs : AdmissiblePartition c s) :
    ∃ F : SimpleGraph V, Wild c F ∧ F.IsAcyclic ∧ F.reachableSetoid = s := by
  obtain ⟨F,hF,hacyc,hreach⟩ := (partitionGraph G s).exists_isAcyclic_reachable_eq_le
  have he : F.reachableSetoid = s := by
    apply Setoid.ext
    intro x y
    change F.Reachable x y ↔ s.r x y
    rw [hreach]
    exact partitionGraph_reachable_iff hs.1 x y
  have hFG : F ≤ G := hF.trans (partitionGraph_le G s)
  exact ⟨F,(admissible_reachable_iff_wild hG c hFG).mp (he.symm ▸ hs),hacyc,he⟩

/-- The actual wild minimizer; definition includes colour connectivity
rather than merely comparing cardinalities. -/
def IdealWild {G : SimpleGraph V} (hG : G.Connected) (c : EdgeColoring G ι)
    (W : SimpleGraph V) : Prop := Wild c W ∧ W.edgeSet.ncard = wld hG c

/-- Every minimizer is a forest, not just some minimizer. -/
theorem ideal_wild_isAcyclic {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (c : EdgeColoring G ι) {W : SimpleGraph V} (h : IdealWild hG c W) : W.IsAcyclic := by
  obtain ⟨F,hFW,hF,hWF,_⟩ := wild_spanning_forest c h.1
  have he : F.edgeSet = W.edgeSet := Set.eq_of_subset_of_ncard_le (edgeSet_mono hFW)
    (h.2.trans_le (wld_le hG c hWF))
  exact (edgeSet_inj.mp he) ▸ hF

theorem forest_partition_card {W : SimpleGraph V} [Finite V] (hW : W.IsAcyclic) :
    W.edgeSet.ncard + BlockCount W.reachableSetoid = Nat.card V :=
  hW.ncard_edgeSet_add_card_connectedComponent

/-- The maximum admissible block count exists and gives the optimum
number of wild edges, for all finite connected simple graphs. -/
theorem optimal_partition_formula {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (c : EdgeColoring G ι) :
    ∃ s : Setoid V, MaximumAdmissible c s ∧ wld hG c + BlockCount s = Nat.card V := by
  obtain ⟨F,hF,hWF,hsize⟩ := wld_min_forest hG c
  let s := F.reachableSetoid
  have hs : AdmissiblePartition c s := (admissible_reachable_iff_wild hG c hWF.1).mpr hWF
  have hcard := forest_partition_card hF
  rw [hsize] at hcard
  refine ⟨s,⟨hs,?_⟩,hcard⟩
  intro t ht
  obtain ⟨T,hWT,hT,hrel⟩ := admissible_partition_forest hG c ht
  have htcard := forest_partition_card hT
  rw [hrel] at htcard
  have hw := wld_le hG c hWT
  change wld hG c + BlockCount s = Nat.card V at hcard
  omega

/-- Exact individual ideality test in terms only of a forest and a maximum
admissible partition. This includes the color-connecting requirement. -/
theorem ideal_iff_forest_maximum_partition {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (c : EdgeColoring G ι) {W : SimpleGraph V} (hWG : W ≤ G) :
    IdealWild hG c W ↔ W.IsAcyclic ∧ MaximumAdmissible c W.reachableSetoid := by
  constructor
  · intro h
    have hF := ideal_wild_isAcyclic hG c h
    have hf := forest_partition_card hF
    have hcard : wld hG c + BlockCount W.reachableSetoid = Nat.card V := h.2 ▸ hf
    refine ⟨hF,⟨(admissible_reachable_iff_wild hG c hWG).mpr h.1,?_⟩⟩
    intro t ht
    obtain ⟨T,hWT,hT,he⟩ := admissible_partition_forest hG c ht
    have htcard := forest_partition_card hT
    rw [he] at htcard
    have hle := wld_le hG c hWT
    omega
  · rintro ⟨hF,hs⟩
    have hW := (admissible_reachable_iff_wild hG c hWG).mp hs.1
    have hf := forest_partition_card hF
    obtain ⟨t,ht,hcard⟩ := optimal_partition_formula hG c
    have hb := hs.2 t ht.1
    have hle := wld_le hG c hW
    exact ⟨hW,by omega⟩

/-- The exact existence condition for an ideal wild edge cover. -/
theorem exists_ideal_cover_iff {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (c : EdgeColoring G ι) :
    (∃ W : SimpleGraph V, IdealWild hG c W ∧ CoversVertices W) ↔
      ∃ s : Setoid V, MaximumAdmissible c s ∧ NoSingletonBlock s := by
  constructor
  · rintro ⟨W,hW,hcover⟩
    exact ⟨W.reachableSetoid,((ideal_iff_forest_maximum_partition hG c hW.1.1).mp hW).2,
      (partition_of_cover_iff W).mp hcover⟩
  · rintro ⟨s,hs,hcover⟩
    obtain ⟨F,hWF,hF,he⟩ := admissible_partition_forest hG c hs.1
    refine ⟨F,(ideal_iff_forest_maximum_partition hG c hWF.1).mpr ⟨hF,he.symm ▸ hs⟩,?_⟩
    exact (partition_of_cover_iff F).mpr (he.symm ▸ hcover)

/-- Precisely when every ideal wild set is an edge cover. -/
theorem all_ideal_cover_iff {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (c : EdgeColoring G ι) :
    (∀ W : SimpleGraph V, IdealWild hG c W → CoversVertices W) ↔
      ∀ s : Setoid V, MaximumAdmissible c s → NoSingletonBlock s := by
  constructor
  · intro h s hs
    obtain ⟨F,hWF,hF,he⟩ := admissible_partition_forest hG c hs.1
    have hI := (ideal_iff_forest_maximum_partition hG c hWF.1).mpr ⟨hF,he.symm ▸ hs⟩
    exact he ▸ (partition_of_cover_iff F).mp (h F hI)
  · intro h W hW
    have hs := ((ideal_iff_forest_maximum_partition hG c hW.1.1).mp hW).2
    exact (partition_of_cover_iff W).mpr (h _ hs)

#print axioms admissible_partition_forest
#print axioms optimal_partition_formula
#print axioms ideal_iff_forest_maximum_partition
#print axioms exists_ideal_cover_iff
#print axioms all_ideal_cover_iff

/-- The source paper permits nonproper colourings; this is the extra
properness hypothesis for the simplified vertex-omission criterion. -/
def ProperColoring {G : SimpleGraph V} (c : EdgeColoring G ι) : Prop :=
  ∀ i v x y, (c.color i).Adj v x → (c.color i).Adj v y → x = y

/-- Deleting a vertex leaves at least two connected components. -/
def IsCutVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∃ x : V, x ≠ v ∧ ∃ y : V, y ≠ v ∧ ¬ (avoidVertex G v).Reachable x y

theorem proper_omit_iff {G : SimpleGraph V} [Nontrivial V] [Nonempty ι]
    (c : EdgeColoring G ι) (hp : ProperColoring c) (v : V) :
    CanOmitVertex c v ↔ ¬ IsCutVertex G v ∧ ∀ i, ∃ y, (c.color i).Adj v y := by
  constructor
  · intro h
    constructor
    · rintro ⟨x,hx,y,hy,hn⟩
      obtain ⟨i⟩ := ‹Nonempty ι›
      obtain ⟨a,_ha,hxa,hva⟩ := h x hx i
      obtain ⟨b,_hb,hyb,hvb⟩ := h y hy i
      have he := hp i v a b hva hvb
      exact hn (hxa.trans (he.symm ▸ hyb.symm))
    · intro i
      obtain ⟨x,hx⟩ := exists_ne v
      obtain ⟨y,_hy,_hr,hadj⟩ := h x hx i
      exact ⟨y,hadj⟩
  · rintro ⟨hn,hinc⟩ x hx i
    obtain ⟨y,hy⟩ := hinc i
    have hyv : y ≠ v := hy.ne.symm
    refine ⟨y,hyv,?_,hy⟩
    by_contra hnr
    exact hn ⟨x,hx,y,hyv,hnr⟩

theorem proper_all_wild_cover_iff {G : SimpleGraph V} [Nontrivial V] [Nonempty ι]
    (hG : G.Connected) (c : EdgeColoring G ι) (hp : ProperColoring c) :
    (∀ W : SimpleGraph V, Wild c W → CoversVertices W) ↔
      ∀ v, IsCutVertex G v ∨ ∃ i, ∀ y, ¬(c.color i).Adj v y := by
  rw [all_wild_cover_iff hG c]
  simp_rw [proper_omit_iff c hp]
  push Not
  constructor
  · intro h v
    by_cases hv : IsCutVertex G v
    · exact Or.inl hv
    · exact Or.inr (h v hv)
  · intro h v hv
    exact (h v).resolve_left hv

#print axioms proper_all_wild_cover_iff

/-- A matching, as an actual edge set on V with pairwise disjoint
endpoints. Equivalently every vertex has at most one neighbour. -/
def MatchingGraph (M : SimpleGraph V) : Prop :=
  ∀ v x y, M.Adj v x → M.Adj v y → x = y

def MatchSize (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ M : SimpleGraph V, M ≤ G ∧ MatchingGraph M ∧ M.edgeSet.ncard = n

/-- Matching number: maximum cardinality of an actual matching in G. -/
def matchingNumber (G : SimpleGraph V) : ℕ :=
  Nat.findGreatest (MatchSize G) G.edgeSet.ncard

theorem matchingNumber_exists (G : SimpleGraph V) :
    ∃ M : SimpleGraph V, M ≤ G ∧ MatchingGraph M ∧ M.edgeSet.ncard = matchingNumber G := by
  change MatchSize G (Nat.findGreatest (MatchSize G) G.edgeSet.ncard)
  apply Nat.findGreatest_spec (m := 0) (P := MatchSize G) (Nat.zero_le _)
  refine ⟨⊥,bot_le,?_ ,by simp⟩
  intro v x y h _
  exact False.elim h

theorem matchingNumber_ge {G M : SimpleGraph V} [Finite V] (hM : M ≤ G)
    (hm : MatchingGraph M) : M.edgeSet.ncard ≤ matchingNumber G :=
  Nat.le_findGreatest (Set.ncard_mono (edgeSet_mono hM)) ⟨M,hM,hm,rfl⟩

/-- The support of a matching consists of exactly two endpoints for each
selected edge, proved by the finite handshaking identity. -/
theorem matching_support_card {M : SimpleGraph V} [Finite V] (hM : MatchingGraph M) :
    M.support.ncard = 2 * M.edgeSet.ncard := by
  let _ : Fintype V := Fintype.ofFinite V
  have hd (v : V) : M.degree v = if v ∈ M.support then 1 else 0 := by
    by_cases hv : v ∈ M.support
    · obtain ⟨w,hw⟩ := M.mem_support.mp hv
      simp only [hv,ite_true,degree_eq_one_iff_existsUnique_adj]
      exact ⟨w,hw,fun y hy => hM v y w hy hw⟩
    · simp only [hv,ite_false]
      exact (M.degree_eq_zero_iff_notMem_support v).mpr hv
  have he := M.sum_degrees_eq_twice_card_edges
  have hs : M.edgeFinset.card = M.edgeSet.ncard := by
    rw [M.edgeFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  rw [hs] at he
  have hsum : ∑ v : V, M.degree v = M.support.ncard := by
    rw [Finset.sum_congr rfl (fun v _ => hd v),Finset.sum_boole]
    have ht : M.support.toFinset = Finset.univ.filter (· ∈ M.support) := by ext v; simp
    rw [← ht,Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    rfl
  exact hsum.symm.trans he

/-- From any graph with no isolated vertices choose one edge per connected
component; those edges form a matching. -/
theorem matching_of_components {W : SimpleGraph V} [Finite V] (hW : CoversVertices W) :
    ∃ M : SimpleGraph V, M ≤ W ∧ MatchingGraph M ∧
      M.edgeSet.ncard = Nat.card W.ConnectedComponent := by
  have hchoose (C : W.ConnectedComponent) :
      ∃ u v : V, W.connectedComponentMk u = C ∧ W.Adj u v := by
    induction C using ConnectedComponent.ind with
    | h u =>
      obtain ⟨v,hv⟩ := hW u
      exact ⟨u,v,rfl,hv⟩
  choose a b ha hab using hchoose
  have hb (C : W.ConnectedComponent) : W.connectedComponentMk (b C) = C :=
    (ConnectedComponent.eq.mpr (hab C).reachable.symm).trans (ha C)
  let f : W.ConnectedComponent → Sym2 V := fun C => s(a C,b C)
  have hfC {C : W.ConnectedComponent} {x y : V} (he : f C = s(x,y)) :
      W.connectedComponentMk x = C := by
    rcases Sym2.eq_iff.mp he with ⟨hx,_hy⟩|⟨_hy,hx⟩
    · rw [← hx]; exact ha C
    · rw [← hx]; exact hb C
  have hfinj : Function.Injective f := by
    intro C D he
    exact (ha D).symm.trans (hfC (show f C = s(a D,b D) from he))
      |>.symm
  let S := Set.range f
  have hS : S ⊆ W.edgeSet := by
    rintro e ⟨C,rfl⟩
    exact hab C
  let M := fromEdgeSet S
  have hEq : M.edgeSet = S := from_subset_edges hS
  have hMW : M ≤ W := (fromEdgeSet_le W).mpr (Set.sdiff_subset.trans hS)
  refine ⟨M,hMW,?_,by rw [hEq]; exact Set.ncard_range_of_injective hfinj⟩
  intro v x y hx hy
  have hx' : s(v,x) ∈ S := hEq ▸ (show s(v,x) ∈ M.edgeSet from hx)
  have hy' : s(v,y) ∈ S := hEq ▸ (show s(v,y) ∈ M.edgeSet from hy)
  obtain ⟨C,hC⟩ := hx'
  obtain ⟨D,hD⟩ := hy'
  have hCD : C = D := (hfC hC).symm.trans (hfC hD)
  subst D
  have he : s(v,x) = s(v,y) := hC.symm.trans hD
  rcases Sym2.eq_iff.mp he with ⟨_,hxy⟩|⟨hvy,hxv⟩
  · exact hxy
  · exact False.elim (hx.ne hxv.symm)

/-- Every edge cover has at least n minus the matching number edges. -/
theorem edge_cover_size_lower {G W : SimpleGraph V} [Finite V] (hWG : W ≤ G)
    (hcover : CoversVertices W) : Nat.card V - matchingNumber G ≤ W.edgeSet.ncard := by
  obtain ⟨F,hFW,hF,hreach⟩ := W.exists_isAcyclic_reachable_eq_le
  have hFc : CoversVertices F := (covers_iff_nontrivial_components F).mpr (by
    rw [hreach]
    exact (covers_iff_nontrivial_components W).mp hcover)
  obtain ⟨M,hMF,hM,hsize⟩ := matching_of_components hFc
  have hM' := matchingNumber_ge (hMF.trans (hFW.trans hWG)) hM
  have hFsize := hF.ncard_edgeSet_add_card_connectedComponent
  have hbound := Set.ncard_mono (edgeSet_mono hFW)
  omega

/-- Extend a maximum matching to an edge cover by adding one chosen
incident edge for each unmatched vertex. The graph must lack isolates. -/
theorem edge_cover_size_attained {G : SimpleGraph V} [Finite V] (hG : CoversVertices G) :
    ∃ W : SimpleGraph V, W ≤ G ∧ CoversVertices W ∧
      W.edgeSet.ncard = Nat.card V - matchingNumber G := by
  obtain ⟨M,hMG,hM,hmsize⟩ := matchingNumber_exists G
  have hmsupp := matching_support_card hM
  choose a ha using hG
  let f : ↑(M.supportᶜ : Set V) → Sym2 V := fun x => s(x.1,a x.1)
  let S : Set (Sym2 V) := M.edgeSet ∪ Set.range f
  have hf : Set.range f ⊆ G.edgeSet := by
    rintro e ⟨x,rfl⟩
    exact ha x.1
  have hS : S ⊆ G.edgeSet := Set.union_subset (edgeSet_mono hMG) hf
  let W := fromEdgeSet S
  have he : W.edgeSet = S := from_subset_edges hS
  have hWG : W ≤ G := (fromEdgeSet_le G).mpr (Set.sdiff_subset.trans hS)
  have hW : CoversVertices W := by
    intro x
    by_cases hx : x ∈ M.support
    · obtain ⟨y,hy⟩ := M.mem_support.mp hx
      refine ⟨y,?_⟩
      change s(x,y) ∈ W.edgeSet
      rw [he]
      exact Or.inl hy
    · refine ⟨a x,?_⟩
      change s(x,a x) ∈ W.edgeSet
      rw [he]
      exact Or.inr ⟨⟨x,hx⟩,rfl⟩
  have hsum := Set.ncard_compl_add_ncard M.support
  have hfrange : (Set.range f).ncard ≤ (M.supportᶜ).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
  have hupper : W.edgeSet.ncard ≤ M.edgeSet.ncard + (M.supportᶜ).ncard :=
    he ▸ (Set.ncard_union_le M.edgeSet (Set.range f)).trans (Nat.add_le_add_left hfrange _)
  have hlower := edge_cover_size_lower hWG hW
  refine ⟨W,hWG,hW,?_⟩
  omega

/-- Minimum edge covers are the actual subgraphs attaining the exact
matching-number lower bound. -/
def MinimumEdgeCover (G W : SimpleGraph V) : Prop :=
  W ≤ G ∧ CoversVertices W ∧ W.edgeSet.ncard = Nat.card V - matchingNumber G

/-- If every wild set covers vertices, the matching bound is a lower
bound on the wild number, and equality means that some minimum edge
cover is wild. -/
theorem wild_matching_lower_and_equality {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (c : EdgeColoring G ι)
    (h : ∀ W : SimpleGraph V, Wild c W → CoversVertices W) :
    Nat.card V - matchingNumber G ≤ wld hG c ∧
      (wld hG c = Nat.card V - matchingNumber G ↔
        ∃ W : SimpleGraph V, MinimumEdgeCover G W ∧ Wild c W) := by
  obtain ⟨W,hW,he⟩ := wld_exists hG c
  have hw := h W hW
  have hl : Nat.card V - matchingNumber G ≤ wld hG c := he ▸ edge_cover_size_lower hW.1 hw
  refine ⟨hl,?_⟩
  constructor
  · intro hEq
    exact ⟨W,⟨hW.1,hw,he.trans hEq⟩,hW⟩
  · rintro ⟨X,hX,hWX⟩
    exact le_antisymm ((wld_le hG c hWX).trans_eq hX.2.2) hl

/-- If the two edge-set classes coincide, their ideal/minimum members
coincide, and the wild number is n minus the matching number. -/
theorem coincident_wild_cover_optima {G : SimpleGraph V} [Finite V] [Nontrivial V]
    (hG : G.Connected) (c : EdgeColoring G ι)
    (h : ∀ W : SimpleGraph V, W ≤ G → (Wild c W ↔ CoversVertices W)) :
    wld hG c = Nat.card V - matchingNumber G ∧
      ∀ W : SimpleGraph V, IdealWild hG c W ↔ MinimumEdgeCover G W := by
  obtain ⟨W,hWG,hW,hsize⟩ := edge_cover_size_attained (connected_covers hG)
  have hEq := (wild_matching_lower_and_equality hG c (fun X hX => (h X hX.1).mp hX)).2.mpr
    ⟨W,⟨hWG,hW,hsize⟩,(h W hWG).mpr hW⟩
  refine ⟨hEq,fun X => ?_⟩
  exact ⟨fun hX => ⟨hX.1.1,(h X hX.1.1).mp hX.1,hX.2.trans hEq⟩,
    fun hX => ⟨(h X hX.1).mpr hX.2.1,hX.2.2.trans hEq.symm⟩⟩

#print axioms matching_support_card
#print axioms matching_of_components
#print axioms edge_cover_size_lower
#print axioms edge_cover_size_attained
#print axioms wild_matching_lower_and_equality
#print axioms coincident_wild_cover_optima

/-- Quotient colour graph on the actual quotient of the vertices by a
partition: two different blocks are adjacent precisely when the colour
has an edge between them. Parallel images are irrelevant to connectivity. -/
def quotientColorGraph (H : SimpleGraph V) (s : Setoid V) : SimpleGraph (Quotient s) where
  Adj p q := p ≠ q ∧ ∃ x y : V, Quotient.mk s x = p ∧ Quotient.mk s y = q ∧ H.Adj x y
  symm := ⟨fun _ _ h => by
    obtain ⟨hn,x,y,hx,hy,hh⟩ := h
    exact ⟨hn.symm,y,x,hy,hx,hh.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem quotient_color_connected_iff_cuts (H : SimpleGraph V) (s : Setoid V) [Nonempty V] :
    (quotientColorGraph H s).Connected ↔
      ∀ A : Set V, A.Nonempty → Aᶜ.Nonempty →
        (∀ x y, s.r x y → (x ∈ A ↔ y ∈ A)) → ∃ x ∈ A, ∃ y ∉ A, H.Adj x y := by
  constructor
  · intro hc A ha hac hs
    let B : Set (Quotient s) := {q | ∃ x ∈ A, Quotient.mk s x = q}
    have hB (x : V) : Quotient.mk s x ∈ B ↔ x ∈ A := by
      constructor
      · rintro ⟨y,hy,he⟩
        exact (hs y x (Quotient.eq.mp he)).mp hy
      · exact fun hx => ⟨x,hx,rfl⟩
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hac
    obtain ⟨p,hp,q,hq,_,x,y,hx,hy,hxy⟩ := connected_crosses _ hc B
      ⟨Quotient.mk s a,(hB a).mpr ha⟩ ⟨Quotient.mk s b,fun h => hb ((hB b).mp h)⟩
    exact ⟨x,(hB x).mp (hx.symm ▸ hp),y,fun h => hq (hy ▸ (hB y).mpr h),hxy⟩
  · intro h
    have : Nonempty (Quotient s) := Nonempty.map (Quotient.mk s) ‹Nonempty V›
    apply (connected_iff_nontrivial_cuts _).mpr
    intro B hb hbc
    let A : Set V := {x | Quotient.mk s x ∈ B}
    have ha : A.Nonempty := by
      obtain ⟨q,hq⟩ := hb
      rcases Quotient.exists_rep q with ⟨x,he⟩
      refine ⟨x,?_⟩
      change Quotient.mk s x ∈ B
      exact he.symm ▸ hq
    have hac : Aᶜ.Nonempty := by
      obtain ⟨q,hq⟩ := hbc
      rcases Quotient.exists_rep q with ⟨x,he⟩
      refine ⟨x,?_⟩
      change Quotient.mk s x ∉ B
      exact he.symm ▸ hq
    have hs (x y : V) (hxy : s.r x y) : x ∈ A ↔ y ∈ A := by
      change Quotient.mk s x ∈ B ↔ Quotient.mk s y ∈ B
      rw [show Quotient.mk s x = Quotient.mk s y from Quotient.sound hxy]
    obtain ⟨x,hx,y,hy,hxy⟩ := h A ha hac hs
    refine ⟨Quotient.mk s x,hx,Quotient.mk s y,hy,?_,x,y,rfl,rfl,hxy⟩
    intro he
    apply hy
    change Quotient.mk s y ∈ B
    exact he ▸ (show Quotient.mk s x ∈ B from hx)

/-- Individual edge cover: wild connectivity holds exactly when every
colour's quotient on its connected components is connected. -/
theorem wild_iff_connected_quotient_colors {G : SimpleGraph V} (hG : G.Connected)
    (c : EdgeColoring G ι) {W : SimpleGraph V} (hWG : W ≤ G) :
    Wild c W ↔ ∀ i, (quotientColorGraph (c.color i) W.reachableSetoid).Connected := by
  have : Nonempty V := hG.nonempty
  rw [wild_iff_component_cuts hG c hWG]
  constructor
  · intro h i
    apply (quotient_color_connected_iff_cuts _ _).mpr
    exact fun A ha hac hs => h A ha hac hs i
  · intro h A ha hac hs i
    exact (quotient_color_connected_iff_cuts _ _).mp (h i) A ha hac hs

/-- The exact-size definition of minimum edge cover really is the
minimum-cardinality condition against every edge cover. -/
theorem minimum_edge_cover_iff_minimal_size {G W : SimpleGraph V} [Finite V]
    (hG : CoversVertices G) :
    MinimumEdgeCover G W ↔ W ≤ G ∧ CoversVertices W ∧
      ∀ X : SimpleGraph V, X ≤ G → CoversVertices X → W.edgeSet.ncard ≤ X.edgeSet.ncard := by
  constructor
  · rintro ⟨hW,hc,he⟩
    exact ⟨hW,hc,fun X hX hcX => he.trans_le (edge_cover_size_lower hX hcX)⟩
  · rintro ⟨hW,hc,hmin⟩
    obtain ⟨X,hX,hcX,he⟩ := edge_cover_size_attained hG
    exact ⟨hW,hc,le_antisymm ((hmin X hX hcX).trans_eq he) (edge_cover_size_lower hW hc)⟩

#print axioms wild_iff_connected_quotient_colors
#print axioms minimum_edge_cover_iff_minimal_size

#print axioms exists_wild_omitting_vertex_iff
#print axioms all_wild_cover_iff_component_obstruction
#print axioms all_covers_wild_iff
#print axioms wild_eq_covers_iff
#print axioms wild_iff_component_cuts
end
end WildNumber
