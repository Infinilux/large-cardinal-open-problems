import Mitchell.Enumeration

/-! # Reduction to ordinal supports -/
namespace Mitchell
open V
universe u
variable {A : Ladder.{u}} {j f : A.Carrier → A.Carrier}

/-- Any seed b below the common height is the value of the image
of a bounded table at a single ordinal. -/
theorem ordinal_seed (hj : Start j) (hf : Good f) (b : A.Carrier) :
    ∃ a F : A.Carrier, Ordinal (A.inc a) ∧ f F •ᵣ a = b := by
  obtain ⟨n, hn⟩ := hf.cover b
  obtain ⟨K,F,ho,he⟩ := A.enumeration hj n
  have hp : FO (fun z : A.Carrier => ∀ x, x ∈ᵣ π₁ z →
    ∃ a, a ∈ᵣ π₁ (π₂ z) ∧ π₂ (π₂ z) •ᵣ a = x) := by first_order
  have e := hf.transfer hp ⟪L[n], ⟪K,F⟫⟫
  simp only [hf.pair, Rank.left_pair, Rank.right_pair] at e
  obtain ⟨a,ha,ea⟩ := e.mpr he b hn
  have hk := (elementary_J hf).ord (transitive hf) ho
  rw [A.J_inc] at hk
  exact ⟨a,F,hk.member ha,ea⟩

/-- Single ordinal seeds already give the entire transitive target. -/
theorem ordinal_representative (hj : Start j) (hf : Good f) (z) :
    Ult hf z ↔ ∃ a : A.Carrier, Ordinal (A.inc a) ∧
      ∃ F : A.Carrier → V.{u}, Rep.collapse hf ⟨a,F⟩ = z := by
  constructor
  · rintro ⟨r,rfl⟩
    obtain ⟨a,B,ho,he⟩ := ordinal_seed hj hf r.seed
    refine ⟨a,ho,fun x => r.val (B •ᵣ x), Rep.collapse_sound hf ?_⟩
    change Star f (fun z => r.val (B •ᵣ π₁ z) = r.val (π₂ z)) ⟪a,r.seed⟫
    have ht : Term (fun z : A.Carrier => ⟪π₂ z, π₁ z •ᵣ π₂ z⟫) := by first_order
    have e := hf.toMap.reindex ht B a (fun z => r.val (B •ᵣ π₁ z) = r.val (π₂ z))
    simp only [Rank.left_pair, Rank.right_pair, he] at e
    exact e.mpr (hf.toMap.top _)
  · rintro ⟨a,_,F,he⟩
    exact ⟨⟨a,F⟩,he⟩

/-- Give the representation also as actual evaluation in the full
embedding. The graph has ground domain V_λ and arbitrary rank values. -/
noncomputable def tableV (A : Ladder.{u}) (F : A.Carrier → V.{u}) :=
  collect (fun i => op (A.inc i) (F i))

theorem tableV_edge {F : A.Carrier → V.{u}} (x : A.Carrier) (y : V.{u}) :
    op (A.inc x) y ∈ᵥ tableV A F ↔ F x = y := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := mem_collect.mp h
    have he := A.inc_inj (op_inj ha).1
    rw [← he]
    exact (op_inj ha).2
  · rintro rfl
    exact mem_collect.mpr ⟨x,rfl⟩

/-- Operations on representatives commute with Kuratowski pairing. -/
theorem collapse_op {X : Type u} [Rank X] {g : X → X} (hg : Good g)
    (a : X) (F G : X → V.{u}) :
    Rep.collapse hg ⟨a, fun x => op (F x) (G x)⟩ =
      op (Rep.collapse hg ⟨a,F⟩) (Rep.collapse hg ⟨a,G⟩) := by
  let W : Fin 3 → X → V.{u} := push F (push G (push (fun x => op (F x) (G x)) Fin.elim0))
  have h := bd_op (x := fun v : Env 3 => v 0) (y := fun v => v 1) (z := fun v => v 2)
    ⟨0, fun _ => rfl⟩ ⟨1, fun _ => rfl⟩ ⟨2, fun _ => rfl⟩
  obtain ⟨p,hp⟩ := h
  symm
  apply (hp (Ult hg) (transitive hg) (fun i => Rep.collapse hg ⟨a,W i⟩)
    (fun _ => ⟨_,rfl⟩)).mp
  apply (los hg p a W).mpr
  exact (hg.toMap.top _).mono hg.toMap (fun x _ =>
    (hp AllV (fun _ _ => trivial) (fun i => W i x) (fun _ => trivial)).mpr rfl)

theorem J_const {X : Type u} [Rank X] {g : X → X} (hg : Good g)
    (x : V.{u}) (s : X) : J hg x = Rep.collapse hg ⟨s, fun _ => x⟩ :=
  Rep.collapse_sound hg ((hg.toMap.top _).mono hg.toMap (fun _ _ => rfl))

theorem evaluated (hf : Good f) (a : A.Carrier) (F : A.Carrier → V.{u}) :
    op (A.inc a) (Rep.collapse hf ⟨a,F⟩) ∈ᵥ J hf (tableV A F) := by
  have e : Rep.collapse hf ⟨a,A.inc⟩ = A.inc a := by
    rw [← A.base_eq]
    exact Rep.collapse_point A.founded hf a
  rw [← e, ← collapse_op, J_const hf _ a, Rep.collapse_el]
  apply (Rep.same_seed hf.toMap _ _ _ _).mpr
  exact (hf.toMap.top _).mono hf.toMap (fun x _ => (tableV_edge x _).mpr rfl)

theorem generated (hj : Start j) (hf : Good f) {z} (hz : Ult hf z) :
    ∃ a : V.{u}, a ∈ᵥ A.height ∧ ∃ F : A.Carrier → V.{u},
      op a z ∈ᵥ J hf (tableV A F) := by
  obtain ⟨a,ha,F,rfl⟩ := (ordinal_representative hj hf z).mp hz
  have ho : Ordinal A.height := by
    have ht : V.Trans A.height := by
      intro x hx y hy
      obtain ⟨n,hn⟩ := (A.union _).mp hx
      exact (A.union _).mpr ⟨n,(A.limit _).trans _ hn _ hy⟩
    refine ⟨ht, ?_, ?_⟩
    · intro x hx
      obtain ⟨n,hn⟩ := (A.union _).mp hx
      exact (A.limit _).el_trans _ hn
    · intro x y hx hy
      have h1 : Ordinal x := by
        obtain ⟨n,hn⟩ := (A.union _).mp hx
        exact (A.limit _).member hn
      obtain ⟨m,hm⟩ := (A.union _).mp hy
      exact h1.compare ((A.limit _).member hm)
  exact ⟨A.inc a,(ho.at_stage ha).mp (A.inside a),F,evaluated hf a F⟩

end Mitchell
