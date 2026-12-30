import StarShift

open SimpleGraph Set
open scoped Sym2 Classical
namespace ThreeStarFactorization
noncomputable section

/-- The spanning factor assigned to a row, consisting exactly of the
final matching's edges for demands at this row. -/
def factor (r : Row) : SimpleGraph Point where
  Adj x y := ∃ d : Demand, d.val.1=r ∧
    ((newCentre d = x ∧ d.val.2=y) ∨ (newCentre d=y ∧ d.val.2=x))
  symm := ⟨by intro x y h; obtain ⟨d,hr,he⟩ := h; exact ⟨d,hr,he.symm⟩⟩
  loopless := ⟨by intro x h; obtain ⟨d,_,he⟩ := h; rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    exact newCentre_ne_leaf d (h1.trans h2.symm)⟩

theorem factor_adj_iff_edge (r : Row) (x y : Point) : (factor r).Adj x y ↔
    ∃ d : Demand, d.val.1=r ∧ (A1 d).val=s(x,y) := by
  simp only [factor,A1,Sym2.eq_iff]

theorem factor_centres_independent (r : Row) (x y : Point) (hx : x ∈ centres r) (hy : y ∈ centres r) :
    ¬ (factor r).Adj x y := by
  rintro ⟨d,hr,he⟩
  rcases he with ⟨_,h⟩ | ⟨_,h⟩
  · exact d.property (by rw [hr,h]; exact hy)
  · exact d.property (by rw [hr,h]; exact hx)

theorem leaf_only_neighbour (r : Row) {x : Point} (hx : x ∉ centres r) :
    ∃ y ∈ centres r, ∀ z, (factor r).Adj x z ↔ z=y := by
  let d : Demand := ⟨(r,x),hx⟩
  refine ⟨newCentre d,newCentre_mem d,?_⟩
  intro z
  constructor
  · rintro ⟨e,hr,he⟩
    rcases he with ⟨h1,_⟩ | ⟨h1,h2⟩
    · exact (hx (by rw [←h1,←hr]; exact newCentre_mem e)).elim
    · have hh : e=d := Subtype.ext (Prod.ext hr h2)
      exact h1.symm.trans (congrArg newCentre hh)
  · rintro rfl
    exact ⟨d,rfl,Or.inr ⟨rfl,rfl⟩⟩

theorem centre_infinite_neighbours (r : Row) (a : Point) (ha : a ∈ centres r) :
    {x : Point | (factor r).Adj a x}.Infinite := by
  let S := {d : Demand | d.val.1=r ∧ newCentre d=a}
  have hS : S.Infinite := infinite_new_leaves r a ha
  let f : Demand → Point := fun d => d.val.2
  have hi : InjOn f S := by
    intro d hd e he h; exact Subtype.ext (Prod.ext (hd.1.trans he.1.symm) h)
  apply (hS.image hi).mono
  rintro x ⟨d,hd,rfl⟩
  exact ⟨d,hd.1,Or.inl ⟨hd.2,rfl⟩⟩

theorem every_pair_one_factor (x y : Point) (hn : x≠y) : ∃! r : Row, (factor r).Adj x y := by
  let e : Edge := ⟨s(x,y),Sym2.mk_isDiag_iff.not.mpr hn⟩
  obtain ⟨d,hd⟩ := A1_surjective e
  have hh : (A1 d).val=s(x,y) := congrArg Subtype.val hd
  refine ⟨d.val.1,(factor_adj_iff_edge _ _ _).mpr ⟨d,rfl,hh⟩,?_⟩
  intro r hr
  obtain ⟨d',hd',he⟩ := (factor_adj_iff_edge _ _ _).mp hr
  have hd_eq := A1_injective (Subtype.ext (he.trans hh.symm))
  exact hd_eq ▸ hd'.symm

instance : Infinite Point := Infinite.of_injective (fun n : ℕ => ([(n,0,false)] : Point)) (by simp [Function.Injective])
instance : Infinite Row := Infinite.of_injective (rowAt [] 0) (rowAt_injective [] 0)

def pointEquiv : ℕ ≃ Point := nonempty_equiv_of_countable.some

def rowEquiv : ℕ ≃ Row := nonempty_equiv_of_countable.some

/-- A spanning disjoint union of exactly three infinite stars: three
independent centres, each remaining vertex has one neighbour which is a
centre, and every centre has infinitely many neighbours. -/
def IsS3Forest {V : Type} (H : SimpleGraph V) : Prop :=
  ∃ C : Finset V, C.card=3 ∧
    (∀ x ∈ C, ∀ y ∈ C, ¬H.Adj x y) ∧
    (∀ x, x ∉ C → ∃ y ∈ C, ∀ z, H.Adj x z ↔ z=y) ∧
    ∀ x ∈ C, {y | H.Adj x y}.Infinite

theorem factors_are_stars (r : Row) : IsS3Forest (factor r) :=
  ⟨centres r,three_centres r,fun x hx y hy => factor_centres_independent r x y hx hy,
    fun _ hx => leaf_only_neighbour r hx,fun x hx => centre_infinite_neighbours r x hx⟩

def natFactor (n : ℕ) : SimpleGraph ℕ := (factor (rowEquiv n)).comap pointEquiv

def natCentres (n : ℕ) : Finset ℕ := (centres (rowEquiv n)).map pointEquiv.symm.toEmbedding

theorem mem_natCentres (n x : ℕ) : x ∈ natCentres n ↔ pointEquiv x ∈ centres (rowEquiv n) := by
  simp [natCentres]

theorem nat_factors_stars (n : ℕ) : IsS3Forest (natFactor n) := by
  refine ⟨natCentres n,by simp [natCentres,three_centres],?_,?_,?_⟩
  · intro x hx y hy
    exact factor_centres_independent _ _ _ ((mem_natCentres _ _).mp hx) ((mem_natCentres _ _).mp hy)
  · intro x hx
    obtain ⟨y,hy,huniq⟩ := leaf_only_neighbour (rowEquiv n) (fun h => hx ((mem_natCentres _ _).mpr h))
    refine ⟨pointEquiv.symm y,(mem_natCentres _ _).mpr (by simpa using hy),fun z => ?_⟩
    change (factor (rowEquiv n)).Adj (pointEquiv x) (pointEquiv z) ↔ z=pointEquiv.symm y
    rw [huniq]
    exact pointEquiv.eq_symm_apply.symm
  · intro x hx
    have hi := centre_infinite_neighbours _ _ ((mem_natCentres _ _).mp hx)
    exact hi.preimage (by rw [pointEquiv.range_eq_univ]; exact Set.subset_univ _)

/-- Costa–Traetta (2024), §4, missing case k=3: the complete countable
graph has a factorization into disjoint unions of three infinite stars.
Here the factors are actual SimpleGraphs on ℕ, every vertex is in a star,
and every unordered edge is in precisely one factor. -/
theorem three_star_factorization :
    ∃ F : ℕ → SimpleGraph ℕ, (∀ n, IsS3Forest (F n)) ∧
      ∀ x y : ℕ, x≠y → ∃! n : ℕ, (F n).Adj x y := by
  refine ⟨natFactor,nat_factors_stars,?_⟩
  intro x y hn
  obtain ⟨r,hr,hu⟩ := every_pair_one_factor (pointEquiv x) (pointEquiv y) (pointEquiv.injective.ne hn)
  refine ⟨rowEquiv.symm r,?_ ,?_⟩
  · change (factor (rowEquiv (rowEquiv.symm r))).Adj (pointEquiv x) (pointEquiv y)
    simpa using hr
  · intro n h
    change (factor (rowEquiv n)).Adj (pointEquiv x) (pointEquiv y) at h
    exact rowEquiv.eq_symm_apply.mpr (hu (rowEquiv n) h)

#print axioms every_pair_one_factor
#print axioms nat_factors_stars
#print axioms three_star_factorization
end
end ThreeStarFactorization
