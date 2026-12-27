import ChoiceFormulas
import KYDescendantNames

namespace UniformSupportChoice.ActualNameBridge
open KYForcingNames
open KYForcingNames.Atomic
open UniformSupportChoice.LosBridge

universe u v
variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {H : ℕ → Subgroup G} {Γ : Set P}

/-- The exact pool needed by the row-membership proof. Every candidate
below the common cutoff is included, as are the descendants of each
ordered-pair name formed with a ground index and a candidate. -/
noncomputable def choicePool (top : P) (idx : I → ZFSet.{u}) (family : Name P) :
    Set (Name P) :=
  belowRank P (nameRank family + 1) ∪
    ⋃ i : I, ⋃ b : belowRank P (nameRank family + 1),
      Name.descendants (kpairName top (Name.check top (idx i)) b.val)

theorem choicePool_small (top : P) (idx : I → ZFSet.{u}) (family : Name P) :
    Small.{u} (choicePool top idx family) := by
  let _ := belowRank_small (P := P) (nameRank family + 1)
  unfold choicePool
  infer_instance

theorem choicePool_closed (top : P) (idx : I → ZFSet.{u}) (family : Name P) :
    ∀ ⦃a b⦄, a ∈ choicePool top idx family → Name.Child b a → b ∈ choicePool top idx family := by
  intro a b ha hb
  rcases ha with hlow | hpair
  · exact Or.inl ((nameRank_lt_of_child hb).trans hlow)
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hpair
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hi
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨q,
      (Relation.ReflTransGen.single hb).trans hq⟩⟩)

theorem choicePool_family (top : P) (idx : I → ZFSet.{u}) (family : Name P) :
    family ∈ choicePool top idx family := Or.inl (show nameRank family < nameRank family + 1 from lt_add_one _)

theorem choicePool_pair (top : P) (idx : I → ZFSet.{u}) (family : Name P)
    (i : I) (a : Name P) (ha : Relation.ReflTransGen child family a) :
    kpairName top (Name.check top (idx i)) a ∈ choicePool top idx family := by
  have ha' : a ∈ belowRank P (nameRank family + 1) :=
    (nameRank_le_of_descendant ha).trans_lt (lt_add_one _)
  exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨⟨a,ha'⟩,.refl⟩⟩)

variable [Preorder P]

/-- Only the decisions for supported ground condition/index codes
are added to the usual atomic forcing obligations. -/
def codeObligations (H : ℕ → Subgroup G) (I : Type u) : Set (Set P) :=
  {E | ∃ (N : Set (P × I)) (m : ℕ) (i : I), GroundFixedAt H m N ∧ E = Decisions N i}

theorem codeGeneric_of (gen : GenericOver (codeObligations (P := P) H I) Γ) :
    CodeGeneric (I := I) H Γ where
  nonempty := gen.nonempty
  upwards := gen.up
  directed := fun _ hp _ hq => gen.directed hp hq
  meetsDecisions := by
    intro N hN i
    obtain ⟨m,hm⟩ := hN
    obtain ⟨p,hp⟩ := gen.nonempty
    have hD : Decisions N i ∈ codeObligations H I := ⟨N,m,i,hm,rfl⟩
    have hd : DenseBelow (Decisions N i) p := by
      intro q hq
      obtain ⟨r,hr,hrq⟩ := decisions_dense N i q
      exact ⟨r,hrq,hr⟩
    obtain ⟨q,hq,_,hq'⟩ := gen.meet p hp _ hD hd
    exact ⟨q,hq,hq'⟩

/-- A single explicit obligation collection suffices for the Section 3
choice construction from an actual HS family graph. -/
theorem actual_u_choice_selectedGeneric {top : P} {U : Set (Set I)}
    (ht : top ∈ Γ) (htop : ∀ g : G, g • top = top)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    (hU : InternalU H Γ U) (idx : I → ZFSet.{u}) (hidx : Function.Injective idx)
    (D : I → ZFSet.{u}) (family : Name P)
    (hfamily : Name.HS (acceptable H) family) (hD : ∀ i, ∃ v, v ∈ D i)
    (hrows : ∀ i, ZFSet.pair (idx i) (D i) ∈ Name.val Γ family)
    (hfun : ∀ i v, ZFSet.pair (idx i) v ∈ Name.val Γ family → v = D i)
    (generic : GenericOver (obligations (choicePool top idx family) ∪ codeObligations H I) Γ) :
    ∃ S N : Name P, Name.HS (acceptable H) S ∧ Name.HS (acceptable H) N ∧
      {i | idx i ∈ Name.val Γ S} ∈ U ∧
      (∀ i, idx i ∈ Name.val Γ S ↔ ∃ v, ZFSet.pair (idx i) v ∈ Name.val Γ N) ∧
      (∀ i v w, ZFSet.pair (idx i) v ∈ Name.val Γ N →
        ZFSet.pair (idx i) w ∈ Name.val Γ N → v = w) ∧
      (∀ i v, ZFSet.pair (idx i) v ∈ Name.val Γ N → v ∈ D i) :=
  actual_u_choice_atomic ht htop ord hH hnorm
    (codeGeneric_of (generic.mono Set.subset_union_right)) hU idx hidx
    D family hfamily hD hrows hfun _
    (generic.mono Set.subset_union_left) (choicePool_closed top idx family)
    (choicePool_family top idx family) (choicePool_pair top idx family)
    (fun _ ha => Or.inl ha)

#print axioms UniformSupportChoice.ActualNameBridge.choicePool_small
#print axioms UniformSupportChoice.ActualNameBridge.actual_u_choice_selectedGeneric

end UniformSupportChoice.ActualNameBridge

