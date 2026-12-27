import KYSeedCountable
import KYCodedPositiveZF

/-! Internal indexed intersections for the seed measure, and exclusion
of singleton sets. All sequences are represented by actual W graphs. -/
namespace KYGroundModel.WBaseClosure
open KaragilaYuan.InternalLos
open KYGroundModel.BoundedUltrapower
universe u
variable {X Y : Set ZFSet.{u}}

theorem seed_complete_closed_index
    (hModel : ZFSyntax.WModelOfZF (@Mem X))
    (j : Elem X → Elem Y) (seed : Elem Y) (K M q s : Elem X)
    (seedIndex : Mem seed (j K))
    (elementary : ∀ {n} (φ : Formula n) (ρ : Fin n → Elem X),
      realize Mem φ (fun i => j (ρ i)) ↔ realize Mem φ ρ)
    (derived : ∀ a : Elem X, a.val ∈ M.val ↔ a.val ⊆ K.val ∧ Mem seed (j a))
    (hX : Tr X)
    (rows : ∀ n : Elem X, Mem n q → ∃ i : Elem X,
      ZFSet.pair n.val i.val ∈ s.val ∧ i.val ∈ M.val)
    (qImage : ∀ n : Elem Y, Mem n (j q) → ∃ m : Elem X, Mem m q ∧ j m = n)
    (app : Formula 3)
    (app_correct : ∀ a b : Elem X, applicationAt Mem app s a b ↔ ZFSet.pair a.val b.val ∈ s.val) :
    ∃ b : Elem X, b.val ∈ M.val ∧
      ∀ z : Elem X, Mem z b ↔ Mem z K ∧
        ∀ n : Elem X, Mem n q → ∃ y : Elem X, ZFSet.pair n.val y.val ∈ s.val ∧ Mem z y := by
  obtain ⟨b,hb⟩ := sep_of_zf hModel (seqCommonFormula app) (vec2 q s) K
  have hB (z : Elem X) : Mem z b ↔ Mem z K ∧
      ∀ n : Elem X, Mem n q → ∃ y : Elem X, applicationAt Mem app s n y ∧ Mem z y :=
    (hb z).trans (Iff.rfl.and (realize_seqCommon Mem app z q s))
  have hbSource : realize Mem (boundedSeqIntersection app) (vec4 b K q s) :=
    (realize_boundedSeqIntersection Mem app b K q s).mpr hB
  have hbTarget : realize Mem (boundedSeqIntersection app) (vec4 (j b) (j K) (j q) (j s)) := by
    rw [← map_vec4 j]
    exact (elementary _ _).mpr hbSource
  have hSeed : Mem seed (j b) := by
    apply ((realize_boundedSeqIntersection Mem app (j b) (j K) (j q) (j s)).mp hbTarget seed).mpr
    refine ⟨seedIndex,?_⟩
    intro i hi
    obtain ⟨n,hn,rfl⟩ := qImage i hi
    obtain ⟨a,ha,haU⟩ := rows n hn
    refine ⟨j a,?_,((derived a).mp haU).2⟩
    unfold applicationAt
    rw [← map_vec3 j]
    exact (elementary _ _).mpr ((app_correct n a).mpr ha)
  have hSub : b.val ⊆ K.val :=
    fun z hz => ((hB ⟨z,hX hz b.property⟩).mp hz).1
  refine ⟨b,(derived b).mpr ⟨hSub,hSeed⟩,fun z => (hB z).trans ?_⟩
  simp only [app_correct]

def singletonRelation : Formula 2 :=
  Formula.all ((Formula.mem 0 1).iff (Formula.eq 0 2))

theorem realize_singletonRelation (s i : Elem X) :
    realize Mem singletonRelation (vec2 s i) ↔ ∀ z : Elem X, Mem z s ↔ z = i := by
  simp only [singletonRelation,realize_all,realize_iff,realize]
  rfl

theorem seed_excludes_singletons (j : Elem X → Elem Y) (seed : Elem Y) (K M s i : Elem X)
    (s_eq : s.val = {i.val}) (hi : i.val ∈ K.val) (seedValue : seed.val = K.val)
    (fix : ∀ x : Elem X, x.val ∈ K.val → (j x).val = x.val)
    (elementary : ∀ {n} (φ : Formula n) (ρ : Fin n → Elem X),
      realize Mem φ (fun i => j (ρ i)) ↔ realize Mem φ ρ)
    (derived : ∀ a : Elem X, a.val ∈ M.val ↔ a.val ⊆ K.val ∧ Mem seed (j a)) :
    s.val ∉ M.val := by
  intro h
  have hs : realize Mem singletonRelation (vec2 s i) := by
    apply (realize_singletonRelation s i).mpr
    intro z
    change z.val ∈ s.val ↔ z = i
    rw [s_eq,ZFSet.mem_singleton]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  have hmap : (fun n => j (vec2 s i n)) = vec2 (j s) (j i) := by
    simp only [vec2,map_extend,map_empty]
  have hs' : realize Mem singletonRelation (vec2 (j s) (j i)) :=
    hmap ▸ (elementary singletonRelation (vec2 s i)).mpr hs
  have he := ((realize_singletonRelation (j s) (j i)).mp hs' seed).mp ((derived s).mp h).2
  have e : K.val = i.val := seedValue.symm.trans ((congrArg Subtype.val he).trans (fix i hi))
  exact ZFSet.mem_irrefl _ (e.symm ▸ hi)

#print axioms seed_complete_closed_index
#print axioms seed_excludes_singletons
end KYGroundModel.WBaseClosure
