import KYPriorEastonTransposition
import KYPriorInternalInjection

set_option maxHeartbeats 850000

/-! A literal two-write condition with a ground-owned injection into
the two-element ordinal. Used both for the sparse transposition code
and for recording the opposite bits in the common extension. -/
namespace KYGroundModel.PriorEastonTwoEntries

open KYForcingNames GroundDischarge GroundHS GroundOrbit
open PriorEastonConditions PriorEastonAction PriorEastonTransposition
open PriorEastonAssembly (zero one bits StageData)
open PriorEastonStages
open CriticalSentenceParts (GraphFunction)
open PriorInternalInjection (Injection)
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

theorem mem_bits (x : T) :
    x.val∈(bits C M).val ↔ x=zero C M ∨ x=one C M :=
  mem_doubleton C M (zero C M) (one C M) x

def edgeObject (x y : T) : T :=
  ⟨ZFSet.pair x.val y.val,rawPair_ground C M x.property y.property⟩

def injectTwo (x y : T) : T :=
  doubleton C M (edgeObject C M x (zero C M)) (edgeObject C M y (one C M))

theorem injectTwo_edge (x y t q : T) :
    ZFSet.pair t.val q.val ∈ (injectTwo C M x y).val ↔
      (t=x ∧ q=zero C M) ∨ (t=y ∧ q=one C M) := by
  rw [show (injectTwo C M x y).val =
    {ZFSet.pair x.val (zero C M).val,ZFSet.pair y.val (one C M).val} from rfl]
  exact ZFSet.mem_pair.trans
    (or_congr (ZFSet.pair_inj.trans (and_congr Subtype.ext_iff.symm Subtype.ext_iff.symm))
      (ZFSet.pair_inj.trans (and_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)))

theorem injectTwo_spec {x y : T} (hne : x≠y) :
    Injection C (injectTwo C M x y) (doubleton C M x y) (bits C M) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro z hz
    rcases ZFSet.mem_pair.mp hz with rfl|rfl
    · exact ⟨(zero C M).val,(mem_bits C M _).mpr (.inl rfl),
        (injectTwo_edge C M x y x _).mpr (.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨(one C M).val,(mem_bits C M _).mpr (.inr rfl),
        (injectTwo_edge C M x y y _).mpr (.inr ⟨rfl,rfl⟩)⟩
  · intro p hp
    rcases ZFSet.mem_pair.mp hp with h|h
    · exact ⟨x.val,(mem_doubleton C M _ _ _).mpr (.inl rfl),(zero C M).val,
        (mem_bits C M _).mpr (.inl rfl),h⟩
    · exact ⟨y.val,(mem_doubleton C M _ _ _).mpr (.inr rfl),(one C M).val,
        (mem_bits C M _).mpr (.inr rfl),h⟩
  · intro p u v hu hv
    obtain ⟨hpg,hug⟩ := pair_components_ground C (injectTwo C M x y).property hu
    obtain ⟨_,hvg⟩ := pair_components_ground C (injectTwo C M x y).property hv
    let p' : T := ⟨p,hpg⟩
    let u' : T := ⟨u,hug⟩
    let v' : T := ⟨v,hvg⟩
    rcases (injectTwo_edge C M x y p' u').mp hu with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      rcases (injectTwo_edge C M x y p' v').mp hv with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
    · exact congrArg Subtype.val (h₂.trans h₄.symm)
    · exact (hne (h₁.symm.trans h₃)).elim
    · exact (hne (h₃.symm.trans h₁)).elim
    · exact congrArg Subtype.val (h₂.trans h₄.symm)
  · intro p _ q _ z _ ⟨hp,hq⟩
    rcases (injectTwo_edge C M x y p z).mp hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      rcases (injectTwo_edge C M x y q z).mp hq with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
    · exact h₁.trans h₃.symm
    · exact (zero_ne_one C M (h₂.symm.trans h₄)).elim
    · exact (zero_ne_one C M (h₄.symm.trans h₂)).elim
    · exact h₁.trans h₃.symm

theorem twoEntries_condition {A W L Bit R K a n i j d e b c α : T}
    (hL : GraphFunction L.val A.val K.val)
    (hZero : ∀ x β : T, ZFSet.pair x.val β.val∈L.val → (zero C M).val∈β.val)
    (hCut : ∀ δ : T, δ.val∈R.val → (zero C M).val∈δ.val)
    (ha : a.val∈A.val) (hn : n.val∈W.val)
    (hLα : ZFSet.pair a.val α.val∈L.val) (hTwo : (bits C M).val∈α.val)
    (hi : i.val∈α.val) (hj : j.val∈α.val) (hne : i≠j)
    (hd : d.val∈α.val) (he : e.val∈α.val) (hb : b.val∈Bit.val) (hc : c.val∈Bit.val) :
    Condition C (doubleton C M (entry C M a n i d b) (entry C M a n j e c)) A W L Bit R := by
  let x := entry C M a n i d b
  let y := entry C M a n j e c
  let p := doubleton C M x y
  have hxy : x≠y := fun h => hne (tuple_inj C (congrArg Subtype.val h)).2.2.1
  have hp (z : T) : z.val∈p.val ↔ z=x ∨ z=y := mem_doubleton C M x y z
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    rcases (hp z).mp hz with h|h
    · exact ⟨a,n,i,d,b,congrArg Subtype.val h,ha,hn,hb,α,hLα,hi,hd⟩
    · exact ⟨a,n,j,e,c,congrArg Subtype.val h,ha,hn,hc,α,hLα,hj,he⟩
  · intro a' n' i' d' b' c' hb' hc'
    rcases (hp (entry C M a' n' i' d' b')).mp hb' with h₁|h₁ <;>
      rcases (hp (entry C M a' n' i' d' c')).mp hc' with h₂|h₂
    · exact ((tuple_inj C (congrArg Subtype.val h₁)).2.2.2.2).trans
        ((tuple_inj C (congrArg Subtype.val h₂)).2.2.2.2).symm
    · exact (hne (((tuple_inj C (congrArg Subtype.val h₁)).2.2.1).symm.trans
        (tuple_inj C (congrArg Subtype.val h₂)).2.2.1)).elim
    · exact (hne (((tuple_inj C (congrArg Subtype.val h₂)).2.2.1).symm.trans
        (tuple_inj C (congrArg Subtype.val h₁)).2.2.1)).elim
    · exact ((tuple_inj C (congrArg Subtype.val h₁)).2.2.2.2).trans
        ((tuple_inj C (congrArg Subtype.val h₂)).2.2.2.2).symm
  · intro δ hδ
    have stage (s t : T) (h : ZFSet.pair s.val t.val∈p.val) : s=a := by
      rcases (hp (edgeObject C M s t)).mp h with h|h
      · exact Subtype.ext ((ZFSet.pair_injective (congrArg Subtype.val h)).1)
      · exact Subtype.ext ((ZFSet.pair_injective (congrArg Subtype.val h)).1)
    by_cases had : a.val∈δ.val
    · exact ⟨a,had,fun s _ _ ⟨t,h⟩ => .inr (stage s t h)⟩
    · exact ⟨zero C M,hCut δ hδ,fun s _ hsd ⟨t,h⟩ => (had (stage s t h ▸ hsd)).elim⟩
  · intro s hs
    have stage (t v : T) (ht : t.val∈p.val) (heq : t.val=ZFSet.pair s.val v.val) : s=a := by
      rcases (hp t).mp ht with rfl|rfl
      · exact Subtype.ext ((ZFSet.pair_injective heq).1.symm)
      · exact Subtype.ext ((ZFSet.pair_injective heq).1.symm)
    by_cases hsa : s=a
    · subst s
      have subset_slice (t : T) : t.val∈p.val ↔
          t.val∈p.val ∧ ∃ v : T, t.val=ZFSet.pair a.val v.val := by
        refine ⟨fun ht => ⟨ht,?_⟩,And.left⟩
        rcases (hp t).mp ht with rfl|rfl
        · exact ⟨edgeObject C M n (edgeObject C M i (edgeObject C M d b)),rfl⟩
        · exact ⟨edgeObject C M n (edgeObject C M j (edgeObject C M e c)),rfl⟩
      exact ⟨α,p,injectTwo C M x y,bits C M,hTwo,hLα,subset_slice,
        (injectTwo_spec C M hxy).1,(injectTwo_spec C M hxy).2⟩
    · obtain ⟨β,hβ,hLβ⟩ := hL.total s.val hs
      let boundStage : T := ⟨β,C.transitive hβ K.property⟩
      let z := zero C M
      have no_mem (w : ZFSet.{u}) : w∉z.val := ZFSet.notMem_empty w
      refine ⟨boundStage,z,z,z,hZero s boundStage hLβ,hLβ,?_ ,⟨?_,?_,?_⟩,?_⟩
      · intro t
        exact ⟨fun h => (no_mem _ h).elim,fun ⟨ht,v,heq⟩ => (hsa (stage t v ht heq)).elim⟩
      · exact fun t ht => (no_mem t ht).elim
      · exact fun t ht => (no_mem t ht).elim
      · exact fun x _ _ h _ => (no_mem _ h).elim
      · exact fun t ht => (no_mem t.val ht).elim

theorem swapCode_condition {A W L R K a n i j α : T}
    (hL : GraphFunction L.val A.val K.val)
    (hZero : ∀ x β : T, ZFSet.pair x.val β.val∈L.val → (zero C M).val∈β.val)
    (hCut : ∀ δ : T, δ.val∈R.val → (zero C M).val∈δ.val)
    (ha : a.val∈A.val) (hn : n.val∈W.val)
    (hLα : ZFSet.pair a.val α.val∈L.val) (hTwo : (bits C M).val∈α.val)
    (hi : i.val∈α.val) (hj : j.val∈α.val) (hne : i≠j) :
    Condition C (swapCode C M a n i j) A W L (bits C M) R :=
  twoEntries_condition C M hL hZero hCut ha hn hLα hTwo hi hj hne hj hi
    ((mem_bits C M _).mpr (.inl rfl)) ((mem_bits C M _).mpr (.inl rfl))

theorem oppositeCode_condition {A W L R K a n i j d α : T}
    (hL : GraphFunction L.val A.val K.val)
    (hZero : ∀ x β : T, ZFSet.pair x.val β.val∈L.val → (zero C M).val∈β.val)
    (hCut : ∀ δ : T, δ.val∈R.val → (zero C M).val∈δ.val)
    (ha : a.val∈A.val) (hn : n.val∈W.val)
    (hLα : ZFSet.pair a.val α.val∈L.val) (hTwo : (bits C M).val∈α.val)
    (hi : i.val∈α.val) (hj : j.val∈α.val) (hne : i≠j) (hd : d.val∈α.val) :
    Condition C (doubleton C M (entry C M a n i d (zero C M))
      (entry C M a n j d (one C M))) A W L (bits C M) R :=
  twoEntries_condition C M hL hZero hCut ha hn hLα hTwo hi hj hne hd hd
    ((mem_bits C M _).mpr (.inl rfl)) ((mem_bits C M _).mpr (.inr rfl))

#print axioms twoEntries_condition
#print axioms swapCode_condition
#print axioms oppositeCode_condition

end
end KYGroundModel.PriorEastonTwoEntries
