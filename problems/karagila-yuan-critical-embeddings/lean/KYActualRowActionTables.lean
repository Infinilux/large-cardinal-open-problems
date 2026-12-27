import KYActualGroundRows
import KYActualLiftedFactorization

/-! Exact ground and collapsed codes of the concrete Easton group, the
uniform block-incidence table, and the actual action on conditions.
The target action uses the same lifted order as the Easton product split. -/
namespace KaragilaYuan.GroundUltrapower.Actual.RowActionTables
open Cardinal Ordinal Order Filter Set
open GroundConditions GroundConditionCut GroundRows LiftedFactorization
open KaragilaYuan.GroundUltrapower
open scoped ZFSet Classical

noncomputable section
universe u
variable {κ : Cardinal.{u}}

def blockIndex (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet
def blockIndices : ZFSet.{u} := (ω : Ordinal.{u}).toZFSet

theorem blockIndex_injective : Function.Injective (blockIndex : ℕ → ZFSet.{u}) :=
  fun _ _ h => Nat.cast_inj.mp (Ordinal.toZFSet_injective h)

theorem mem_blockIndices {x : ZFSet.{u}} : x ∈ blockIndices ↔ ∃ n, blockIndex n = x := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ha
    exact ⟨n,rfl⟩
  · rintro ⟨n,rfl⟩
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 _)

def groundGroupTable (κ : Cardinal.{u}) : ZFSet.{u} :=
  ZFSet.range (rowCode (κ := κ))

def groundIncidence (κ : Cardinal.{u}) : ZFSet.{u} :=
  ZFSet.range (fun x : Σ n : ULift.{u} ℕ, ↥(Blocks (κ := κ) n.down) =>
    ZFSet.pair (blockIndex x.1.down) (rowCode (x.2 : Rows κ)))

def groundActions (κ : Cardinal.{u}) : ZFSet.{u} :=
  ZFSet.range (fun x : Rows κ × GroundCondition κ =>
    ZFSet.pair (rowCode x.1) (ZFSet.pair (conditionCode x.2) (conditionCode (x.1 • x.2))))

theorem groundIncidence_correct (n : ℕ) (g : Rows κ) :
    ZFSet.pair (blockIndex n) (rowCode g) ∈ groundIncidence κ ↔ g ∈ Blocks n := by
  rw [groundIncidence,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨m⟩,g'⟩,he⟩
    obtain ⟨hn,hg⟩ := ZFSet.pair_inj.mp he
    have hm : m = n := blockIndex_injective hn
    have hg' : (g' : Rows κ) = g := rowCode_injective hg
    subst n
    exact hg' ▸ g'.property
  · intro hg
    exact ⟨⟨⟨n⟩,⟨g,hg⟩⟩,rfl⟩

theorem groundActions_correct (g : Rows κ) (p q : GroundCondition κ) :
    ZFSet.pair (rowCode g) (ZFSet.pair (conditionCode p) (conditionCode q)) ∈ groundActions κ ↔
      g • p = q := by
  rw [groundActions,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨g',p'⟩,he⟩
    obtain ⟨hG,he'⟩ := ZFSet.pair_inj.mp he
    obtain ⟨hP,hQ⟩ := ZFSet.pair_inj.mp he'
    have hg := rowCode_injective hG
    have hp := conditionCode_injective hP
    change g' = g at hg
    change p' = p at hp
    subst g'
    subst p'
    exact conditionCode_injective hQ
  · rintro rfl
    exact ⟨(g,p),rfl⟩

variable (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
local notation "c" => groundCollapse U hκ hc

abbrev GroupGerm := Germ (U : Filter κ.ord.ToType) (Rows κ)

def diagonal : Rows κ →* GroupGerm U where
  toFun := Germ.const
  map_one' := rfl
  map_mul' _ _ := rfl

def liftedBlocks (n : ℕ) : Subgroup (GroupGerm U) where
  carrier := {g | Germ.LiftPred (fun r => r ∈ Blocks (κ := κ) n) g}
  one_mem' := Germ.liftPred_const (Subgroup.one_mem _)
  mul_mem' := by
    intro x y
    refine Germ.inductionOn x (fun f => Germ.inductionOn y (fun g => ?_))
    intro hf hg
    exact (Germ.liftPred_coe.mpr ((Germ.liftPred_coe.mp hf).and
      (Germ.liftPred_coe.mp hg) |>.mono (fun _ h => (Blocks n).mul_mem h.1 h.2)))
  inv_mem' := by
    intro x
    refine Germ.inductionOn x (fun f => ?_)
    intro hf
    exact Germ.liftPred_coe.mpr ((Germ.liftPred_coe.mp hf).mono
      (fun _ h => (Blocks n).inv_mem h))

theorem liftedBlocks_repr (n : ℕ) (g : κ.ord.ToType → Rows κ) :
    (Germ.ofFun g : GroupGerm U) ∈ liftedBlocks U n ↔
      ∀ᶠ a in (U : Filter (κ.ord.ToType)), g a ∈ Blocks n :=
  Germ.liftPred_coe

theorem liftedBlocks_comap (n : ℕ) :
    (liftedBlocks U n).comap (diagonal U) = Blocks (κ := κ) n := by
  ext g
  exact Germ.liftPred_const_iff

theorem pullback_uniform_filter (K : Subgroup (GroupGerm U))
    (hK : K ∈ KaragilaYuan.Tail.generatedSubgroups (liftedBlocks U)) :
    K.comap (diagonal U) ∈ KaragilaYuan.Tail.generatedSubgroups (Blocks (κ := κ)) :=
  KaragilaYuan.Tail.pullback_generatedSubgroups (liftedBlocks_comap U) hK

instance actualAction : MulAction (GroupGerm U) (LiftedOrder U hκ hc) where
  smul g p := germOrderIso U hκ hc (g • (germOrderIso U hκ hc).symm p)
  one_smul p := by
    let e := germOrderIso U hκ hc
    change e ((1 : GroupGerm U) • e.symm p) = p
    rw [one_smul,e.apply_symm_apply]
  mul_smul g h p := by
    let e := germOrderIso U hκ hc
    change e ((g*h) • e.symm p) = e (g • e.symm (e (h • e.symm p)))
    rw [e.symm_apply_apply,mul_smul]

theorem germAction_natural (g : GroupGerm U) (p : ConditionGerm U) :
    germOrderIso U hκ hc (g • p) = g • germOrderIso U hκ hc p := by
  change germOrderIso U hκ hc (g • p) =
    germOrderIso U hκ hc (g • (germOrderIso U hκ hc).symm (germOrderIso U hκ hc p))
  rw [OrderIso.symm_apply_apply]

theorem germAction_repr (f : κ.ord.ToType → Rows κ) (p : κ.ord.ToType → GroundCondition κ) :
    ((Germ.ofFun f : GroupGerm U) • (fromGerm U hκ hc (Germ.ofFun p))).val =
      c (Germ.ofFun (fun a => conditionCode (f a • p a))) := by
  change ((Germ.ofFun f : GroupGerm U) •
    (germOrderIso U hκ hc) (Germ.ofFun p)).val = _
  rw [← germAction_natural]
  rfl

def groupValue (g : GroupGerm U) : ZFSet.{u} := c (Germ.map rowCode g)

theorem groupValue_injective : Function.Injective (groupValue U hκ hc) := by
  intro g h
  refine Germ.inductionOn g (fun f => Germ.inductionOn h (fun t => ?_))
  intro he
  have hg := groundCollapse_injective U hκ hc he
  exact Germ.coe_eq.mpr ((Germ.coe_eq.mp hg).mono (fun _ h => rowCode_injective h))

def groupTable : ZFSet.{u} := c (Germ.const (groundGroupTable κ))
def incidence : ZFSet.{u} := c (Germ.const (groundIncidence κ))
def actionTable : ZFSet.{u} := c (Germ.const (groundActions κ))

theorem groupTable_exact (x : ZFSet.{u}) :
    x ∈ groupTable U hκ hc ↔ ∃ g : GroupGerm U, groupValue U hκ hc g = x := by
  constructor
  · intro hx
    obtain ⟨g,hg,rfl⟩ := (mem_groundCollapse U hκ hc _ _).mp hx
    obtain ⟨f,rfl⟩ := rep U g
    have hR : ∀ᶠ a in (U : Filter (κ.ord.ToType)), ∃ h, rowCode h = f a :=
      ((rel_repr U f (fun _ => groundGroupTable κ)).mp hg).mono
        (fun _ h => ZFSet.mem_range.mp h)
    let q (a : κ.ord.ToType) := if h : ∃ q : Rows κ, rowCode q = f a then h.choose else 1
    refine ⟨Germ.ofFun q,congrArg c (Germ.coe_eq.mpr ?_)⟩
    filter_upwards [hR] with a ha
    change rowCode (q a) = f a
    unfold q
    rw [dite_eq_left ha]
    exact ha.choose_spec
  · rintro ⟨g,rfl⟩
    refine Germ.inductionOn g (fun f => ?_)
    exact (groundCollapse_mem U hκ hc _ _).mpr ((rel_repr U _ _).mpr
      (Eventually.of_forall (fun _ => ZFSet.mem_range.mpr ⟨_,rfl⟩)))

theorem blockIndex_fixed (n : ℕ) : c (Germ.const (blockIndex n)) = blockIndex n := by
  apply groundCollapse_below_ord
  refine (Ordinal.natCast_lt_omega0 n).trans ?_
  rw [← Cardinal.ord_aleph0]
  exact Cardinal.ord_lt_ord.mpr hκ

theorem blockIndices_fixed : c (Germ.const (blockIndices : ZFSet.{u})) = blockIndices := by
  apply groundCollapse_below_ord
  rw [← Cardinal.ord_aleph0]
  exact Cardinal.ord_lt_ord.mpr hκ

/-- No new finite support indices, and the incidence table is precisely the
actual j-image of the ground table. -/
theorem incidence_correct (n : ℕ) (g : GroupGerm U) :
    ZFSet.pair (blockIndex n) (groupValue U hκ hc g) ∈ incidence U hκ hc ↔ g ∈ liftedBlocks U n := by
  refine Germ.inductionOn g (fun f => ?_)
  have he : c (Germ.ofFun (fun a => ZFSet.pair (blockIndex n) (rowCode (f a)))) =
      ZFSet.pair (blockIndex n) (groupValue U hκ hc (Germ.ofFun f)) := by
    rw [groundCollapse_pair]
    exact congrArg (fun z => ZFSet.pair z (groupValue U hκ hc (Germ.ofFun f))) (blockIndex_fixed U hκ hc n)
  rw [← he,incidence,groundCollapse_mem,liftedBlocks_repr]
  exact (rel_repr U (fun a => ZFSet.pair (blockIndex n) (rowCode (f a)))
    (fun _ => groundIncidence κ)).trans
      (Filter.eventually_congr (Eventually.of_forall (fun _ => groundIncidence_correct _ _)))

private theorem actionTable_germs (g : GroupGerm U) (p q : ConditionGerm U) :
    ZFSet.pair (groupValue U hκ hc g)
      (ZFSet.pair (fromGerm U hκ hc p).val (fromGerm U hκ hc q).val) ∈ actionTable U hκ hc ↔
        g • p = q := by
  refine Germ.inductionOn g (fun f => Germ.inductionOn p (fun a => Germ.inductionOn q (fun b => ?_)))
  have he : c (Germ.ofFun (fun i => ZFSet.pair (rowCode (f i))
      (ZFSet.pair (conditionCode (a i)) (conditionCode (b i))))) =
      ZFSet.pair (groupValue U hκ hc (Germ.ofFun f))
        (ZFSet.pair (fromGerm U hκ hc (Germ.ofFun a)).val (fromGerm U hκ hc (Germ.ofFun b)).val) := by
    rw [groundCollapse_pair,groundCollapse_pair]
    rfl
  rw [← he,actionTable,groundCollapse_mem]
  refine (rel_repr U (fun i => ZFSet.pair (rowCode (f i))
    (ZFSet.pair (conditionCode (a i)) (conditionCode (b i)))) (fun _ => groundActions κ)).trans ?_
  refine (Filter.eventually_congr (Eventually.of_forall (fun i =>
    groundActions_correct (f i) (a i) (b i)))).trans ?_
  exact Germ.coe_eq.symm

/-- The actual j-image of the ground action table acts on the very same
concrete conditions used by the split product. -/
theorem actionTable_correct (g : GroupGerm U) (p q : LiftedOrder U hκ hc) :
    ZFSet.pair (groupValue U hκ hc g) (ZFSet.pair p.val q.val) ∈ actionTable U hκ hc ↔ g • p = q := by
  let e := germOrderIso U hκ hc
  have ha := actionTable_germs U hκ hc g (e.symm p) (e.symm q)
  have hP : fromGerm U hκ hc (e.symm p) = p := e.apply_symm_apply p
  have hQ : fromGerm U hκ hc (e.symm q) = q := e.apply_symm_apply q
  rw [hP,hQ] at ha
  refine ha.trans ⟨?_,?_⟩
  · intro h
    change e (g • e.symm p) = q
    exact (congrArg e h).trans (e.apply_symm_apply q)
  · intro h
    change e (g • e.symm p) = q at h
    exact e.injective (h.trans (e.apply_symm_apply q).symm)

#print axioms pullback_uniform_filter
#print axioms incidence_correct
#print axioms actionTable_correct

end
end KaragilaYuan.GroundUltrapower.Actual.RowActionTables
