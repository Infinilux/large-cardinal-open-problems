import KYActualRowActionTables
import KYActualGroundRows
import KYActualLiftedFactorization

/-! The action respects the very same literal split of j(P), and the
low part of a row group germ is one concrete ground row group element. -/
namespace KaragilaYuan.GroundUltrapower.Actual.RowActionFactor
open Cardinal Ordinal Order Filter Set
open GroundConditions GroundConditionCut GroundRows LiftedFactorization RowActionTables
open KaragilaYuan.GroundUltrapower
open scoped ZFSet Classical

noncomputable section
universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)

def BelowSide (a : κ.ord.ToType) (j : Active κ) : Prop := (stageCard j).ord < a.toOrd.val
def HighSide (a : κ.ord.ToType) (j : Active κ) : Prop := ¬ BelowSide a j

def rowCut (side : κ.ord.ToType → Active κ → Prop) :
    GroupGerm U →* GroupGerm U where
  toFun g := Germ.map₂ (fun (g : Rows κ) a => restrictRows (side a) g) g (Germ.ofFun id)
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall (fun a => map_one (restrictRows (side a))))
  map_mul' g h := by
    refine Germ.inductionOn g (fun f => Germ.inductionOn h (fun k => ?_))
    exact Germ.coe_eq.mpr (Eventually.of_forall (fun a => map_mul (restrictRows (side a)) (f a) (k a)))

def condCut (side : κ.ord.ToType → Active κ → Prop) (p : ConditionGerm U) :
    ConditionGerm U :=
  Germ.map₂ (fun (p : GroundCondition κ) a => restrictWhere (side a) p) p (Germ.ofFun id)

theorem restrict_germ_action (side : κ.ord.ToType → Active κ → Prop)
    (g : GroupGerm U) (p : ConditionGerm U) :
    condCut U side (g • p) = rowCut U side g • condCut U side p := by
  refine Germ.inductionOn g (fun f => Germ.inductionOn p (fun q => ?_))
  exact Germ.coe_eq.mpr (Eventually.of_forall (fun a => restrict_action (side a) (f a) (q a)))

theorem rowCut_blocks (side : κ.ord.ToType → Active κ → Prop)
    {g : GroupGerm U} {n : ℕ} (hg : g ∈ liftedBlocks U n) :
    rowCut U side g ∈ liftedBlocks U n := by
  revert hg
  refine Germ.inductionOn g (fun f => ?_)
  intro h
  exact (liftedBlocks_repr U n _).mpr (((liftedBlocks_repr U n f).mp h).mono
    (fun a ha => restrict_blocks (side a) ha))

theorem rowCuts_mul (g : GroupGerm U) :
    rowCut U BelowSide g * rowCut U HighSide g = g := by
  refine Germ.inductionOn g (fun f => ?_)
  exact Germ.coe_eq.mpr (Eventually.of_forall (fun a => complement_restrict_mul (BelowSide a) (f a)))

theorem block_iff_two_cuts {g : GroupGerm U} {n : ℕ} :
    g ∈ liftedBlocks U n ↔
      rowCut U BelowSide g ∈ liftedBlocks U n ∧ rowCut U HighSide g ∈ liftedBlocks U n := by
  refine ⟨fun h => ⟨rowCut_blocks U BelowSide h,rowCut_blocks U HighSide h⟩,?_⟩
  intro h
  rw [← rowCuts_mul U g]
  exact (liftedBlocks U n).mul_mem h.1 h.2

theorem lower_of_high_eq_one (g : GroupGerm U) :
    rowCut U BelowSide (rowCut U HighSide g) = 1 := by
  refine Germ.inductionOn g (fun f => ?_)
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall (fun a => ?_)
  apply Subtype.ext
  funext j n
  by_cases h : BelowSide a j <;> simp [HighSide,h]

theorem liftedBlocks_antitone : Antitone (liftedBlocks U) := by
  intro m n h g
  refine Germ.inductionOn g (fun f => ?_)
  rw [liftedBlocks_repr,liftedBlocks_repr]
  exact fun ha => ha.mono (fun _ h' => UniformSupportChoice.blockFix_antitone _ _ h h')

theorem liftedBlocks_normal (n : ℕ) : (liftedBlocks U n).Normal := by
  constructor
  intro a
  refine Germ.inductionOn a (fun f => ?_)
  intro hf b
  refine Germ.inductionOn b (fun g => ?_)
  exact (liftedBlocks_repr U n _).mpr
    (((liftedBlocks_repr U n f).mp hf).mono (fun i hi =>
      Subgroup.Normal.conj_mem (H := Blocks n) (f i) hi (g i)))

variable (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)

include hκ hc in
/-- Normality freezes the entire low part of a group germ to one genuine
ground Easton row permutation. The bounded moved-row graph is a witness,
so this is not an assumption of pointwise choice across coordinates. -/
theorem lowerRow_constant (nonnull :
    ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U) (g : GroupGerm U) :
    ∃ r : Rows κ, rowCut U BelowSide g = diagonal U r := by
  refine Germ.inductionOn g (fun f => ?_)
  obtain ⟨q,hq⟩ := eventually_const_below_code U hκ hc nonnull normal (fun a => rowGraph (f a))
  obtain ⟨a,ha⟩ := hq.exists
  refine ⟨restrictRows (BelowSide a) (f a),Germ.coe_eq.mpr ?_⟩
  filter_upwards [hq] with i hi
  apply rowCode_injective
  unfold rowCode
  rw [restrict_rowGraph,restrict_rowGraph]
  exact hi.trans ha.symm

/-- The concrete head projection on the lifted row group. -/
def headProjection (nonnull :
    ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U) : GroupGerm U →* Rows κ where
  toFun g := (lowerRow_constant U hκ hc nonnull normal g).choose
  map_one' := by
    apply (Germ.const_inj (l := (U : Filter (κ.ord.ToType)))).mp
    change diagonal U ((lowerRow_constant U hκ hc nonnull normal 1).choose) = diagonal U 1
    rw [← (lowerRow_constant U hκ hc nonnull normal 1).choose_spec,map_one,map_one]
  map_mul' g h := by
    apply (Germ.const_inj (l := (U : Filter (κ.ord.ToType)))).mp
    change diagonal U ((lowerRow_constant U hκ hc nonnull normal (g*h)).choose) =
      diagonal U ((lowerRow_constant U hκ hc nonnull normal g).choose *
        (lowerRow_constant U hκ hc nonnull normal h).choose)
    calc
      diagonal U ((lowerRow_constant U hκ hc nonnull normal (g*h)).choose) =
          rowCut U BelowSide (g*h) := (lowerRow_constant U hκ hc nonnull normal (g*h)).choose_spec.symm
      _ = rowCut U BelowSide g * rowCut U BelowSide h := map_mul _ _ _
      _ = diagonal U ((lowerRow_constant U hκ hc nonnull normal g).choose) *
          diagonal U ((lowerRow_constant U hκ hc nonnull normal h).choose) :=
        congrArg₂ (· * ·) (lowerRow_constant U hκ hc nonnull normal g).choose_spec
          (lowerRow_constant U hκ hc nonnull normal h).choose_spec
      _ = diagonal U ((lowerRow_constant U hκ hc nonnull normal g).choose *
          (lowerRow_constant U hκ hc nonnull normal h).choose) := (map_mul _ _ _).symm

theorem headProjection_exact
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U) (g : GroupGerm U) :
    rowCut U BelowSide g = diagonal U (headProjection U hκ hc nonnull normal g) :=
  (lowerRow_constant U hκ hc nonnull normal g).choose_spec

theorem headProjection_blocks
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U) {g : GroupGerm U} {n : ℕ} (hg : g ∈ liftedBlocks U n) :
    headProjection U hκ hc nonnull normal g ∈ Blocks n := by
  have hh := rowCut_blocks U BelowSide hg
  rw [headProjection_exact U hκ hc nonnull normal] at hh
  change headProjection U hκ hc nonnull normal g ∈ (liftedBlocks U n).comap (diagonal U) at hh
  rwa [liftedBlocks_comap] at hh

section Split

variable (tails : ContainsTails U) (normal : PressingDown U)
variable (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
variable (i₀ : κ.ord.ToType)
local notation "e" => germOrderIso U hκ hc
local notation "S" => splitOrderIso U hκ hc tails normal nonnull i₀

include tails normal i₀ in
theorem fromGerm_cut_below (q : ConditionGerm U) :
    (fromGerm U hκ hc (condCut U BelowSide q)).val =
      lowPart (κ := κ) (fromGerm U hκ hc q).val := by
  refine Germ.inductionOn q (fun p => ?_)
  exact collapse_below_code_eq U hκ hc tails normal i₀ p

include tails normal i₀ in
theorem fromGerm_cut_high (q : ConditionGerm U) :
    (fromGerm U hκ hc (condCut U HighSide q)).val =
      highPart (κ := κ) (fromGerm U hκ hc q).val := by
  refine Germ.inductionOn q (fun p => ?_)
  exact collapse_atOrAbove_eq U hκ hc tails normal i₀ p

theorem split_low_val (p : LiftedOrder U hκ hc) :
    conditionCode (S p).1 = lowPart (κ := κ) p.val :=
  (actual_lift_head_is_ground U hκ hc tails normal nonnull i₀ p.property).choose_spec

theorem split_high_val (p : LiftedOrder U hκ hc) :
    (S p).2.val = highPart (κ := κ) p.val := rfl

theorem cut_below_const (p : LiftedOrder U hκ hc) :
    condCut U BelowSide ((e).symm p) = Germ.const (S p).1 := by
  apply (e).injective
  apply Subtype.ext
  change (fromGerm U hκ hc (condCut U BelowSide ((e).symm p))).val =
    groundCollapse U hκ hc (Germ.const (conditionCode (S p).1))
  rw [fromGerm_cut_below U hκ hc tails normal i₀,
    (ground_condition_literally_fixed U hκ hc nonnull (S p).1).1,split_low_val U hκ hc tails normal nonnull i₀]
  exact congrArg (fun y : LiftedOrder U hκ hc => lowPart (κ := κ) y.val) ((e).apply_symm_apply p)

private theorem actual_smul_inverse (g : GroupGerm U) (p : LiftedOrder U hκ hc) :
    (e).symm (g • p) = g • (e).symm p := (e).symm_apply_apply _

/-- On the literal low factor the action is the actual old group action
of the head-projected row permutation. -/
theorem split_low_action (g : GroupGerm U) (p : LiftedOrder U hκ hc) :
    (S (g • p)).1 = headProjection U hκ hc nonnull normal g • (S p).1 := by
  apply (Germ.const_inj (l := (U : Filter κ.ord.ToType))).mp
  rw [← cut_below_const U hκ hc tails normal nonnull i₀,actual_smul_inverse,
    restrict_germ_action,headProjection_exact,
    cut_below_const U hκ hc tails normal nonnull i₀]
  rfl

/-- On the literal high factor the action is the high coordinate cut of
the same row germ; no coherence assumption about a target action table. -/
theorem split_high_action (g : GroupGerm U) (p : LiftedOrder U hκ hc) :
    (S (g • p)).2.val =
      ((actualAction U hκ hc).smul (rowCut U HighSide g) ⟨(S p).2.val,(S p).2.property.1⟩).val := by
  have hh : fromGerm U hκ hc (condCut U HighSide ((e).symm p)) =
      (⟨(S p).2.val,(S p).2.property.1⟩ : LiftedOrder U hκ hc) := by
    apply Subtype.ext
    rw [fromGerm_cut_high U hκ hc tails normal i₀,split_high_val U hκ hc tails normal nonnull i₀]
    exact congrArg (fun y : LiftedOrder U hκ hc => highPart (κ := κ) y.val) ((e).apply_symm_apply p)
  have hg : (fromGerm U hκ hc (condCut U HighSide ((e).symm (g • p)))).val = (S (g • p)).2.val := by
    rw [fromGerm_cut_high U hκ hc tails normal i₀,split_high_val U hκ hc tails normal nonnull i₀]
    exact congrArg (fun y : LiftedOrder U hκ hc => highPart (κ := κ) y.val) ((e).apply_symm_apply (g • p))
  rw [← hg,actual_smul_inverse,restrict_germ_action]
  change (e (rowCut U HighSide g • condCut U HighSide ((e).symm p))).val = _
  rw [germAction_natural]
  change ((actualAction U hκ hc).smul (rowCut U HighSide g)
    (fromGerm U hκ hc (condCut U HighSide ((e).symm p)))).val = _
  rw [hh]

end Split

#print axioms liftedBlocks_antitone
#print axioms liftedBlocks_normal
#print axioms headProjection_exact
#print axioms headProjection_blocks
#print axioms block_iff_two_cuts
#print axioms split_low_action
#print axioms split_high_action

end
end KaragilaYuan.GroundUltrapower.Actual.RowActionFactor
