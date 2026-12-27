import KYGroundUltrapowerCoding
import KYFactorZFSetBridge
import KYBoundedUltrapower
import KYClosedDecision
import KYZFSchemas
import KYInternalCriticalPoint
import Mathlib.SetTheory.ZFC.Ordinal

/-! The transitive normal ground ultrapower of actual Mathlib ZF sets. -/
namespace KaragilaYuan.GroundUltrapower.Actual
open Filter Cardinal Ordinal
open Set hiding Elem
open KaragilaYuan.InternalLos
open scoped ZFSet Classical

universe u
variable {ι : Type u} (U : Ultrafilter ι)

abbrev G := Germ (U : Filter ι) ZFSet.{u}
abbrev Rel : G U → G U → Prop := Germ.LiftRel (· ∈ ·)

theorem rep (x : G U) : ∃ f : ι → ZFSet.{u}, Germ.ofFun f = x :=
  Germ.inductionOn x (fun f => ⟨f,rfl⟩)

theorem rel_repr (f g : ι → ZFSet.{u}) :
    Rel U (Germ.ofFun f) (Germ.ofFun g) ↔ ∀ᶠ a in (U : Filter ι), f a ∈ g a :=
  Germ.liftRel_coe

theorem los_germ {n} (p : Formula n) (env : Fin n → ι → ZFSet.{u}) :
    realize (Rel U) p (fun i => Germ.ofFun (env i)) ↔
      ∀ᶠ a in (U : Filter ι), realize (fun x y : ZFSet.{u} => x ∈ y) p (fun i => env i a) := by
  induction p with
  | eq i j => exact Germ.coe_eq
  | mem i j => exact rel_repr U (env i) (env j)
  | not φ ih => exact (not_congr (ih env)).trans U.eventually_not.symm
  | and φ ψ ihφ ihψ =>
    exact ((ihφ env).and (ihψ env)).trans Filter.eventually_and.symm
  | ex φ ih =>
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨f,rfl⟩ := rep U x
      have henv : (fun i => (Germ.ofFun (extend f env i) : G U)) =
          extend (Germ.ofFun f) (fun i => Germ.ofFun (env i)) := map_extend (fun f => (Germ.ofFun f : G U)) _ _
      rw [← henv,ih] at hx
      exact hx.mono (fun a ha => ⟨f a,by
        have he : (fun i => extend f env i a) = extend (f a) (fun i => env i a) :=
          map_extend (fun g => g a) f env
        rwa [he] at ha⟩)
    · intro hx
      let R (a : ι) (z : ZFSet.{u}) := realize (fun x y : ZFSet.{u} => x ∈ y)
        φ (extend z (fun i => env i a))
      let f (a : ι) := if h : ∃ z, R a z then h.choose else ∅
      refine ⟨Germ.ofFun f, ?_⟩
      have henv : (fun i => (Germ.ofFun (extend f env i) : G U)) =
          extend (Germ.ofFun f) (fun i => Germ.ofFun (env i)) := map_extend (fun f => (Germ.ofFun f : G U)) _ _
      rw [← henv,ih]
      filter_upwards [hx] with a ha
      have he : (fun i => extend f env i a) = extend (f a) (fun i => env i a) :=
        map_extend (fun g => g a) f env
      rw [he]
      change R a (f a)
      have hR : ∃ z, R a z := ha
      rw [show f a = hR.choose from dite_eq_left hR]
      exact hR.choose_spec

theorem const_elementary {n} (p : Formula n) (env : Fin n → ZFSet.{u}) :
    realize (Rel U) p (fun i => Germ.const (env i)) ↔
      realize (fun x y : ZFSet.{u} => x ∈ y) p env :=
  (los_germ U p (fun i _ => env i)).trans Filter.eventually_const

/-- Extensionality follows from the exact formula already used by the internal quotient. -/
theorem rel_extensional : Ambient.Extensional (Rel U) := by
  apply (realize_extensionality (Rel U)).1
  exact (const_elementary U extensionalityFormula emptyEnv).2
    ((realize_extensionality (fun x y : ZFSet.{u} => x ∈ y)).2 fun _ _ => ZFSet.ext)

theorem rel_wf {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hcomplete : CompleteBelow U κ) :
    WellFounded (Rel U) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨x, hx⟩ => ?_⟩
  choose f hf using fun n => rep U (x n)
  let S (n : ℕ) : Set ι := {a | f (n+1) a ∈ f n a}
  have hS (n : ℕ) : S n ∈ (U : Filter ι) := by
    have hh := hx n
    rw [← hf (n+1),← hf n,rel_repr] at hh
    exact hh
  have hsize : Cardinal.mk (ULift.{u} ℕ) < κ := by simpa using hκ
  obtain ⟨a,ha⟩ := Filter.nonempty_of_mem
    (hcomplete (ULift.{u} ℕ) hsize (fun n => S n.down) (fun n => hS n.down))
  exact (wellFounded_iff_isEmpty_descending_chain.mp ZFSet.mem_wf).false
    ⟨fun n => f n a, fun n => mem_iInter.mp ha ⟨n⟩⟩

/-- Every predecessor of a set germ is represented by a function into one
ground ZF set. This proves genuine set-likeness, allowing a Mathlib-scale
Mostowski collapse without an assumption of a pre-existing target. -/
theorem rel_small (x : G U) : Nonempty (Ambient.SmallPred.{u,u+1} (Rel U) x) := by
  obtain ⟨g,rfl⟩ := rep U x
  let B : ZFSet.{u} := insert (∅ : ZFSet.{u}) (ZFSet.iUnion g)
  let code (f : ι → B) : G U := Germ.ofFun (fun i => (f i).val)
  let admissible := {f : ι → B // Rel U (code f) (Germ.ofFun g)}
  let e := equivShrink.{u} admissible
  refine ⟨⟨Shrink.{u} admissible,fun i => code (e.symm i).val,
    fun i => (e.symm i).property,?_⟩⟩
  intro y hy
  obtain ⟨f,rfl⟩ := rep U y
  let f' (i : ι) : B := if h : f i ∈ g i then
    ⟨f i,ZFSet.mem_insert_of_mem _ (ZFSet.mem_iUnion.2 ⟨i,h⟩)⟩
    else ⟨∅,ZFSet.mem_insert _ _⟩
  have hf' : code f' = Germ.ofFun f := by
    apply Germ.coe_eq.mpr
    exact ((rel_repr U f g).1 hy).mono (fun i hi => congrArg Subtype.val (dite_eq_left hi))
  let cf : admissible := ⟨f',hf'.symm ▸ hy⟩
  exact ⟨e cf, by rw [e.symm_apply_apply]; exact hf'⟩

/-- The collapsed target is the range of a literal map into Mathlib's
ZF-set universe; existential internal edges are exactly its members. -/
noncomputable def groundCollapse {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hcomplete : CompleteBelow U κ) : G U → ZFSet.{u} :=
  Ambient.toZFSet ∘ Ambient.collapse (rel_wf U hκ hcomplete) (fun x => (rel_small U x).some)

theorem groundCollapse_mem {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hcomplete : CompleteBelow U κ) (x y : G U) :
    groundCollapse U hκ hcomplete x ∈ groundCollapse U hκ hcomplete y ↔ Rel U x y :=
  (Ambient.mem_toZFSet_iff _ _).trans
    (Ambient.collapse_iff _ _ (rel_extensional U) x y).symm

theorem groundCollapse_injective {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hcomplete : CompleteBelow U κ) :
    Function.Injective (groundCollapse U hκ hcomplete) :=
  Ambient.toZFSet_injective.comp (Ambient.collapse_injective _ _ (rel_extensional U))

theorem groundCollapse_transitive {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hcomplete : CompleteBelow U κ) :
    KYGroundModel.BoundedUltrapower.Tr (Set.range (groundCollapse U hκ hcomplete)) :=
  by
    intro a b hx hy
    exact Ambient.collapseRange_zf_transitive _
      (fun x h => Ambient.collapse_transitive _ _ x _ h) hy hx

#print axioms rel_wf
#print axioms rel_small
#print axioms groundCollapse_injective


theorem mem_groundCollapse {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hcomplete : CompleteBelow U κ) (y : G U) (z : ZFSet.{u}) :
    z ∈ groundCollapse U hκ hcomplete y ↔
      ∃ x, Rel U x y ∧ groundCollapse U hκ hcomplete x = z := by
  constructor
  · intro h
    have ht := groundCollapse_transitive U hκ hcomplete h
      (show groundCollapse U hκ hcomplete y ∈ Set.range _ from ⟨y,rfl⟩)
    obtain ⟨x,rfl⟩ := ht
    exact ⟨x,(groundCollapse_mem U hκ hcomplete x y).1 h,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (groundCollapse_mem U hκ hcomplete x y).2 hx

theorem eventually_eq_of_small_range {κ : Cardinal.{u}} (hcomplete : CompleteBelow U κ)
    {J : Type u} (hsize : Cardinal.mk J < κ) (f : ι → ZFSet.{u}) (r : J → ZFSet.{u})
    (hr : ∀ᶠ a in (U : Filter ι), ∃ j, f a = r j) :
    ∃ j, ∀ᶠ a in (U : Filter ι), f a = r j := by
  by_contra h
  have hf (j : J) : {a | f a ≠ r j} ∈ (U : Filter ι) :=
    U.eventually_not.mpr (fun hj => h ⟨j,hj⟩)
  have hs := hcomplete J hsize _ hf
  obtain ⟨a,ha⟩ := Filter.nonempty_of_mem (Filter.inter_mem hs hr)
  obtain ⟨j,hj⟩ := ha.2
  exact (Set.mem_iInter.mp ha.1 j) hj

theorem predecessors_const_ordinal {κ : Cardinal.{u}} (hcomplete : CompleteBelow U κ)
    {α : Ordinal.{u}} (hα : α < κ.ord) (x : G U) :
    Rel U x (Germ.const α.toZFSet) ↔
      ∃ β < α, x = Germ.const β.toZFSet := by
  obtain ⟨f,rfl⟩ := rep U x
  constructor
  · intro hx
    have hsize : Cardinal.mk α.ToType < κ := by
      rw [Cardinal.mk_toType]
      exact Cardinal.lt_ord.mp hα
    have hr : ∀ᶠ a in (U : Filter ι),
        ∃ j : α.ToType, f a = j.toOrd.val.toZFSet := hx.mono (fun a ha => by
      obtain ⟨β,hβ,e⟩ := Ordinal.mem_toZFSet_iff.mp ha
      exact ⟨Ordinal.ToType.mk ⟨β,hβ⟩,
        e.symm.trans (congrArg (fun b : Set.Iio α => b.val.toZFSet)
          (Ordinal.ToType.mk.symm_apply_apply ⟨β,hβ⟩)).symm⟩)
    obtain ⟨j,hj⟩ := eventually_eq_of_small_range U hcomplete hsize f
      (fun j : α.ToType => j.toOrd.val.toZFSet) hr
    exact ⟨j.toOrd.val,j.toOrd.property,Germ.coe_eq.mpr hj⟩
  · rintro ⟨β,hβ,he⟩
    rw [he]
    exact Eventually.of_forall (fun _ => Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ)

theorem groundCollapse_below_ord {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hcomplete : CompleteBelow U κ) {α : Ordinal.{u}} (hα : α < κ.ord) :
    groundCollapse U hκ hcomplete (Germ.const α.toZFSet) = α.toZFSet := by
  refine wellFounded_lt.induction
    (C := fun α : Ordinal.{u} => α < κ.ord →
      groundCollapse U hκ hcomplete (Germ.const α.toZFSet) = α.toZFSet) α ?_ hα
  intro α ih ha
  ext z
  rw [mem_groundCollapse,Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨β,hβ,rfl⟩ := (predecessors_const_ordinal U hcomplete ha x).mp hx
    exact ⟨β,hβ,(ih β hβ (hβ.trans ha)).symm.trans hz⟩
  · rintro ⟨β,hβ,hz⟩
    exact ⟨Germ.const β.toZFSet,
      (predecessors_const_ordinal U hcomplete ha _).2 ⟨β,hβ,rfl⟩,
      (ih β hβ (hβ.trans ha)).trans hz⟩

section Seed

variable {κ : Cardinal.{u}} (V : Ultrafilter κ.ord.ToType)

noncomputable def ordinalSeed : G V := Germ.ofFun (fun a : κ.ord.ToType => a.toOrd.val.toZFSet)

theorem predecessors_ordinalSeed (tails : ContainsTails V) (normal : PressingDown V)
    (i₀ : κ.ord.ToType) (x : G V) :
    Rel V x (ordinalSeed V) ↔ ∃ i : κ.ord.ToType, x = Germ.const i.toOrd.val.toZFSet := by
  obtain ⟨f,rfl⟩ := rep V x
  constructor
  · intro hx
    let g (a : κ.ord.ToType) := if h : ∃ i : κ.ord.ToType, f a = i.toOrd.val.toZFSet
      then h.choose else i₀
    have hG : ∀ᶠ a in (V : Filter κ.ord.ToType),
        g a < a ∧ f a = (g a).toOrd.val.toZFSet := by
      filter_upwards [hx] with a ha
      obtain ⟨β,hβ,he⟩ := Ordinal.mem_toZFSet_iff.mp ha
      let i := Ordinal.ToType.mk (⟨β,hβ.trans a.toOrd.property⟩ : Set.Iio κ.ord)
      have hival : i.toOrd.val = β :=
        congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
      have hi : ∃ j : κ.ord.ToType, f a = j.toOrd.val.toZFSet :=
        ⟨i,he.symm.trans (congrArg Ordinal.toZFSet hival).symm⟩
      have f_eq : f a = (g a).toOrd.val.toZFSet := by
        dsimp only [g]
        rw [dite_eq_left hi]
        exact hi.choose_spec
      have hglt : g a < a := by
        apply Ordinal.ToType.mk.symm.strictMono.lt_iff_lt.mp
        exact Ordinal.toZFSet_mem_toZFSet_iff.mp (f_eq ▸ ha)
      exact ⟨hglt,f_eq⟩
    obtain ⟨i,hi⟩ := normal g (hG.mono (fun _ h => h.1))
    exact ⟨i,Germ.coe_eq.mpr ((hG.and hi).mono (fun _ h => h.2 ▸ h.1.2))⟩
  · rintro ⟨i,he⟩
    rw [he]
    exact (tails i).mono (fun a ha =>
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.ToType.mk.symm.strictMono ha))

theorem groundCollapse_seed (hκ : ℵ₀ < κ)
    (hcomplete : CompleteBelow V κ) (tails : ContainsTails V) (normal : PressingDown V)
    (i₀ : κ.ord.ToType) :
    groundCollapse V hκ hcomplete (ordinalSeed V) = κ.ord.toZFSet := by
  ext z
  rw [mem_groundCollapse,Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨i,rfl⟩ := (predecessors_ordinalSeed V tails normal i₀ x).1 hx
    exact ⟨i.toOrd.val,i.toOrd.property,
      (groundCollapse_below_ord V hκ hcomplete i.toOrd.property).symm.trans hz⟩
  · rintro ⟨β,hβ,hz⟩
    let i := Ordinal.ToType.mk (⟨β,hβ⟩ : Set.Iio κ.ord)
    have hi : i.toOrd.val = β :=
      congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
    refine ⟨Germ.const i.toOrd.val.toZFSet,
      (predecessors_ordinalSeed V tails normal i₀ _).2 ⟨i,rfl⟩,?_⟩
    rw [groundCollapse_below_ord V hκ hcomplete i.toOrd.property,hi,hz]

end Seed

section PairDiag

variable {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hcomplete : CompleteBelow U κ)
local notation "c" => groundCollapse U hκ hcomplete

theorem groundCollapse_upair (f g : ι → ZFSet.{u}) :
    c (Germ.ofFun (fun a => ({f a,g a} : ZFSet.{u}))) =
      ({c (Germ.ofFun f),c (Germ.ofFun g)} : ZFSet.{u}) := by
  ext z
  rw [mem_groundCollapse,ZFSet.mem_pair]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨r,rfl⟩ := rep U x
    have hr := (rel_repr U r _).1 hx
    have hd := U.eventually_or.1 (hr.mono (fun _ h => ZFSet.mem_pair.1 h))
    rcases hd with hf | hg
    · exact Or.inl (he.symm.trans (congrArg c (Germ.coe_eq.mpr hf)))
    · exact Or.inr (he.symm.trans (congrArg c (Germ.coe_eq.mpr hg)))
  · rintro (rfl | rfl)
    · exact ⟨Germ.ofFun f, (rel_repr U f _).2
        (Eventually.of_forall (fun _ => ZFSet.mem_pair.2 (Or.inl rfl))),rfl⟩
    · exact ⟨Germ.ofFun g, (rel_repr U g _).2
        (Eventually.of_forall (fun _ => ZFSet.mem_pair.2 (Or.inr rfl))),rfl⟩

theorem groundCollapse_pair (f g : ι → ZFSet.{u}) :
    c (Germ.ofFun (fun a => ZFSet.pair (f a) (g a))) =
      ZFSet.pair (c (Germ.ofFun f)) (c (Germ.ofFun g)) := by
  change c (Germ.ofFun (fun a => ({ {f a}, {f a,g a} } : ZFSet.{u}))) = _
  rw [groundCollapse_upair]
  have hsing : c (Germ.ofFun (fun a => ({f a} : ZFSet.{u}))) = {c (Germ.ofFun f)} := by
    simpa only [ZFSet.pair_eq_singleton] using groundCollapse_upair U hκ hcomplete f f
  rw [hsing,groundCollapse_upair]
  rfl

theorem groundCollapse_pairs :
    KYGroundModel.BoundedUltrapower.Pairs (Set.range c) := by
  rintro ⟨a,x,rfl⟩ ⟨b,y,rfl⟩
  obtain ⟨f,rfl⟩ := rep U x
  obtain ⟨g,rfl⟩ := rep U y
  exact ⟨Germ.ofFun (fun i => {f i,g i}),groundCollapse_upair U hκ hcomplete f g⟩

end PairDiag

section ActualGraph

variable {κ : Cardinal.{u}} (V : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ)
    (hcomplete : CompleteBelow V κ)
local notation "c" => groundCollapse V hκ hcomplete

/-- The full actual Kuratowski graph of any external κ-sequence of
ultrapower values is an element of the transitive ground ultrapower.
The representative at coordinate α is the graph truncated at α. -/
theorem ground_kappa_graph (tails : ContainsTails V) (normal : PressingDown V)
    (i₀ : κ.ord.ToType) (s : κ.ord.ToType → G V) :
    ∃ x : G V, ∀ z, z ∈ c x ↔
      ∃ i : κ.ord.ToType, z = ZFSet.pair i.toOrd.val.toZFSet (c (s i)) := by
  choose f hf using fun i => rep V (s i)
  let row (a : κ.ord.ToType) : ZFSet.{u} := ZFSet.range
    (fun i : Set.Iio a => ZFSet.pair i.val.toOrd.val.toZFSet (f i.val a))
  refine ⟨Germ.ofFun row,fun z => ?_⟩
  rw [mem_groundCollapse]
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨q,rfl⟩ := rep V x
    let ix (a : κ.ord.ToType) := if h : ∃ i : Set.Iio a,
      ZFSet.pair i.val.toOrd.val.toZFSet (f i.val a) = q a then h.choose.val else i₀
    have hix : ∀ᶠ a in (V : Filter κ.ord.ToType), ix a < a ∧
        ZFSet.pair (ix a).toOrd.val.toZFSet (f (ix a) a) = q a := by
      filter_upwards [(rel_repr V q row).1 hx] with a ha
      have h : ∃ i : Set.Iio a, ZFSet.pair i.val.toOrd.val.toZFSet (f i.val a) = q a :=
        ZFSet.mem_range.mp ha
      have he : ix a = h.choose.val := dite_eq_left h
      exact ⟨he.symm ▸ h.choose.property,he.symm ▸ h.choose_spec⟩
    obtain ⟨i,hi⟩ := normal ix (hix.mono (fun _ h => h.1))
    have hq : Germ.ofFun q = (Germ.ofFun
        (fun a => ZFSet.pair i.toOrd.val.toZFSet (f i a)) : G V) := by
      apply Germ.coe_eq.mpr
      filter_upwards [hix,hi] with a ha hb
      exact (hb ▸ ha.2).symm
    refine ⟨i,?_⟩
    rw [hq,groundCollapse_pair] at hz
    change ZFSet.pair (c (Germ.const i.toOrd.val.toZFSet)) (c (Germ.ofFun (f i))) = z at hz
    rw [groundCollapse_below_ord V hκ hcomplete i.toOrd.property,hf] at hz
    exact hz.symm
  · rintro ⟨i,rfl⟩
    refine ⟨Germ.ofFun (fun a => ZFSet.pair i.toOrd.val.toZFSet (f i a)),?_ ,?_⟩
    · exact (rel_repr V _ _).2 ((tails i).mono
        (fun a ha => ZFSet.mem_range.mpr ⟨⟨i,ha⟩,rfl⟩))
    · rw [groundCollapse_pair]
      change ZFSet.pair (c (Germ.const i.toOrd.val.toZFSet)) (c (Germ.ofFun (f i))) = _
      rw [groundCollapse_below_ord V hκ hcomplete i.toOrd.property,hf]

end ActualGraph

#print axioms groundCollapse_seed
#print axioms ground_kappa_graph

section Replacement

open KYGroundModel.BoundedUltrapower
open KYGroundModel.ZFSyntax (axReplacement realize_axReplacement)
variable {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hcomplete : CompleteBelow U κ)
local notation "c" => groundCollapse U hκ hcomplete
local notation "M" => Set.range c

noncomputable def germInModel (x : G U) : Elem M := ⟨c x,x,rfl⟩

theorem germInModel_bijective : Function.Bijective (germInModel U hκ hcomplete) :=
  ⟨fun _ _ h => groundCollapse_injective U hκ hcomplete (congrArg Subtype.val h),
    fun ⟨_,x,rfl⟩ => ⟨x,rfl⟩⟩

theorem groundCollapse_elementary {n} (p : Formula n) (env : Fin n → ZFSet.{u}) :
    realize Mem p (fun i => germInModel U hκ hcomplete (Germ.const (env i))) ↔
      realize (fun a b : ZFSet.{u} => a ∈ b) p env :=
  (realize_of_bijective_mem_map (germInModel U hκ hcomplete)
    (germInModel_bijective U hκ hcomplete) (groundCollapse_mem U hκ hcomplete)
    p (fun i => Germ.const (env i))).trans (const_elementary U p env)

theorem zf_replacement {n} (φ : Formula (n+2)) (ρ : Fin n → ZFSet.{u}) :
    realize (fun a b : ZFSet.{u} => a ∈ b) (axReplacement φ) ρ := by
  apply (realize_axReplacement _ φ ρ).2
  intro a ht
  let f (x : a) : ZFSet.{u} := (ht x.val x.property).choose
  refine ⟨ZFSet.range f,fun z => ZFSet.mem_range.trans ?_⟩
  constructor
  · rintro ⟨⟨x,hx⟩,rfl⟩
    exact ⟨x,hx,(ht x hx).choose_spec.1⟩
  · rintro ⟨x,hx,hz⟩
    exact ⟨⟨x,hx⟩,((ht x hx).choose_spec.2 z hz).symm⟩

theorem groundCollapse_replacement : Repl M := by
  intro n φ ρ
  have ground : realize (fun a b : ZFSet.{u} => a ∈ b)
      (KYGroundModel.ZFSyntax.allClose n (axReplacement φ)) emptyEnv :=
    (KYGroundModel.ZFSyntax.realize_allClose _ _).2 (zf_replacement φ)
  have mt := (groundCollapse_elementary U hκ hcomplete
    (KYGroundModel.ZFSyntax.allClose n (axReplacement φ)) emptyEnv).2 ground
  have he : (fun i : Fin 0 => germInModel U hκ hcomplete (Germ.const (emptyEnv i))) = emptyEnv :=
    funext (fun i => Fin.elim0 i)
  rw [he] at mt
  exact (realize_axReplacement _ φ ρ).1 ((KYGroundModel.ZFSyntax.realize_allClose _ _).1 mt ρ)

theorem groundCollapse_lit_ordinal (α : Ordinal.{u}) : α.toZFSet ∈ M := by
  let e (β : Ordinal.{u}) := germInModel U hκ hcomplete (Germ.const β.toZFSet)
  have hOrd (β : Ordinal.{u}) : (e β).val.IsOrdinal := by
    apply isOrdinal_in_transitive_target (T := M)
      (fun hb ha => groundCollapse_transitive U hκ hcomplete ha hb)
    apply (groundCollapse_elementary U hκ hcomplete vonNeumannOneFormula (fun _ => β.toZFSet)).2
    let h := ZFSet.isOrdinal_toZFSet β
    exact (realize_vonNeumannOne _ _).2
      ⟨fun _ _ hy hz => h.isTransitive.mem_trans hz hy,
        fun _ _ _ hx hy hz => h.mem_trans' hz hy hx⟩
  have hlower (β : Ordinal.{u}) : β ≤ (e β).val.rank := by
    refine wellFounded_lt.induction (C := fun a : Ordinal.{u} => a ≤ (e a).val.rank) β ?_
    intro a ih
    apply le_of_not_gt
    intro hle
    have he : (e ((e a).val.rank)).val ∈ (e a).val := by
      apply (groundCollapse_elementary U hκ hcomplete (.mem (0 : Fin 2) 1)
        (vec2 ((e a).val.rank.toZFSet) a.toZFSet)).2
      exact Ordinal.toZFSet_mem_toZFSet_iff.2 hle
    exact (not_lt_of_ge (ih _ hle)) (ZFSet.rank_lt_of_mem he)
  rcases lt_or_eq_of_le (hlower α) with h | he
  · have hm : α.toZFSet ∈ (e α).val := by
      rw [← (hOrd α).toZFSet_rank_eq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.2 h
    exact groundCollapse_transitive U hκ hcomplete hm (e α).property
  · rw [he,(hOrd α).toZFSet_rank_eq]
    exact (e α).property

end Replacement

section Reshape

open KYGroundModel.BoundedUltrapower
variable {X : Set ZFSet.{u}}

def reindexGraphFormula : Formula 4 :=
  .ex (.ex ((pairF 2 3 1).and ((pairInF 0 3 4).and (pairInF 0 1 5))))

theorem realize_reindexGraphFormula (hX : Tr X) (hP : Pairs X)
    (v β cover values : Elem X) :
    realize Mem reindexGraphFormula (vec4 v β cover values) ↔
      ∃ i y : Elem X, v.val = ZFSet.pair β.val y.val ∧
        ZFSet.pair i.val β.val ∈ cover.val ∧ ZFSet.pair i.val y.val ∈ values.val := by
  change (∃ y i : Elem X, realize Mem _ (extend i (extend y (vec4 v β cover values)))) ↔ _
  simp only [realize,realize_pairF hX hP,
    realize_pairInF hX hP]
  exact ⟨fun ⟨y,i,h⟩ => ⟨i,y,h⟩,fun ⟨i,y,h⟩ => ⟨y,i,h⟩⟩

theorem pairIn_model (hP : Pairs X) (a b : Elem X) : ZFSet.pair a.val b.val ∈ X := by
  have hsingle : ({a.val} : ZFSet.{u}) ∈ X := by
    simpa only [ZFSet.pair_eq_singleton] using hP a a
  exact hP ⟨{a.val},hsingle⟩ ⟨{a.val,b.val},hP a b⟩

/-- Real internal Replacement, using a given internal cover and the
recoded sequence. Fibers need no choice: the recoded values are
constant on them, so the output at each β is unique. -/
theorem reindex_graph_replacement (hX : Tr X) (hP : Pairs X) (hRep : Repl X)
    {I J : Type u} (idx : I → Elem X) (jdx : J → Elem X)
    (idxInj : Function.Injective idx) (jdxInj : Function.Injective jdx)
    (dom cover values : Elem X) (f : I → J) (surj : Function.Surjective f) (s : J → Elem X)
    (domCode : ∀ β : Elem X, Mem β dom ↔ ∃ j, jdx j = β)
    (coverCode : ∀ z : ZFSet.{u}, z ∈ cover.val ↔
      ∃ i, z = ZFSet.pair (idx i).val (jdx (f i)).val)
    (valuesCode : ∀ z : ZFSet.{u}, z ∈ values.val ↔
      ∃ i, z = ZFSet.pair (idx i).val (s (f i)).val) :
    ∃ g : Elem X, ∀ z : ZFSet.{u}, z ∈ g.val ↔
      ∃ j, z = ZFSet.pair (jdx j).val (s j).val := by
  have spec (v β : Elem X) :
      realize Mem reindexGraphFormula (extend v (extend β (vec2 cover values))) ↔
      ∃ i, jdx (f i) = β ∧ v.val = ZFSet.pair β.val (s (f i)).val := by
    change realize Mem reindexGraphFormula (vec4 v β cover values) ↔ _
    rw [realize_reindexGraphFormula hX hP]
    constructor
    · rintro ⟨i,y,hv,hc,hs⟩
      obtain ⟨a,ha⟩ := (coverCode _).1 hc
      obtain ⟨b,hb⟩ := (valuesCode _).1 hs
      have hi := idxInj (Subtype.ext ((ZFSet.pair_inj.1 ha).1.symm.trans (ZFSet.pair_inj.1 hb).1))
      subst b
      exact ⟨a,Subtype.ext (ZFSet.pair_inj.1 ha).2.symm,
        hv.trans (congrArg (ZFSet.pair β.val) (ZFSet.pair_inj.1 hb).2)⟩
    · rintro ⟨i,rfl,hv⟩
      exact ⟨idx i,s (f i),hv,(coverCode _).2 ⟨i,rfl⟩,(valuesCode _).2 ⟨i,rfl⟩⟩
  have htotal (β : Elem X) (hβ : Mem β dom) :
      ∃! v : Elem X, realize Mem reindexGraphFormula (extend v (extend β (vec2 cover values))) := by
    obtain ⟨j,rfl⟩ := (domCode β).1 hβ
    obtain ⟨i,hi⟩ := surj j
    refine ⟨⟨_,pairIn_model hP (jdx j) (s j)⟩,
      (spec _ _).2 ⟨i,congrArg jdx hi, congrArg (fun a => ZFSet.pair (jdx j).val (s a).val) hi.symm⟩,?_⟩
    intro v hv
    obtain ⟨k,hk,hv'⟩ := (spec _ _).1 hv
    exact Subtype.ext (hv'.trans (congrArg (fun a => ZFSet.pair (jdx j).val (s a).val) (jdxInj hk)))
  obtain ⟨g,hg⟩ := hRep reindexGraphFormula (vec2 cover values) dom htotal
  refine ⟨g,fun z => ?_⟩
  constructor
  · intro hz
    let v : Elem X := ⟨z,hX hz g.property⟩
    obtain ⟨β,_,hv⟩ := (hg v).1 hz
    obtain ⟨i,rfl,hv'⟩ := (spec v β).1 hv
    exact ⟨f i,hv'⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := surj j
    let v : Elem X := ⟨_,pairIn_model hP (jdx j) (s j)⟩
    exact (hg v).2 ⟨jdx j,(domCode _).2 ⟨j,rfl⟩,
      (spec _ _).2 ⟨i,congrArg jdx hi,congrArg (fun a => ZFSet.pair (jdx j).val (s a).val) hi.symm⟩⟩

end Reshape

section Short

open KYGroundModel.BoundedUltrapower
variable {κ : Cardinal.{u}} (V : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ)
    (hcomplete : CompleteBelow V κ)
local notation "c" => groundCollapse V hκ hcomplete
local notation "M" => Set.range c

/-- Actual closure at every ordinal length strictly below κ⁺.
The cover of γ and the recoded sequence are separately shown to be
members of M by κ-sequence closure; internal Replacement makes the
original exact graph, without a choice principle inside the target. -/
theorem ground_short_ordinal_graph (nonprincipal :
    ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (normal : PressingDown V) {γ : Ordinal.{u}} (hγ : γ < (Order.succ κ).ord)
    (s : γ.ToType → Elem M) :
    ∃ g : Elem M, ∀ z : ZFSet.{u}, z ∈ g.val ↔
      ∃ i : γ.ToType, z = ZFSet.pair i.toOrd.val.toZFSet (s i).val := by
  let dom : Elem M := ⟨γ.toZFSet,groundCollapse_lit_ordinal V hκ hcomplete γ⟩
  by_cases h0 : γ = 0
  · have he : γ.toZFSet = (∅ : ZFSet.{u}) := h0 ▸ Ordinal.toZFSet_zero
    refine ⟨dom,fun z => ?_⟩
    change z ∈ γ.toZFSet ↔ _
    rw [he]
    refine iff_of_false (ZFSet.notMem_empty _) ?_
    rintro ⟨i,_⟩
    have hm : i.toOrd.val.toZFSet ∈ γ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.2 i.toOrd.property
    exact ZFSet.notMem_empty _ (he ▸ hm)
  have hpos : 0 < γ := bot_lt_iff_ne_bot.mpr h0
  let _ : Nonempty γ.ToType := ⟨Ordinal.ToType.mk ⟨0,hpos⟩⟩
  have hsize : Cardinal.mk γ.ToType ≤ Cardinal.mk κ.ord.ToType := by
    rw [Cardinal.mk_toType,Cardinal.mk_ord_toType]
    exact Order.lt_succ_iff.mp (Cardinal.lt_ord.mp hγ)
  obtain ⟨cover,hcover⟩ := KYClosedDecision.exists_ground_cover hsize
  let idx (i : κ.ord.ToType) : Elem M :=
    ⟨i.toOrd.val.toZFSet,groundCollapse_lit_ordinal V hκ hcomplete i.toOrd.val⟩
  let jdx (i : γ.ToType) : Elem M :=
    ⟨i.toOrd.val.toZFSet,groundCollapse_lit_ordinal V hκ hcomplete i.toOrd.val⟩
  have hinj {α : Ordinal.{u}} : Function.Injective
      (fun i : α.ToType => i.toOrd.val.toZFSet) :=
    Ordinal.toZFSet_strictMono.injective.comp (Subtype.val_injective.comp
      Ordinal.ToType.mk.symm.injective)
  have tails := containsTails_of_completeBelow hκ.le V hcomplete nonprincipal
  have hκord : 0 < κ.ord := Cardinal.ord_pos.2 (aleph0_pos.trans hκ)
  let i₀ := Ordinal.ToType.mk (⟨0,hκord⟩ : Set.Iio κ.ord)
  let chooseRep (x : Elem M) : G V := x.property.choose
  have repSpec (x : Elem M) : c (chooseRep x) = x.val := x.property.choose_spec
  obtain ⟨C,hC⟩ := ground_kappa_graph V hκ hcomplete tails normal i₀
    (fun i => chooseRep (jdx (cover i)))
  obtain ⟨S,hS⟩ := ground_kappa_graph V hκ hcomplete tails normal i₀
    (fun i => chooseRep (s (cover i)))
  let coverObj := germInModel V hκ hcomplete C
  let valuesObj := germInModel V hκ hcomplete S
  have cc : ∀ z : ZFSet.{u}, z ∈ coverObj.val ↔
      ∃ i, z = ZFSet.pair (idx i).val (jdx (cover i)).val := by
    intro z
    change z ∈ c C ↔ _
    rw [hC]
    simp only [repSpec]
    rfl
  have sc : ∀ z : ZFSet.{u}, z ∈ valuesObj.val ↔
      ∃ i, z = ZFSet.pair (idx i).val (s (cover i)).val := by
    intro z
    change z ∈ c S ↔ _
    rw [hS]
    simp only [repSpec]
    rfl
  have dc (β : Elem M) : Mem β dom ↔ ∃ j, jdx j = β := by
    change β.val ∈ γ.toZFSet ↔ _
    rw [Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨i,hi,he⟩
      refine ⟨Ordinal.ToType.mk ⟨i,hi⟩,Subtype.ext ?_⟩
      exact (congrArg (fun j : Set.Iio γ => j.val.toZFSet)
        (Ordinal.ToType.mk.symm_apply_apply ⟨i,hi⟩)).trans he
    · rintro ⟨j,rfl⟩
      exact ⟨j.toOrd.val,j.toOrd.property,rfl⟩
  exact reindex_graph_replacement (groundCollapse_transitive V hκ hcomplete)
    (groundCollapse_pairs V hκ hcomplete) (groundCollapse_replacement V hκ hcomplete)
    idx jdx (fun _ _ h => hinj (congrArg Subtype.val h))
    (fun _ _ h => hinj (congrArg Subtype.val h)) dom coverObj valuesObj cover hcover s dc cc sc

end Short

#print axioms groundCollapse_elementary
#print axioms groundCollapse_replacement
#print axioms groundCollapse_lit_ordinal
#print axioms reindex_graph_replacement
#print axioms ground_short_ordinal_graph

end KaragilaYuan.GroundUltrapower.Actual
