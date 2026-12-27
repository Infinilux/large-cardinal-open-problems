import KYFactorZFSetBridge
import Mathlib.SetTheory.ZFC.Ordinal

namespace KaragilaYuan.InternalLos

open Cardinal Ordinal Set
open scoped Classical
universe u v

noncomputable abbrev OrdIndex (κ : Cardinal.{u}) := Set.Iio κ.ord

/-- The source model contains the actual von Neumann ordinals up to and
including κ. The injection does not assert that arbitrary ambient sets
are in the source. -/
structure OrdinalCodes (κ : Cardinal.{u}) (M : Type v) (base : M → M → Prop) where
  value : M → ZFSet.{u}
  injective : Function.Injective value
  mem_value : ∀ a b, base a b ↔ value a ∈ value b
  endpoint : M
  endpoint_value : value endpoint = κ.ord.toZFSet
  code : OrdIndex κ → M
  code_value : ∀ i, value (code i) = i.val.toZFSet

/-- In a transitive source, every smaller ordinal code is a member
of the one admitted endpoint. No independent ordinal-closure axiom. -/
noncomputable def OrdinalCodes.ofTransitive (κ : Cardinal.{u}) (T : Set ZFSet.{u})
    (hT : ∀ {x y}, y ∈ T → x ∈ y → x ∈ T) (hk : κ.ord.toZFSet ∈ T) :
    OrdinalCodes κ T (fun a b : T => a.val ∈ b.val) where
  value := Subtype.val
  injective := Subtype.val_injective
  mem_value _ _ := Iff.rfl
  endpoint := ⟨κ.ord.toZFSet,hk⟩
  endpoint_value := rfl
  code i := ⟨i.val.toZFSet,hT hk (Ordinal.toZFSet_mem_toZFSet_iff.mpr i.property)⟩
  code_value _ := rfl

variable {κ : Cardinal.{u}} {M : Type v} {base : M → M → Prop}
variable {W : InternalData (OrdIndex κ) M}

def belowIndex (j : OrdIndex κ) (i : Set.Iio j.val) : OrdIndex κ :=
  ⟨i.val,(Set.mem_Iio.mp i.property).trans (Set.mem_Iio.mp j.property)⟩

theorem OrdinalCodes.code_injective (D : OrdinalCodes κ M base) : Function.Injective D.code := by
  intro i j h
  have hv := congrArg D.value h
  rw [D.code_value,D.code_value] at hv
  exact Subtype.ext (Ordinal.toZFSet_strictMono.injective hv)

theorem OrdinalCodes.mem_code_iff (D : OrdinalCodes κ M base) (i j : OrdIndex κ) :
    base (D.code i) (D.code j) ↔ i < j := by
  rw [D.mem_value,D.code_value,D.code_value]
  exact Ordinal.toZFSet_mem_toZFSet_iff

theorem OrdinalCodes.mem_endpoint (D : OrdinalCodes κ M base) (i : OrdIndex κ) :
    base (D.code i) D.endpoint := by
  rw [D.mem_value,D.code_value,D.endpoint_value]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr i.property

theorem OrdinalCodes.member_of_code (D : OrdinalCodes κ M base) (j : OrdIndex κ) (x : M) :
    base x (D.code j) ↔ ∃ i : Set.Iio j.val, x = D.code (belowIndex j i) := by
  rw [D.mem_value,D.code_value,Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨i,hi,he⟩
    refine ⟨⟨i,hi⟩,D.injective ?_⟩
    rw [D.code_value]
    exact he.symm
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.property,(D.code_value (belowIndex j i)).symm⟩

/-- Completeness on those small families which have a code inside W.
Individual set membership plus external indexing is not sufficient. -/
structure NamedKappaComplete (κ : Cardinal.{u}) (W : InternalData (OrdIndex κ) M)
    (U : InternalU W) where
  FamilyOK : (J : Type (u+1)) → (J → OrdIndex κ → Prop) → Prop
  intersection : ∀ {J : Type (u+1)} (A : J → OrdIndex κ → Prop),
    Cardinal.mk J < Cardinal.lift.{u+1} κ → FamilyOK J A → (∀ j, W.SetOK (A j)) →
    (∀ j, U.Large (A j)) → U.Large (fun i => ∀ j, A j i)

def BelowFiberFamilies (D : OrdinalCodes κ M base) {U : InternalU W}
    (K : NamedKappaComplete κ W U) : Prop :=
  ∀ (f : IFun W) (j : OrdIndex κ),
    K.FamilyOK (Set.Iio j.val)
      (fun i a => ¬agree f (IFun.constant W (D.code (belowIndex j i))) a)

/-- Absence of a large lower fiber makes the complement of the lower
ordinal bound large. This is the only κ-completeness use for lower
constants, and does not quantify over arbitrary ambient families. -/
theorem large_not_below_of_no_fiber (C : BaseClosure W base) (U : InternalU W)
    (D : OrdinalCodes κ M base) (K : NamedKappaComplete κ W U) (hK : BelowFiberFamilies D K)
    (f : IFun W) (j : OrdIndex κ)
    (hn : ∀ i : Set.Iio j.val, ¬U.Large (agree f (IFun.constant W (D.code (belowIndex j i))))) :
    U.Large (fun a => ¬related base f (IFun.constant W (D.code j)) a) := by
  have hbound : Cardinal.mk (Set.Iio j.val) < Cardinal.lift.{u+1} κ := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lt]
    exact Cardinal.lt_ord.mp j.property
  have hlarge := K.intersection _ hbound (hK f j)
    (fun i => W.complOK (C.agreeOK f (IFun.constant W (D.code (belowIndex j i)))))
    (fun i => (U.complement (C.agreeOK f (IFun.constant W (D.code (belowIndex j i))))).mpr (hn i))
  apply U.upwards ?_ (W.complOK (C.relatedOK f (IFun.constant W (D.code j)))) ?_ hlarge
  · -- The full intersection is the separation-coded complement of one comparison.
    have he : (fun a => ∀ i : Set.Iio j.val,
        ¬agree f (IFun.constant W (D.code (belowIndex j i))) a) =
        (fun a => ¬related base f (IFun.constant W (D.code j)) a) := by
      funext a
      apply propext
      change (∀ i : Set.Iio j.val, ¬f.val a = D.code (belowIndex j i)) ↔ ¬base (f.val a) (D.code j)
      rw [D.member_of_code]
      simp only [not_exists]
    rw [he]
    exact W.complOK (C.relatedOK f (IFun.constant W (D.code j)))
  · intro a ha h
    obtain ⟨i,hi⟩ := (D.member_of_code j (f.val a)).mp h
    exact ha i hi

theorem constant_below_ordinal (C : BaseClosure W base) (U : InternalU W)
    (D : OrdinalCodes κ M base) (K : NamedKappaComplete κ W U)
    (hK : BelowFiberFamilies D K) (f : IFun W) (j : OrdIndex κ)
    (hf : U.Large (related base f (IFun.constant W (D.code j)))) :
    ∃ i : Set.Iio j.val, U.Large (agree f (IFun.constant W (D.code (belowIndex j i)))) := by
  by_contra h
  have hm := large_not_below_of_no_fiber C U D K hK f j (fun i hi => h ⟨i,hi⟩)
  exact (U.complement (C.relatedOK f (IFun.constant W (D.code j)))).mp hm hf

/-- Existence of the identity graph is an internal-model hypothesis. -/
def ordinalId (D : OrdinalCodes κ M base)
    (admitId : W.GraphOK (fun i x => x = D.code i)) : IFun W := ⟨D.code,admitId⟩

def diagonal (C : BaseClosure W base) (U : InternalU W) (x : M) :
    InternalUltrapower C U := classOf C U (IFun.constant W x)

theorem diagonal_mem_iff (C : BaseClosure W base) (U : InternalU W) (x y : M) :
    ultraMem C U (diagonal C U x) (diagonal C U y) ↔ base x y := by
  change (U.Large (fun _ => base x y)) ↔ base x y
  exact U.constant_iff _

theorem tails_from_named_completeness (C : BaseClosure W base) (U : InternalU W)
    (D : OrdinalCodes κ M base) (K : NamedKappaComplete κ W U) (hK : BelowFiberFamilies D K)
    (admitId : W.GraphOK (fun i x => x = D.code i))
    (nonprincipal : ∀ j, ¬U.Large (fun i => i = j))
    (j : OrdIndex κ) : U.Large (related base (IFun.constant W (D.code j)) (ordinalId D admitId)) := by
  let f := ordinalId D admitId
  have hn (i : OrdIndex κ) : ¬U.Large (agree f (IFun.constant W (D.code i))) := by
    have hcongr : agree f (IFun.constant W (D.code i)) = (fun a => a = i) := by
      funext a
      apply propext
      change D.code a = D.code i ↔ a = i
      exact ⟨fun h => D.code_injective h,congrArg D.code⟩
    rw [hcongr]
    exact nonprincipal i
  have hle := large_not_below_of_no_fiber C U D K hK f j (fun i => hn (belowIndex j i))
  have hleOK := W.complOK (C.relatedOK f (IFun.constant W (D.code j)))
  have hneOK := W.complOK (C.agreeOK f (IFun.constant W (D.code j)))
  have hne := (U.complement (C.agreeOK f (IFun.constant W (D.code j)))).mpr (hn j)
  refine U.upwards (W.interOK hleOK hneOK)
    (C.relatedOK (IFun.constant W (D.code j)) f) ?_ (U.intersection hleOK hneOK hle hne)
  rintro i ⟨hi,hij⟩
  have hl : ¬i < j := fun h => hi ((D.mem_code_iff i j).mpr h)
  have hd : j ≠ i := fun h => hij (congrArg D.code h.symm)
  exact (D.mem_code_iff j i).mpr (lt_of_le_of_ne (le_of_not_gt hl) hd)

/-- Ordinary pressing down for W-internal graphs that take values in κ.
No normality for unrestricted externally assembled graphs is postulated. -/
def NormalOrdinalGraphs (D : OrdinalCodes κ M base) (U : InternalU W)
    (admitId : W.GraphOK (fun i x => x = D.code i)) : Prop :=
  ∀ f : IFun W, (∀ i, ∃ j, f.val i = D.code j) →
    U.Large (related base f (ordinalId D admitId)) →
      ∃ j, U.Large (agree f (IFun.constant W (D.code j)))

def GraphRestriction (W : InternalData (OrdIndex κ) M) : Prop :=
  ∀ (f : IFun W) (S : OrdIndex κ → Prop), W.SetOK S →
    W.GraphOK (fun i x => S i ∧ x = f.val i)

theorem regressive_constancy (C : BaseClosure W base) (U : InternalU W)
    (D : OrdinalCodes κ M base) (admitId : W.GraphOK (fun i x => x = D.code i))
    (restrict : GraphRestriction W) (normal : NormalOrdinalGraphs D U admitId)
    (i₀ : OrdIndex κ) (f : IFun W) (hf : U.Large (related base f (ordinalId D admitId))) :
    ∃ j, U.Large (agree f (IFun.constant W (D.code j))) := by
  classical
  let S := related base f (ordinalId D admitId)
  have hS := C.relatedOK f (ordinalId D admitId)
  let g₀ (i : OrdIndex κ) := if S i then f.val i else D.code i₀
  have hg₀ : W.GraphOK (fun i x => x = g₀ i) := by
    have he : (fun i x => x = g₀ i) =
        (fun i x => (S i ∧ x = f.val i) ∨ (¬S i ∧ x = D.code i₀)) := by
      funext i x
      by_cases hi : S i <;> simp [g₀,hi]
    rw [he]
    exact W.unionGraphOK (restrict f S hS) (W.constantOnOK (W.complOK hS) _)
  let g : IFun W := ⟨g₀,hg₀⟩
  have heq (i : OrdIndex κ) (hi : S i) : g.val i = f.val i := ite_eq_left hi
  have hgRange (i : OrdIndex κ) : ∃ j, g.val i = D.code j := by
    by_cases hi : S i
    · obtain ⟨j,hj⟩ := (D.member_of_code i (f.val i)).mp hi
      exact ⟨belowIndex i j,(heq i hi).trans hj⟩
    · exact ⟨i₀,ite_eq_right hi⟩
  have hgReg : U.Large (related base g (ordinalId D admitId)) := by
    refine U.upwards hS (C.relatedOK g (ordinalId D admitId)) ?_ hf
    intro i hi
    change base (g.val i) (D.code i)
    exact (heq i hi).symm ▸ hi
  obtain ⟨j,hj⟩ := normal g hgRange hgReg
  have hFiber := C.agreeOK g (IFun.constant W (D.code j))
  refine ⟨j,U.upwards (W.interOK hS hFiber)
    (C.agreeOK f (IFun.constant W (D.code j))) ?_ (U.intersection hS hFiber hf hj)⟩
  rintro i ⟨hi,h⟩
  exact (heq i hi).symm.trans h

theorem class_representative (C : BaseClosure W base) (U : InternalU W) (x : InternalUltrapower C U) :
    ∃ f : IFun W, classOf C U f = x :=
  Quotient.inductionOn x (fun f => ⟨f,rfl⟩)

theorem predecessors_diagonal (C : BaseClosure W base) (U : InternalU W)
    (D : OrdinalCodes κ M base) (K : NamedKappaComplete κ W U)
    (hK : BelowFiberFamilies D K) (j : OrdIndex κ) (x : InternalUltrapower C U) :
    ultraMem C U x (diagonal C U (D.code j)) ↔
      ∃ i : Set.Iio j.val, x = diagonal C U (D.code (belowIndex j i)) := by
  constructor
  · intro hx
    obtain ⟨f,rfl⟩ := class_representative C U x
    obtain ⟨i,hi⟩ := constant_below_ordinal C U D K hK f j hx
    exact ⟨i,Quotient.sound hi⟩
  · rintro ⟨i,rfl⟩
    exact (diagonal_mem_iff C U _ _).mpr ((D.mem_code_iff _ _).mpr i.property)

def seedClass (C : BaseClosure W base) (U : InternalU W)
    (D : OrdinalCodes κ M base) (admitId : W.GraphOK (fun i x => x = D.code i)) :
    InternalUltrapower C U :=
  classOf C U (ordinalId D admitId)

theorem predecessors_seed (C : BaseClosure W base) (U : InternalU W)
    (D : OrdinalCodes κ M base) (K : NamedKappaComplete κ W U) (hK : BelowFiberFamilies D K)
    (admitId : W.GraphOK (fun i x => x = D.code i)) (restrict : GraphRestriction W)
    (normal : NormalOrdinalGraphs D U admitId) (i₀ : OrdIndex κ)
    (nonprincipal : ∀ i, ¬U.Large (fun j => j = i))
    (x : InternalUltrapower C U) :
    ultraMem C U x (seedClass C U D admitId) ↔
      ∃ i : OrdIndex κ, x = diagonal C U (D.code i) := by
  constructor
  · intro hx
    obtain ⟨f,rfl⟩ := class_representative C U x
    obtain ⟨i,hi⟩ := regressive_constancy C U D admitId restrict normal i₀ f hx
    exact ⟨i,Quotient.sound hi⟩
  · rintro ⟨i,rfl⟩
    exact tails_from_named_completeness C U D K hK admitId nonprincipal i

theorem seed_mem_diagonal_endpoint (C : BaseClosure W base) (U : InternalU W)
    (D : OrdinalCodes κ M base) (admitId : W.GraphOK (fun i x => x = D.code i)) :
    ultraMem C U (seedClass C U D admitId) (diagonal C U D.endpoint) :=
  U.upwards W.wholeOK (C.relatedOK (ordinalId D admitId) (IFun.constant W D.endpoint))
    (fun i _ => D.mem_endpoint i) U.whole

end KaragilaYuan.InternalLos

namespace KaragilaYuan.InternalLos
open Cardinal Ordinal Set
open scoped Classical
universe u v w

variable {κ : Cardinal.{u}} {M : Type v} {base : M → M → Prop}
variable {W : InternalData (OrdIndex κ) M}

/-- The genuine ZFSet-valued collapse of the internal quotient. -/
structure OrdinalCollapse (C : BaseClosure W base) (U : InternalU W) where
  map : InternalUltrapower C U → ZFSet.{u}
  injective : Function.Injective map
  mem_iff : ∀ x y, map x ∈ map y ↔ ultraMem C U x y
  transitive : ∀ y z, z ∈ map y → ∃ x, map x = z

theorem exists_ordinalCollapse_of_lift
    (C : BaseClosure W base) (U : InternalU W)
    {N : Ambient.Target.{u}} (J : LiftCoding W base N) (derived : J.Derived U)
    (uc : UChoice U) (a₀ : M) (hExt : Ambient.Extensional base) :
    Nonempty (OrdinalCollapse C U) := by
  obtain ⟨collapse,hc,hm,ht⟩ := ultrapower_transitive_collapse C U J derived uc a₀ hExt
  let f := Ambient.toZFSet ∘ collapse
  refine ⟨⟨f,Ambient.toZFSet_injective.comp hc,?_ ,?_⟩⟩
  · intro x y
    exact (Ambient.mem_toZFSet_iff _ _).trans (hm x y).symm
  · intro y z hz
    obtain ⟨a,rfl⟩ := Ambient.toZFSet_surjective z
    obtain ⟨x,hx⟩ := ht y a ((Ambient.mem_toZFSet_iff _ _).mp hz)
    exact ⟨x,congrArg Ambient.toZFSet hx⟩

theorem collapse_diagonal_lt (C : BaseClosure W base) (U : InternalU W)
    (D : OrdinalCodes κ M base) (K : NamedKappaComplete κ W U) (hK : BelowFiberFamilies D K)
    (F : OrdinalCollapse C U) (j : OrdIndex κ) :
    F.map (diagonal C U (D.code j)) = j.val.toZFSet := by
  refine wellFounded_lt.induction
    (C := fun j : OrdIndex κ => F.map (diagonal C U (D.code j)) = j.val.toZFSet) j ?_
  intro j ih
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx⟩ := F.transitive _ _ hz
    have hxmem := (F.mem_iff x (diagonal C U (D.code j))).mp (hx.symm ▸ hz)
    obtain ⟨i,he⟩ := (predecessors_diagonal C U D K hK j x).mp hxmem
    have hval : F.map (diagonal C U (D.code (belowIndex j i))) = i.val.toZFSet :=
      ih (belowIndex j i) i.property
    rw [he,hval] at hx
    exact Ordinal.mem_toZFSet_iff.mpr ⟨i.val,i.property,hx⟩
  · intro hz
    obtain ⟨i,hi,he⟩ := Ordinal.mem_toZFSet_iff.mp hz
    let a : Set.Iio j.val := ⟨i,hi⟩
    have htail := (predecessors_diagonal C U D K hK j
      (diagonal C U (D.code (belowIndex j a)))).mpr ⟨a,rfl⟩
    have hval : F.map (diagonal C U (D.code (belowIndex j a))) = i.toZFSet :=
      ih (belowIndex j a) hi
    have hmem := (F.mem_iff (diagonal C U (D.code (belowIndex j a))) _).mpr htail
    rwa [hval,he] at hmem

theorem collapse_seed_eq (C : BaseClosure W base) (U : InternalU W)
    (D : OrdinalCodes κ M base) (K : NamedKappaComplete κ W U) (hK : BelowFiberFamilies D K)
    (admitId : W.GraphOK (fun i x => x = D.code i)) (restrict : GraphRestriction W)
    (normal : NormalOrdinalGraphs D U admitId) (i₀ : OrdIndex κ)
    (nonprincipal : ∀ i, ¬U.Large (fun j => j = i))
    (F : OrdinalCollapse C U) :
    F.map (seedClass C U D admitId) = κ.ord.toZFSet := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx⟩ := F.transitive _ _ hz
    have hm := (F.mem_iff x (seedClass C U D admitId)).mp (hx.symm ▸ hz)
    obtain ⟨i,hi⟩ := (predecessors_seed C U D K hK admitId restrict normal i₀ nonprincipal x).mp hm
    rw [hi,collapse_diagonal_lt C U D K hK F i] at hx
    exact Ordinal.mem_toZFSet_iff.mpr ⟨i.val,i.property,hx⟩
  · intro hz
    obtain ⟨i,hi,he⟩ := Ordinal.mem_toZFSet_iff.mp hz
    let a : OrdIndex κ := ⟨i,hi⟩
    have hm := (F.mem_iff (diagonal C U (D.code a)) (seedClass C U D admitId)).mpr
      ((predecessors_seed C U D K hK admitId restrict normal i₀ nonprincipal _).mpr ⟨a,rfl⟩)
    have hval : F.map (diagonal C U (D.code a)) = i.toZFSet :=
      collapse_diagonal_lt C U D K hK F a
    rwa [hval,he] at hm


def transitiveOneFormula : Formula 1 :=
  Formula.all ((Formula.mem 0 1).imp (Formula.all ((Formula.mem 0 1).imp (Formula.mem 0 2))))

def vonNeumannOneFormula : Formula 1 :=
  transitiveOneFormula.and
    (Formula.all ((Formula.mem 0 1).imp (transitiveOneFormula.rename (fun _ => 0))))

theorem realize_transitiveOne {A : Type*} (R : A → A → Prop) (a : A) :
    realize R transitiveOneFormula (fun _ => a) ↔ ∀ y z, R y a → R z y → R z a := by
  simp only [transitiveOneFormula,realize_all,realize_imp,realize]
  change (∀ y, R y a → ∀ z, R z y → R z a) ↔ _
  exact ⟨fun h y z hy hz => h y hy z hz,fun h y hy z hz => h y z hy hz⟩

theorem realize_vonNeumannOne {A : Type*} (R : A → A → Prop) (a : A) :
    realize R vonNeumannOneFormula (fun _ => a) ↔
      (∀ y z, R y a → R z y → R z a) ∧
      (∀ x y z, R x a → R y x → R z y → R z x) := by
  simp only [vonNeumannOneFormula,realize,realize_all,realize_imp,realize_rename]
  change (realize R transitiveOneFormula (fun _ => a) ∧
    ∀ x, R x a → realize R transitiveOneFormula (fun _ => x)) ↔ _
  simp only [realize_transitiveOne]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,fun x y z hx => h₂ x hx y z⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,fun x hx y z => h₂ x y z hx⟩

theorem OrdinalCodes.endpoint_satisfies (D : OrdinalCodes κ M base) :
    realize base vonNeumannOneFormula (fun _ => D.endpoint) := by
  have ho : (D.value D.endpoint).IsOrdinal := by
    rw [D.endpoint_value]
    exact ZFSet.isOrdinal_toZFSet _
  refine (realize_vonNeumannOne base D.endpoint).mpr ⟨?_,?_⟩
  · intro y z hy hz
    exact (D.mem_value _ _).mpr
      (ho.isTransitive.mem_trans ((D.mem_value _ _).mp hz) ((D.mem_value _ _).mp hy))
  · intro x y z hx hy hz
    exact (D.mem_value _ _).mpr
      (ho.mem_trans' ((D.mem_value _ _).mp hz) ((D.mem_value _ _).mp hy) ((D.mem_value _ _).mp hx))

theorem isOrdinal_in_transitive_target {T : Set ZFSet.{u}}
    (hT : ∀ {x y}, y ∈ T → x ∈ y → x ∈ T) (a : T)
    (h : realize (fun x y : T => x.val ∈ y.val) vonNeumannOneFormula (fun _ => a)) :
    a.val.IsOrdinal := by
  obtain ⟨h₁,h₂⟩ := (realize_vonNeumannOne _ a).mp h
  constructor
  · intro y hy z hz
    exact h₁ ⟨y,hT a.property hy⟩ ⟨z,hT (hT a.property hy) hz⟩ hy hz
  · intro z y x hzy hyx hxa
    have hxT := hT a.property hxa
    have hyT := hT hxT hyx
    exact h₂ ⟨x,hxT⟩ ⟨y,hyT⟩ ⟨z,hT hyT hzy⟩ hxa hyx hzy

/-- The collapse's diagonal has an elementary transitive ZFSet target,
fixes every ordinal below κ, and moves κ strictly upwards, with the
identity class collapsing to the original κ. -/
theorem elementary_ultrapower_with_critical (C : BaseClosure W base) (U : InternalU W)
    {N : Ambient.Target.{u}} (J : LiftCoding W base N) (derived : J.Derived U)
    (uc : UChoice U) (a₀ : M) (hExt : Ambient.Extensional base)
    (D : OrdinalCodes κ M base) (K : NamedKappaComplete κ W U) (hK : BelowFiberFamilies D K)
    (admitId : W.GraphOK (fun i x => x = D.code i)) (restrict : GraphRestriction W)
    (normal : NormalOrdinalGraphs D U admitId) (i₀ : OrdIndex κ)
    (nonprincipal : ∀ i, ¬U.Large (fun j => j = i)) :
    ∃ T : Set ZFSet.{u}, (∀ {x y}, y ∈ T → x ∈ y → x ∈ T) ∧
      ∃ e : M → T,
        (∀ {n} (φ : Formula n) (env : Fin n → M),
          realize (fun a b : T => a.val ∈ b.val) φ (fun i => e (env i)) ↔ realize base φ env) ∧
        (∀ i : OrdIndex κ, (e (D.code i)).val = i.val.toZFSet) ∧
        (e D.endpoint).val.IsOrdinal ∧ κ.ord.toZFSet ∈ (e D.endpoint).val := by
  obtain ⟨F⟩ := exists_ordinalCollapse_of_lift C U J derived uc a₀ hExt
  let T := Set.range F.map
  let lift (x : InternalUltrapower C U) : T := ⟨F.map x,x,rfl⟩
  have hbij : Function.Bijective lift := by
    constructor
    · intro a b h
      exact F.injective (congrArg Subtype.val h)
    · rintro ⟨y,x,rfl⟩
      exact ⟨x,rfl⟩
  have hmem (x y : InternalUltrapower C U) : (lift x).val ∈ (lift y).val ↔ ultraMem C U x y :=
    F.mem_iff x y
  let e (x : M) := lift (diagonal C U x)
  have hT : ∀ {x y}, y ∈ T → x ∈ y → x ∈ T := by
    rintro z _ ⟨x,rfl⟩ hz
    exact F.transitive x z hz
  have hElem {n : Nat} (φ : Formula n) (env : Fin n → M) :
      realize (fun a b : T => a.val ∈ b.val) φ (fun i => e (env i)) ↔ realize base φ env :=
    (realize_of_bijective_mem_map lift hbij hmem φ _).trans
      (diagonal_elementary C U uc a₀ φ env)
  refine ⟨T,hT,e,hElem,collapse_diagonal_lt C U D K hK F,?_,?_⟩
  · apply isOrdinal_in_transitive_target hT (e D.endpoint)
    exact (hElem vonNeumannOneFormula (fun _ => D.endpoint)).mpr (D.endpoint_satisfies)
  · have h := (F.mem_iff _ _).mpr (seed_mem_diagonal_endpoint C U D admitId)
    rwa [collapse_seed_eq C U D K hK admitId restrict normal i₀ nonprincipal F] at h

#print axioms KaragilaYuan.InternalLos.collapse_diagonal_lt
#print axioms KaragilaYuan.InternalLos.collapse_seed_eq
#print axioms KaragilaYuan.InternalLos.elementary_ultrapower_with_critical

end KaragilaYuan.InternalLos

