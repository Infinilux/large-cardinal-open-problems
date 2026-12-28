import AmorphousProjective
import YesMetaZFC.SetTheory.DependentChoice

/-! Choice-free finite-orbit dynamics for Hu–Mao–Shen Q6.1.
All sequences and cardinal bounds refer to internal model objects. -/
namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate Orbit_d / orbit_m (ω X f a g) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(g,ω,X) ∧
    (∀ e, Formula.satisfies_isEmpty_iff(e) → Formula.satisfies_orderedPairMem_iff(e,a,g)) ∧
    ∀ i j x y, Formula.satisfies_isSuccessor_iff(j,i) →
      Formula.satisfies_orderedPairMem_iff(i,x,g) → Formula.satisfies_orderedPairMem_iff(j,y,g) →
      Formula.satisfies_orderedPairMem_iff(x,y,f)⟫

set_predicate OrbitRange_d / orbitrangem (ω X f a R) in M using Z,I :=
  ⟪∃ g, Orbit_d(ω,X,f,a,g) ∧ Formula.satisfies_isRange_iff(R,g)⟫

theorem orbit_exists {ω X f a : M.Domain} (hw : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f X X) (ha : M.mem a X) :
    ∃ g, Orbit_d Z ω X f a g :=
  ZFC.iterate_l I Z hw hf ha

theorem orbit_unique {ω X f a g h : M.Domain} (hw : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f X X) (hg : Orbit_d Z ω X f a g)
    (hh : Orbit_d Z ω X f a h) : g = h := by
  have agree : ∀ i, M.mem i ω → ∀ x, M.PairMember I i x g → M.PairMember I i x h := by
    apply hw.induction (fun i => ∀ x, M.PairMember I i x g → M.PairMember I i x h)
    · obtainₛ S,hS := ⟪i ∈ ω | ∀ x, ⟨i,x⟩[_] ∈ g → ⟨i,x⟩[_] ∈ h⟫ using I
      exact ⟨S,hS⟩
    · intro e he x hx
      exact (hg.1.1.2 e a x (hg.2.1 e he) hx) ▸ hh.2.1 e he
    · intro i hi ih j hj x hjx
      obtain ⟨y,_,hiy⟩ := hg.1.2.2 i hi
      have hjω := (hg.1.input_mem_of_pairMember hjx)
      obtain ⟨z,_,hjz⟩ := hh.1.2.2 j hjω
      have hxy := hg.2.2 i j y x hj hiy hjx
      have hyz := hh.2.2 i j y z hj (ih y hiy) hjz
      exact (hf.1.2 y z x hyz hxy) ▸ hjz
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hg.1.1.1 hh.1.1.1
  intro i x
  constructor
  · intro hx
    exact agree i (hg.1.input_mem_of_pairMember hx) x hx
  · intro hx
    obtain ⟨y,_,hy⟩ := hg.1.2.2 i (hh.1.input_mem_of_pairMember hx)
    exact (hh.1.1.2 i y x (agree i (hg.1.input_mem_of_pairMember hy) y hy) hx) ▸ hy

theorem orbitRange_exists {ω X f a : M.Domain} (hw : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f X X) (ha : M.mem a X) : ∃ R, OrbitRange_d Z ω X f a R := by
  obtain ⟨g,hg⟩ := orbit_exists Z hw hf ha
  obtain ⟨R,hR⟩ := ZF.exists_range_of_setFunction Z I hg.1.1 hg.1.2.1
  exact ⟨R,g,hg,hR⟩

theorem orbitRange_unique {ω X f a R S : M.Domain} (hw : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f X X)
    (hR : OrbitRange_d Z ω X f a R) (hS : OrbitRange_d Z ω X f a S) : R = S := by
  obtain ⟨g,hg,hr⟩ := hR
  obtain ⟨h,hh,hs⟩ := hS
  have eq := orbit_unique Z hw hf hg hh
  subst h
  exact Z.1.eq_of_same_members R S (fun x => (hr x).trans (hs x).symm)

theorem orbitRange_subset {ω X f a R : M.Domain}
    (hR : OrbitRange_d Z ω X f a R) : M.MemberSubset R X := by
  obtain ⟨g,hg,hR⟩ := hR
  intro x hx
  obtain ⟨i,hix⟩ := (hR x).mp hx
  exact hg.1.output_mem_of_pairMember hix

theorem orbitRange_self {ω X f a R : M.Domain} (hw : M.IsOmega ω)
    (hR : OrbitRange_d Z ω X f a R) : M.mem a R := by
  obtain ⟨g,hg,hR⟩ := hR
  obtain ⟨e,he,_⟩ := hw.1.1
  exact (hR a).mpr ⟨e,hg.2.1 e he⟩

/-- The orbit of the next point is precisely the successor shift of the
original orbit. Both sequences are model-owned. -/
theorem orbit_shift {ω X f a b g h : M.Domain} (hw : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f X X) (hab : M.PairMember I a b f)
    (hg : Orbit_d Z ω X f a g) (hh : Orbit_d Z ω X f b h) :
    ∀ i, M.mem i ω → ∀ j x y, M.SuccessorOf j i →
      M.PairMember I j x g → M.PairMember I i y h → x = y := by
  apply hw.induction (fun i => ∀ j x y, M.SuccessorOf j i →
      M.PairMember I j x g → M.PairMember I i y h → x = y)
  · obtainₛ S,hS := ⟪i ∈ ω | ∀ j x y, Formula.satisfies_isSuccessor_iff(j,i) →
      ⟨j,x⟩[_] ∈ g → ⟨i,y⟩[_] ∈ h → x = y⟫ using I
    exact ⟨S,hS⟩
  · intro e he j x y hj hx hy
    have ha0 := hg.2.1 e he
    have hb0 := hh.2.1 e he
    exact (hf.1.2 a x b (hg.2.2 e j a x hj ha0 hx) hab).trans (hh.1.1.2 e b y hb0 hy)
  · intro i hi ih j hj k x y hk hx hy
    obtain ⟨u,_,hgu⟩ := hg.1.2.2 j (hh.1.input_mem_of_pairMember hy)
    obtain ⟨v,_,hhv⟩ := hh.1.2.2 i hi
    have eq := ih j u v hj hgu hhv
    subst v
    exact hf.1.2 u x y (hg.2.2 j k u x hk hgu hx) (hh.2.2 i j u y hj hhv hy)

theorem orbitRange_shift {ω X f a b R S : M.Domain} (hw : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f X X) (hab : M.PairMember I a b f)
    (hR : OrbitRange_d Z ω X f a R) (hS : OrbitRange_d Z ω X f b S) :
    (∀ x, M.mem x R ↔ M.mem x S ∨ x = a) ∧
      (∀ y, M.mem y S ↔ ∃ x, M.mem x R ∧ M.PairMember I x y f) := by
  obtain ⟨g,hg,hr⟩ := hR
  obtain ⟨h,hh,hs⟩ := hS
  have shift := orbit_shift Z hw hf hab hg hh
  have mk : ∀ i, M.mem i ω → ∀ x, M.PairMember I i x g →
      ∃ j y, M.SuccessorOf j i ∧ M.PairMember I j y g ∧ M.PairMember I i y h ∧ M.PairMember I x y f := by
    intro i hi x hx
    obtain ⟨j,hj,hjω⟩ := hw.1.2 i hi
    obtain ⟨y,_,hjy⟩ := hg.1.2.2 j hjω
    obtain ⟨z,_,hiz⟩ := hh.1.2.2 i hi
    have eq := shift i hi j y z hj hjy hiz
    exact ⟨j,y,hj,hjy,eq.symm ▸ hiz,hg.2.2 i j x y hj hx hjy⟩
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨i,hix⟩ := (hr x).mp hx
      by_cases he : ∀ v, ¬ M.mem v i
      · exact Or.inr (hg.1.1.2 i x a hix (hg.2.1 i he))
      · obtain ⟨v,hv⟩ := Classical.not_forall.mp he |> fun h => h.imp fun v hv => Classical.not_not.mp hv
        obtain ⟨j,hj,hsucc⟩ := hw.exists_predecessor_of_mem_of_nonempty Z (hg.1.input_mem_of_pairMember hix) ⟨v,hv⟩
        obtain ⟨y,_,hjy⟩ := hh.1.2.2 j hj
        exact Or.inl ((hs x).mpr ⟨j,(shift j hj i x y hsucc hix hjy).symm ▸ hjy⟩)
    · rintro (hx|rfl)
      · obtain ⟨i,hix⟩ := (hs x).mp hx
        have hi := hh.1.input_mem_of_pairMember hix
        obtain ⟨j,hj,hjω⟩ := hw.1.2 i hi
        obtain ⟨y,_,hjy⟩ := hg.1.2.2 j hjω
        exact (hr x).mpr ⟨j,(shift i hi j y x hj hjy hix) ▸ hjy⟩
      · obtain ⟨e,he,_⟩ := hw.1.1
        exact (hr x).mpr ⟨e,hg.2.1 e he⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨i,hiy⟩ := (hs y).mp hy
      have hi := hh.1.input_mem_of_pairMember hiy
      obtain ⟨x,_,hix⟩ := hg.1.2.2 i hi
      obtain ⟨j,z,_,_,hiz,hxz⟩ := mk i hi x hix
      exact ⟨x,(hr x).mpr ⟨i,hix⟩,(hh.1.1.2 i z y hiz hiy) ▸ hxz⟩
    · rintro ⟨x,hx,hxy⟩
      obtain ⟨i,hix⟩ := (hr x).mp hx
      obtain ⟨j,z,_,_,hiz,hxz⟩ := mk i (hg.1.input_mem_of_pairMember hix) x hix
      exact (hs y).mpr ⟨i,(hf.1.2 x z y hxz hxy) ▸ hiz⟩

set_predicate MinOrbitBound_d / minorbitbound_m (R n) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(R,n) ∧
    ∀ k ∈ n, ¬ Formula.satisfies_cardinalLessOrEqual_iff(R,k)⟫

set_predicate BadOrbitSize_d / badorbitsize_m (ω X f n) in M using Z,I :=
  ⟪∃ a∈X, ∃ b, Formula.satisfies_orderedPairMem_iff(a,b,f) ∧
    ∃ R S, OrbitRange_d(ω,X,f,a,R) ∧ OrbitRange_d(ω,X,f,b,S) ∧
    a∉S ∧ MinOrbitBound_d(R,n)⟫

theorem min_orbit_bound_exists {ω N R : M.Domain} (hw : M.IsOmega ω)
    (hN : M.mem N ω) (hR : M.CardinalLessOrEqual I R N) :
    ∃ n, (n = N ∨ M.mem n N) ∧ MinOrbitBound_d Z R n := by
  obtain ⟨K,hK,hKω⟩ := hw.1.2 N hN
  have ko := (hw.isOrdinal (ZF.modelsKP Z)).mem hKω
  obtainₛ A,hA := ⟪n ∈ K | Formula.satisfies_cardinalLessOrEqual_iff(R,n)⟫ using I
  obtain ⟨n,hn,hmin⟩ := ko.least_eq_l Z.1 (fun n hn => ((hA n).mp hn).1)
    ⟨N,(hA N).mpr ⟨hK.predecessor_mem,hR⟩⟩
  obtain ⟨hnK,hnR⟩ := (hA n).mp hn
  refine ⟨n,((hK n).mp hnK).elim Or.inr (fun eq => Or.inl (Z.1.eq_of_same_members n N eq)),hnR,?_⟩
  intro k hk hkR
  have hkK := ko.transitive n hnK k hk
  rcases hmin k ((hA k).mpr ⟨hkK,hkR⟩) with eq | hgt
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) n (eq ▸ hk)
  · exact ko.wellOrder.linear.irrefl n hnK (ko.wellOrder.linear.trans n hnK k hkK n hnK hgt hk)

/-- If a self-map is onto, and every forward orbit has a common finite
bound, no point can be outside its own next-point orbit. A maximal finite
size of a bad orbit would grow by one after taking a single predecessor. -/
theorem every_point_in_tail {ω X f N : M.Domain} (hw : M.IsOmega ω)
    (hN : M.mem N ω) (hf : M.IsSetFunctionFromTo I f X X)
    (onto : M.IsSetSurjectiveOnto I f X X)
    (bound : ∀ a R, M.mem a X → OrbitRange_d Z ω X f a R → M.CardinalLessOrEqual I R N) :
    ∀ a b S, M.PairMember I a b f → OrbitRange_d Z ω X f b S → M.mem a S := by
  intro a b S hab hS
  apply Classical.byContradiction
  intro hbad
  obtain ⟨R,hR⟩ := orbitRange_exists Z hw hf (hf.input_mem_of_pairMember hab)
  obtain ⟨n,hn,hmin⟩ := min_orbit_bound_exists Z hw hN (bound a R (hf.input_mem_of_pairMember hab) hR)
  obtain ⟨K,hK,hKω⟩ := hw.1.2 N hN
  have ko := (hw.isOrdinal (ZF.modelsKP Z)).mem hKω
  obtainₛ B,hB := ⟪i ∈ K | BadOrbitSize_d(ω,X,f,i)⟫ using I
  have hnB := (hB n).mpr ⟨(hK n).mpr (hn.elim (fun eq => Or.inr (fun x => eq ▸ Iff.rfl)) Or.inl),
    a,hf.input_mem_of_pairMember hab,b,hab,R,S,hR,hS,hbad,hmin⟩
  have Bfin := ZF.finite_subset_l I Z ⟨K,hKω,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ (fun i hi => ((hB i).mp hi).1)
  obtain ⟨m,hm,hmax⟩ := ZF.finite_max_l I Z hw ko Bfin (fun i hi => ((hB i).mp hi).1) ⟨n,hnB⟩
  obtain ⟨hmK,c,hc,d,hcd,T,V,hT,hV,hcV,hTmin⟩ := (hB m).mp hm
  obtain ⟨w,hwX,hwc⟩ := onto c hc
  obtain ⟨L,hL⟩ := orbitRange_exists Z hw hf hwX
  have shiftWT := orbitRange_shift Z hw hf hwc hL hT
  have shiftCV := orbitRange_shift Z hw hf hcd hT hV
  have hwT : ¬ M.mem w T := fun hx => hcV ((shiftCV.2 c).mpr ⟨w,hx,hwc⟩)
  obtain ⟨k,hk,hLmin⟩ := min_orbit_bound_exists Z hw hN (bound w L hwX hL)
  have hkB := (hB k).mpr ⟨(hK k).mpr (hk.elim (fun eq => Or.inr (fun x => eq ▸ Iff.rfl)) Or.inl),
    w,hwX,c,hwc,L,T,hL,hT,hwT,hLmin⟩
  have hL_m : M.CardinalLessOrEqual I L m := by
    rcases hmax k hkB with hkm | eq
    · obtain ⟨g,hg⟩ := hLmin.1
      obtain ⟨b,hb⟩ := ZF.exists_inclusionInjection Z I ((ko.mem hmK).transitive.memberSubset hkm)
      exact ZF.exists_compositionInjection Z I hg hb
    · exact eq ▸ hLmin.1
  have hmω := hw.transitive (ZF.modelsKP Z) K hKω m hmK
  have hwL := orbitRange_self Z hw hL
  obtain ⟨i,hi⟩ := hL_m
  obtain ⟨j,hj,_⟩ := hi.1.2.2 w hwL
  obtain ⟨l,hl,hsucc⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hmω ⟨j,hj⟩
  have T_erase : ∀ x, M.mem x T ↔ M.mem x L ∧ x ≠ w := by
    intro x
    constructor
    · intro hx
      exact ⟨(shiftWT.1 x).mpr (Or.inl hx),fun eq => hwT (eq ▸ hx)⟩
    · rintro ⟨hx,hnw⟩
      exact ((shiftWT.1 x).mp hx).resolve_right hnw
  exact hTmin.2 l hsucc.predecessor_mem (ZF.delete_bound_l I Z hsucc ⟨i,hi⟩ hwL T_erase)

/-- Any surjection of an internally finite set onto itself is injective,
using the least internal ordinal bound and finite deletion. -/
theorem finite_surjection_injective {ω X f : M.Domain} (hw : M.IsOmega ω)
    (hX : Finite_d I ω X) (hf : M.IsSetFunctionFromTo I f X X)
    (onto : M.IsSetSurjectiveOnto I f X X) : M.IsSetInjective I f := by
  intro a b y ha hb
  apply Classical.byContradiction
  intro hne
  obtain ⟨N,hN,hsize⟩ := hX
  obtain ⟨n,hn,hmin⟩ := min_orbit_bound_exists Z hw hN hsize
  have hnω := hn.elim (fun eq => eq.symm ▸ hN) (fun hn => hw.transitive (ZF.modelsKP Z) N hN n hn)
  have haX := hf.input_mem_of_pairMember ha
  have hbX := hf.input_mem_of_pairMember hb
  obtain ⟨g,hg⟩ := hmin.1
  obtain ⟨j,hj,_⟩ := hg.1.2.2 a haX
  obtain ⟨k,hk,hsucc⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hnω ⟨j,hj⟩
  obtainₛ Y,hY := ⟪x ∈ X | x ≠ a⟫
  have cardY := ZF.delete_bound_l I Z hsucc hmin.1 haX hY
  obtainₛ R,hR,rr := ⟪x ∈ Y ↦ v ∈ X | ⟨x,v⟩[_] ∈ f⟫ using I
  case total => exact fun x hx => (hf.2.2 x ((hY x).mp hx).1).imp (fun _ h => h.2)
  have Ronto : M.IsSetSurjectiveOnto I R Y X := by
    intro v hv
    obtain ⟨x,hx,hxv⟩ := onto v hv
    by_cases eq : x = a
    · subst x
      have ey := hf.1.2 a y v ha hxv
      have hbY := (hY b).mpr ⟨hbX,fun eq => hne eq.symm⟩
      exact ⟨b,hbY,(rr b v).mpr ⟨hbY,ey ▸ hb⟩⟩
    · have hxY := (hY x).mpr ⟨hx,eq⟩
      exact ⟨x,hxY,(rr x v).mpr ⟨hxY,hxv⟩⟩
  exact hmin.2 k hsucc.predecessor_mem
    (ZF.ordinal_image_bound_l I Z ((hw.isOrdinal (ZF.modelsKP Z)).mem hk) cardY hR Ronto)

/-- Uniformly bounded finite forward orbits force a surjective self-map
to be injective without a choice of infinitely many predecessors. -/
theorem bounded_orbits_surjective_injective {ω X f N : M.Domain} (hw : M.IsOmega ω)
    (hN : M.mem N ω) (hf : M.IsSetFunctionFromTo I f X X)
    (onto : M.IsSetSurjectiveOnto I f X X)
    (bound : ∀ a R, M.mem a X → OrbitRange_d Z ω X f a R → M.CardinalLessOrEqual I R N) :
    M.IsSetInjective I f := by
  intro a b y ha hb
  obtain ⟨R,hR⟩ := orbitRange_exists Z hw hf (hf.output_mem_of_pairMember ha)
  have haR := every_point_in_tail Z hw hN hf onto bound a y R ha hR
  have hbR := every_point_in_tail Z hw hN hf onto bound b y R hb hR
  have hRfin : Finite_d I ω R := ⟨N,hN,bound y R (hf.output_mem_of_pairMember ha) hR⟩
  obtain ⟨z,hz,hyz⟩ := hf.2.2 y (hf.output_mem_of_pairMember ha)
  obtain ⟨S,hS⟩ := orbitRange_exists Z hw hf hz
  have hyS := every_point_in_tail Z hw hN hf onto bound y z S hyz hS
  have shift := orbitRange_shift Z hw hf hyz hR hS
  have eq := Z.1.eq_of_same_members R S (fun x => (shift.1 x).trans ⟨fun h => h.elim id (fun eq => eq.symm ▸ hyS),Or.inl⟩)
  subst S
  have img := shift.2
  obtainₛ g,hg,read := ⟪x ∈ R ↦ v ∈ R | ⟨x,v⟩[_] ∈ f⟫ using I
  case total => exact fun x hx => (hf.2.2 x (orbitRange_subset Z hR x hx)).imp (fun _ h => h.2)
  case bound => exact fun x v hx h => (img v).mpr ⟨x,hx,h⟩
  have ontoG : M.IsSetSurjectiveOnto I g R R := fun v hv => by
    obtain ⟨x,hx,hxv⟩ := (img v).mp hv
    exact ⟨x,hx,(read x v).mpr ⟨hx,hxv⟩⟩
  exact finite_surjection_injective Z hw hRfin hg ontoG a b y ((read a y).mpr ⟨haR,ha⟩) ((read b y).mpr ⟨hbR,hb⟩)

set_predicate Complement_d / complement_m (A U V) in M :=
  ⟪∀ x, x ∈ V ↔ x ∈ A ∧ x ∉ U⟫

set_predicate FinitePart_d / finitepart_m (ω A U S) in M using I,Z.1 :=
  ⟪S ⊆ A ∧ Finite_d(ω,S) ∧
    (Formula.satisfies_extensionalEq_iff_eq(S,U) ∨ Complement_d(A,U,S))⟫

theorem complement_ob {P A U V : M.Domain} (hA : Ob_d P A)
    (hU : Ob_d P U) (hV : Complement_d A U V) : Ob_d P V := by
  let φ : UnarySchema 2 := {code := closedₛ complement_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 2 := (⟨fun _ => A,fun _ => A⟩ : Env M 1).push U
  refine ob_closed_l Z P φ ρ (Fin.cases hU (fun _ => hA)) (fun W => ?_)
  have hh : φ.denote ρ W ↔ Complement_d A U W := readₛ complement_sat_l ..
  exact hh.trans ⟨fun h => Z.1.eq_of_same_members W V (fun x => (h x).trans (hV x).symm),fun eq => eq.symm ▸ hV⟩

set_predicate PowersetEq_d / powerseteq_m (A X) in M :=
  ⟪∀ U, U ∈ X ↔ U ⊆ A⟫

theorem powerset_ob {P A X : M.Domain} (hA : Ob_d P A) (hX : M.IsPowerSetOf X A) : Ob_d P X := by
  let φ : UnarySchema 1 := {code := closedₛ powerseteq_m (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => A,fun _ => A⟩
  refine ob_closed_l Z P φ ρ (fun _ => hA) (fun W => ?_)
  have hh : φ.denote ρ W ↔ PowersetEq_d A W := readₛ powerseteq_sat_l ..
  exact hh.trans ⟨fun h => Z.1.eq_of_same_members W X (fun x => (h x).trans (hX x).symm),fun eq => eq.symm ▸ hX⟩

theorem finitePart_exists {ω A U : M.Domain} (ha : Amorphous_d Z ω A) (hU : M.MemberSubset U A) :
    ∃ S, FinitePart_d Z ω A U S := by
  rcases finite_or_cofinite Z ha hU with h | ⟨V,hV,hfin⟩
  · exact ⟨U,hU,h,Or.inl rfl⟩
  · exact ⟨V,fun x hx => ((hV x).mp hx).1,hfin,Or.inr hV⟩

theorem finitePart_unique {ω A U S T : M.Domain} (hw : M.IsOmega ω)
    (ha : Amorphous_d Z ω A) (hU : M.MemberSubset U A)
    (hS : FinitePart_d Z ω A U S) (hT : FinitePart_d Z ω A U T) : S=T := by
  have impossible (B C : M.Domain) (hB : Finite_d I ω B) (hC : Finite_d I ω C)
      (hBA : M.MemberSubset B A) (comp : Complement_d A B C) : False := by
    have hjoin : M.IsUnionOfTwo A B C := fun x => ⟨fun hx => by
      by_cases hxB : M.mem x B
      · exact Or.inl hxB
      · exact Or.inr ((comp x).mpr ⟨hx,hxB⟩),
      fun hx => hx.elim (hBA x) (fun hxC => ((comp x).mp hxC).1)⟩
    exact ha.1 (ZF.finite_union_l I Z hw hB hC hjoin)
  rcases hS.2.2 with eq | h <;> rcases hT.2.2 with eq' | h'
  · exact eq.trans eq'.symm
  · exact (impossible U T (eq ▸ hS.2.1) hT.2.1 hU h').elim
  · exact (impossible U S (eq' ▸ hT.2.1) hS.2.1 hU h).elim
  · exact Z.1.eq_of_same_members S T (fun x => (h x).trans (h' x).symm)

theorem finitePart_ob {ω P A U S : M.Domain} (hA : Ob_d P A)
    (hU : Ob_d P U) (hS : FinitePart_d Z ω A U S) : Ob_d P S := by
  rcases hS.2.2 with eq | comp
  · exact eq.symm ▸ hU
  · exact complement_ob Z hA hU comp

theorem represented_set_ob {ω P A U S : M.Domain} (hA : Ob_d P A)
    (hUsub : M.MemberSubset U A) (hS : FinitePart_d Z ω A U S) (hSo : Ob_d P S) : Ob_d P U := by
  rcases hS.2.2 with eq | comp
  · exact eq ▸ hSo
  · apply complement_ob Z hA hSo
    intro x
    constructor
    · intro hx
      exact ⟨hUsub x hx,fun hxS => ((comp x).mp hxS).2 hx⟩
    · rintro ⟨hx,hxS⟩
      exact Classical.byContradiction (fun hxU => hxS ((comp x).mpr ⟨hx,hxU⟩))

theorem orbit_ob {ω P X f a g : M.Domain} (hw : M.IsOmega ω)
    (hωo : Ob_d P ω) (hXo : Ob_d P X) (hfo : Ob_d P f) (hao : Ob_d P a)
    (hf : M.IsSetFunctionFromTo I f X X) (hg : Orbit_d Z ω X f a g) : Ob_d P g := by
  let φ : UnarySchema 4 := {code := closedₛ orbit_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ := (((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push X).push f).push a
  refine ob_closed_l Z P φ ρ (Fin.cases hao (Fin.cases hfo (Fin.cases hXo (fun _ => hωo)))) (fun H => ?_)
  have hh : φ.denote ρ H ↔ Orbit_d Z ω X f a H := readₛ orbit_sat_l Z Z.1 ..
  exact hh.trans ⟨fun h => orbit_unique Z hw hf h hg,fun eq => eq.symm ▸ hg⟩

/-- Every finite part of every forward iterate of a represented point
lies inside the same finite closure of the input finite part. This uses
only ordinal-definability from (fixed parameters, input enumeration). -/
theorem orbit_finite_parts_in_closure {ω A P X f U S C R : M.Domain}
    (hw : M.IsOmega ω) (_ha : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hfo : Ob_d P f) (hX : M.IsPowerSetOf X A)
    (hf : M.IsSetFunctionFromTo I f X X) (hU : M.mem U X)
    (hS : FinitePart_d Z ω A U S) (hC : Closure_d Z ω A P S C)
    (hR : OrbitRange_d Z ω X f U R) :
    ∀ V W, M.mem V R → FinitePart_d Z ω A V W → M.MemberSubset W C := by
  obtain ⟨n,s,hn,hs⟩ := finite_enum Z hw hS.2.1
  obtain ⟨p,hp⟩ := I.total P s
  obtain ⟨hPo,hso⟩ := ob_pair_components_l Z p (ob_parameter_l Z p) hp
  have hAop := ob_trans_l Z hPo hAo
  have hfop := ob_trans_l Z hPo hfo
  have hSrange : M.IsRangeOf I S s := fun x => ⟨fun hx => by
    obtain ⟨i,_,hix⟩ := hs.2 x hx
    exact ⟨i,hix⟩,
    fun ⟨i,hix⟩ => hs.1.1.output_mem_of_pairMember hix⟩
  have hSo := ob_range Z hso hSrange
  have hUo := represented_set_ob Z hAop ((hX U).mp hU) hS hSo
  have hωo := ob_ordinal_l Z p (hw.isOrdinal (ZF.modelsKP Z))
  obtain ⟨g,hg,hR⟩ := hR
  have hgo := orbit_ob Z hw hωo (powerset_ob Z hAop hX) hfop hUo hf hg
  intro V W hV hW x hx
  obtain ⟨i,hix⟩ := (hR V).mp hV
  have hio := ob_ordinal_l Z p ((hw.isOrdinal (ZF.modelsKP Z)).mem (hg.1.input_mem_of_pairMember hix))
  have hVo := ob_value Z hgo hio hg.1.1 hix
  have hWo := finitePart_ob Z hAop hVo hW
  exact (hC x).mpr ((alg_enum_iff Z hw hn hs hp).mpr ⟨W,hW.1,hW.2.1,hWo,hx⟩)

set_predicate LabelImage_d / labelimage_m (q W E) in M using I :=
  ⟪∀ b, b ∈ E ↔ ∃ x ∈ W, Formula.satisfies_orderedPairMem_iff(x,b,q)⟫

set_predicate OutputEncoding_d / outputencoding_m (ω A q zero one V p) in M using Z,I :=
  ⟪∃ W E i, FinitePart_d(ω,A,V,W) ∧ LabelImage_d(q,W,E) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(i,zero) ∧ Finite_d(ω,V)) ∨
      (Formula.satisfies_extensionalEq_iff_eq(i,one) ∧ ¬ Finite_d(ω,V))) ∧
    kpair_sat_l(p,i,E)⟫

/-- Each output is encoded by one finite/cofinite flag and the subset
of a common finite label set occupied by its finite part. If every
output respects the label fibres, then this is an actual injection of
the orbit range into a fixed finite code space. -/
theorem orbit_range_injects_label_code {ω A P X f U S C R B q K Q Y zero one : M.Domain}
    (hw : M.IsOmega ω) (ha : Amorphous_d Z ω A)
    (hAo : Ob_d P A) (hfo : Ob_d P f) (hX : M.IsPowerSetOf X A)
    (hf : M.IsSetFunctionFromTo I f X X) (hU : M.mem U X)
    (hS : FinitePart_d Z ω A U S) (hC : Closure_d Z ω A P S C)
    (hR : OrbitRange_d Z ω X f U R) (hq : M.IsSetFunctionFromTo I q C B)
    (hzero : M.mem zero K) (hone : M.mem one K) (hne : zero ≠ one)
    (hQ : M.IsPowerSetOf Q B) (hY : M.IsCartesianProduct I Y K Q)
    (invariant : ∀ V, M.mem V R → ∀ W, FinitePart_d Z ω A V W →
      ∀ x y b, M.PairMember I x b q → M.PairMember I y b q → (M.mem x W ↔ M.mem y W)) :
    M.CardinalLessOrEqual I R Y := by
  have support : ∀ V W, M.mem V R → FinitePart_d Z ω A V W → M.MemberSubset W C :=
    orbit_finite_parts_in_closure Z hw ha hAo hfo hX hf hU hS hC hR
  have subV : ∀ V, M.mem V R → M.MemberSubset V A :=
    fun V hV => (hX V).mp (orbitRange_subset Z hR V hV)
  obtainₛ g,hg,reads := ⟪V ∈ R ↦ p ∈ Y | OutputEncoding_d(ω,A,q,zero,one,V,p)⟫ using I
  case total =>
    intro V hV
    obtain ⟨W,hW⟩ := finitePart_exists Z ha (subV V hV)
    obtainₛ E,hE := ⟪b ∈ B | ∃ x ∈ W, ⟨x,b⟩[_] ∈ q⟫ using I
    have image : LabelImage_d Z q W E := fun b => (hE b).trans
      ⟨And.right,fun h => ⟨h.elim fun x hx => hq.output_mem_of_pairMember hx.2,h⟩⟩
    by_cases hfin : Finite_d I ω V
    · obtain ⟨p,hp⟩ := I.total zero E
      exact ⟨p,W,E,zero,hW,image,Or.inl ⟨rfl,hfin⟩,hp⟩
    · obtain ⟨p,hp⟩ := I.total one E
      exact ⟨p,W,E,one,hW,image,Or.inr ⟨rfl,hfin⟩,hp⟩
  case unique =>
    intro V hV p p' hp hp'
    obtain ⟨W,E,i,hW,hE,hi,hp⟩ := hp
    obtain ⟨W',E',j,hW',hE',hj,hp'⟩ := hp'
    have wEq := finitePart_unique Z hw ha (subV V hV) hW hW'
    subst W'
    have eEq := Z.1.eq_of_same_members E E' (fun b => (hE b).trans (hE' b).symm)
    subst E'
    have ij : i = j := by
      rcases hi with ⟨hi,hf⟩ | ⟨hi,hf⟩ <;> rcases hj with ⟨hj,hf'⟩ | ⟨hj,hf'⟩
      · exact hi.trans hj.symm
      · exact (hf' hf).elim
      · exact (hf hf').elim
      · exact hi.trans hj.symm
    subst j
    exact I.unique hp hp'
  case bound =>
    intro V p hV hp
    obtain ⟨W,E,i,hW,hE,hi,hp⟩ := hp
    have hiK : M.mem i K := hi.elim (fun h => h.1.symm ▸ hzero) (fun h => h.1.symm ▸ hone)
    have hEB : M.MemberSubset E B := fun b hb => ((hE b).mp hb).elim fun x hx => hq.output_mem_of_pairMember hx.2
    exact (hY p).mpr ⟨i,hiK,E,(hQ E).mpr hEB,hp⟩
  refine ⟨g,hg,?_⟩
  intro V V' p hVp hV'p
  obtain ⟨hV,W,E,i,hW,hE,hi,hcode⟩ := (reads V p).mp hVp
  obtain ⟨hV',W',E',j,hW',hE',hj,hcode'⟩ := (reads V' p).mp hV'p
  obtain ⟨rfl,rfl⟩ := I.injective hcode hcode'
  have inc (V₁ V₂ W₁ W₂ : M.Domain) (hv₁ : M.mem V₁ R) (hv₂ : M.mem V₂ R)
      (hw₁ : FinitePart_d Z ω A V₁ W₁) (hw₂ : FinitePart_d Z ω A V₂ W₂)
      (he₁ : LabelImage_d Z q W₁ E) (he₂ : LabelImage_d Z q W₂ E) :
      M.MemberSubset W₁ W₂ := by
    intro x hx
    obtain ⟨b,hb,hxb⟩ := hq.2.2 x (support V₁ W₁ hv₁ hw₁ x hx)
    obtain ⟨y,hy,hyb⟩ := (he₂ b).mp ((he₁ b).mpr ⟨x,hx,hxb⟩)
    exact (invariant V₂ hv₂ W₂ hw₂ x y b hxb hyb).mpr hy
  have wEq := Z.1.eq_of_same_members W W' (fun x => ⟨inc V V' W W' hV hV' hW hW' hE hE' x,
    inc V' V W' W hV' hV hW' hW hE' hE x⟩)
  subst W'
  rcases hi with ⟨hi,hfin⟩ | ⟨hi,hfin⟩ <;> rcases hj with ⟨hj,hfin'⟩ | ⟨hj,hfin'⟩
  · have eq₁ := finitePart_unique Z hw ha (subV V hV) hW ⟨subV V hV,hfin,Or.inl rfl⟩
    have eq₂ := finitePart_unique Z hw ha (subV V' hV') hW' ⟨subV V' hV',hfin',Or.inl rfl⟩
    exact eq₁.symm.trans eq₂
  · exact (hne (hi.symm.trans hj)).elim
  · exact (hne (hj.symm.trans hi)).elim
  · have comp₁ := hW.2.2.resolve_left (fun eq => hfin (eq ▸ hW.2.1))
    have comp₂ := hW'.2.2.resolve_left (fun eq => hfin' (eq ▸ hW'.2.1))
    apply Z.1.eq_of_same_members V V'
    intro x
    constructor
    · intro hx
      apply Classical.byContradiction
      intro hx'
      exact ((comp₁ x).mp ((comp₂ x).mpr ⟨subV V hV x hx,hx'⟩)).2 hx
    · intro hx'
      apply Classical.byContradiction
      intro hx
      exact ((comp₂ x).mp ((comp₁ x).mpr ⟨subV V' hV' x hx',hx⟩)).2 hx'

/-- Final bridge: a finite label set common to every input gives the
uniform finite bound required by the independent dynamics theorem. -/
theorem surjective_injective_from_orbit_labels {ω A P X f B : M.Domain}
    (hw : M.IsOmega ω) (ha : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hfo : Ob_d P f) (hX : M.IsPowerSetOf X A)
    (hf : M.IsSetFunctionFromTo I f X X) (onto : M.IsSetSurjectiveOnto I f X X)
    (hB : Finite_d I ω B)
    (labels : ∀ U R S C, M.mem U X → OrbitRange_d Z ω X f U R →
      FinitePart_d Z ω A U S → Closure_d Z ω A P S C →
      ∃ q, M.IsSetFunctionFromTo I q C B ∧
        ∀ V, M.mem V R → ∀ W, FinitePart_d Z ω A V W →
          ∀ x y b, M.PairMember I x b q → M.PairMember I y b q → (M.mem x W ↔ M.mem y W)) :
    M.IsSetInjective I f := by
  obtainₛ zero,hzero := ⟪∅[M]⟫
  obtainₛ one,hone := ⟪{zero}⟫
  have hne : zero ≠ one := fun eq => hzero zero (eq.symm ▸ (hone zero).mpr rfl)
  obtainₛ K,hK := ⟪one ∪ {one}⟫
  have finOne := ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw hzero)
    (fun x => (hone x).trans (or_iff_right (hzero x)).symm)
  have finK := ZF.finite_insert_l I Z hw finOne hK
  have zeroK := (hK zero).mpr (Or.inl ((hone zero).mpr rfl))
  have oneK := (hK one).mpr (Or.inr rfl)
  obtainₛ Q,hQ := ⟪𝒫(B)⟫
  have finQ := ZF.finite_power_l Z I hw hB hQ
  obtainₛ Y,hY := ⟪K × Q⟫ using I
  obtain ⟨N,hN,hcardY⟩ := ZF.finite_product_l I Z hw finK finQ hY
  apply bounded_orbits_surjective_injective Z hw hN hf onto
  intro U R hU hR
  obtain ⟨S,hS⟩ := finitePart_exists Z ha ((hX U).mp hU)
  obtain ⟨C,hC,_,_⟩ := closure_exists Z hw ha hS.2.1
  obtain ⟨q,hq,inv⟩ := labels U R S C hU hR hS hC
  obtain ⟨g,hg⟩ := orbit_range_injects_label_code Z hw ha hAo hfo hX hf hU hS hC hR hq zeroK oneK hne hQ hY inv
  obtain ⟨j,hj⟩ := hcardY
  exact ZF.exists_compositionInjection Z I hg hj

end HuMaoShen

#print axioms HuMaoShen.orbit_unique
#print axioms HuMaoShen.orbitRange_shift
#print axioms HuMaoShen.every_point_in_tail
#print axioms HuMaoShen.bounded_orbits_surjective_injective

#print axioms HuMaoShen.orbit_finite_parts_in_closure

#print axioms HuMaoShen.orbit_range_injects_label_code
#print axioms HuMaoShen.surjective_injective_from_orbit_labels
