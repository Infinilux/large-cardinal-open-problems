import LocalHomogeneity

namespace TraceIdeal
open IdealHierarchy
open TraceQuotient

theorem eqFin_eqU {B : Type} {U : FreeUltrafilter} {x y : Seq B}
    (h : Eventually (fun n => x n = y n)) : EqU U x y := U.cofinite h

theorem eqFin_leFin {B : Type} (A : BoolAlgebra B) {x y : Seq B}
    (h : Eventually (fun n => x n = y n)) : LeFin A x y :=
  eventually_mono h (fun n hn => by rw [hn]; exact A.refl _)

theorem eqFin_symm {B : Type} {x y : Seq B}
    (h : Eventually (fun n => x n = y n)) : Eventually (fun n => y n = x n) :=
  eventually_mono h (fun _ h => h.symm)

variable (e : Nat → Chromatic.Branch) (hd : DenseDictionary e) (he : Chromatic.Injective e)

def baseAlgebra : BoolAlgebra (LocalQuot e []) :=
  localBoolAlgebra e [] (fun t n => by
    obtain ⟨i,hi,h⟩ := hd t n
    exact ⟨i,hi,extends_traceIdeal.mpr h⟩)

noncomputable def globalRep (q : LocalQuot e []) : Seq (LocalQuot e []) :=
  Classical.choose (Quotient.exists_rep ((global_reduced_product_iso e hd he).toFun q))

theorem rep_spec (q : LocalQuot e []) :
    homClass (globalRep e hd he q) = (global_reduced_product_iso e hd he).toFun q :=
  Classical.choose_spec (Quotient.exists_rep ((global_reduced_product_iso e hd he).toFun q))

noncomputable def fromSeq (x : Seq (LocalQuot e [])) : LocalQuot e [] :=
  (global_reduced_product_iso e hd he).invFun (homClass x)

theorem rep_fromSeq (x : Seq (LocalQuot e [])) :
    Eventually (fun n => globalRep e hd he (fromSeq e hd he x) n = x n) := by
  have hh : homClass (globalRep e hd he (fromSeq e hd he x)) = homClass x := by
    rw [rep_spec]
    exact (global_reduced_product_iso e hd he).right_inv (homClass x)
  exact Quotient.exact hh

theorem rep_order (x y : LocalQuot e []) :
    localLe e [] x y ↔ LeFin (baseAlgebra e hd) (globalRep e hd he x) (globalRep e hd he y) := by
  have h := (global_reduced_product_iso e hd he).order_iff x y
  rw [← rep_spec e hd he x,← rep_spec e hd he y] at h
  exact h

noncomputable def sectionRep (X : Points) : Seq (LocalQuot e []) :=
  fun n => (localHomogeneity e [n] hd he).toFun (localClass e [n] X)

theorem rep_section (X : Points) :
    Eventually (fun n => globalRep e hd he (localClass e [] X) n = sectionRep e hd he X n) := by
  have hh : homClass (globalRep e hd he (localClass e [] X)) = homClass (sectionRep e hd he X) := by
    rw [rep_spec]
    rfl
  exact Quotient.exact hh

theorem section_support (X : Points) (n : Nat) :
    Support (baseAlgebra e hd) (sectionRep e hd he X) n ↔ LaverPositive e X [n] := by
  have hzero := localHome_zero e [n] hd he
  let iso := localHomogeneity e [n] hd he
  change iso.toFun (localClass e [n] X) ≠ localZero e [] ↔ LaverPositive e X [n]
  rw [← hzero]
  exact ⟨fun h => local_nonzero_iff.mp (fun hh => h (congrArg iso.toFun hh)),
    fun h hh => local_nonzero_iff.mpr h (by
      have h' := congrArg iso.invFun hh
      change iso.invFun (iso.toFun (localClass e [n] X)) =
        iso.invFun (iso.toFun (localZero e [n])) at h'
      simpa only [iso.left_inv] using h')⟩

-- The condition for belonging to the quotient is exactly that the
-- original projection (positive first-level sections) belongs to U.
def TraceInduced (U : FreeUltrafilter) (q : LocalQuot e []) : Prop :=
  Positive (baseAlgebra e hd) U (globalRep e hd he q)

theorem traceInduced_support (U : FreeUltrafilter) (X : Points) :
    TraceInduced e hd he U (localClass e [] X) ↔
      U.large (fun n => LaverPositive e X [n]) := by
  have hEq := eqFin_eqU (U := U) (rep_section e hd he X)
  have h := positive_eqU (baseAlgebra e hd) hEq
  exact h.trans ⟨fun hh => U.mono hh (fun n hn => (section_support e hd he X n).mp hn),
    fun hh => U.mono hh (fun n hn => (section_support e hd he X n).mpr hn)⟩

def TraceConditions (U : FreeUltrafilter) := {q : LocalQuot e [] // TraceInduced e hd he U q}

noncomputable def repCondition {U : FreeUltrafilter} (q : TraceConditions e hd he U) :
    Conditions (baseAlgebra e hd) U :=
  ⟨globalRep e hd he q.val,q.property⟩

noncomputable def fromCondition {U : FreeUltrafilter} (x : Conditions (baseAlgebra e hd) U) :
    TraceConditions e hd he U :=
  ⟨fromSeq e hd he x.val,(positive_eqU (baseAlgebra e hd)
    (eqFin_eqU (rep_fromSeq e hd he x.val))).mpr x.property⟩

theorem rep_fromCondition {U : FreeUltrafilter} (x : Conditions (baseAlgebra e hd) U) :
    Eventually (fun n => (repCondition e hd he (fromCondition e hd he x)).val n = x.val n) :=
  rep_fromSeq e hd he x.val

def TraceLe {U : FreeUltrafilter} (x y : TraceConditions e hd he U) : Prop :=
  localLe e [] x.val y.val

theorem traceLe_iff {U : FreeUltrafilter} (x y : TraceConditions e hd he U) :
    TraceLe e hd he x y ↔
      LeFin (baseAlgebra e hd) (repCondition e hd he x).val (repCondition e hd he y).val :=
  rep_order e hd he x.val y.val

def TraceCompatible {U : FreeUltrafilter} (x y : TraceConditions e hd he U) : Prop :=
  ∃ z : TraceConditions e hd he U, TraceLe e hd he z x ∧ TraceLe e hd he z y

theorem traceCompatible_iff {U : FreeUltrafilter} (x y : TraceConditions e hd he U) :
    TraceCompatible e hd he x y ↔ Compatible (baseAlgebra e hd) U
      (repCondition e hd he x).val (repCondition e hd he y).val := by
  constructor
  · rintro ⟨z,hzx,hzy⟩
    exact ⟨(repCondition e hd he z).val,(repCondition e hd he z).property,
      (traceLe_iff e hd he z x).mp hzx,(traceLe_iff e hd he z y).mp hzy⟩
  · rintro ⟨z,hz,hzx,hzy⟩
    let q := fromCondition e hd he ⟨z,hz⟩
    have heq := eqFin_leFin (baseAlgebra e hd) (rep_fromCondition e hd he ⟨z,hz⟩)
    exact ⟨q,(traceLe_iff e hd he q x).mpr (leFin_trans _ heq hzx),
      (traceLe_iff e hd he q y).mpr (leFin_trans _ heq hzy)⟩

def TraceSepLe {U : FreeUltrafilter} (x y : TraceConditions e hd he U) : Prop :=
  ∀ z : TraceConditions e hd he U, TraceLe e hd he z x → TraceCompatible e hd he z y

theorem traceSep_iff {U : FreeUltrafilter} (x y : TraceConditions e hd he U) :
    TraceSepLe e hd he x y ↔ SepLe (baseAlgebra e hd) U
      (repCondition e hd he x).val (repCondition e hd he y).val := by
  constructor
  · intro h z hz hzx
    let q := fromCondition e hd he ⟨z,hz⟩
    have heq := rep_fromCondition e hd he ⟨z,hz⟩
    have hqx := (traceLe_iff e hd he q x).mpr (leFin_trans _ (eqFin_leFin _ heq) hzx)
    obtain ⟨w,hw,hwq,hwy⟩ := (traceCompatible_iff e hd he q y).mp (h q hqx)
    exact ⟨w,hw,leFin_trans _ hwq (eqFin_leFin _ heq),hwy⟩
  · intro h z hzx
    exact (traceCompatible_iff e hd he z y).mpr
      (h _ (repCondition e hd he z).property ((traceLe_iff e hd he z x).mp hzx))

noncomputable def traceToUltra {U : FreeUltrafilter} (x : TraceConditions e hd he U) :
    PositiveUltraProduct (baseAlgebra e hd) U :=
  quotientMap _ U (repCondition e hd he x)

theorem traceToUltra_order {U : FreeUltrafilter} (x y : TraceConditions e hd he U) :
    TraceSepLe e hd he x y ↔ ultraLe (baseAlgebra e hd) U
      (traceToUltra e hd he x).val (traceToUltra e hd he y).val :=
  (traceSep_iff e hd he x y).trans (quotientMap_order _).symm

theorem traceToUltra_eq {U : FreeUltrafilter} (x y : TraceConditions e hd he U) :
    traceToUltra e hd he x = traceToUltra e hd he y ↔
      TraceSepLe e hd he x y ∧ TraceSepLe e hd he y x :=
  (quotientMap_eq _).trans (and_congr (traceSep_iff e hd he x y).symm (traceSep_iff e hd he y x).symm)

theorem traceToUltra_surj {U : FreeUltrafilter} (q : PositiveUltraProduct (baseAlgebra e hd) U) :
    ∃ x, traceToUltra e hd he x = q := by
  obtain ⟨x,hx⟩ := quotientMap_surjective (baseAlgebra e hd) U q
  refine ⟨fromCondition e hd he x,?_⟩
  rw [← hx]
  apply Subtype.ext
  exact Quotient.sound (eqFin_eqU (rep_fromCondition e hd he x))

def traceSepSetoid (U : FreeUltrafilter) : Setoid (TraceConditions e hd he U) where
  r x y := TraceSepLe e hd he x y ∧ TraceSepLe e hd he y x
  iseqv := ⟨fun x => (traceToUltra_eq _ _ _ x x).mp rfl,
    fun {x y} h => (traceToUltra_eq _ _ _ y x).mp ((traceToUltra_eq _ _ _ x y).mpr h).symm,
    fun {x y z} h h' => (traceToUltra_eq _ _ _ x z).mp
      (((traceToUltra_eq _ _ _ x y).mpr h).trans ((traceToUltra_eq _ _ _ y z).mpr h'))⟩

def ActualTraceQuotient (U : FreeUltrafilter) := Quotient (traceSepSetoid e hd he U)

noncomputable def actualToUltra (U : FreeUltrafilter) :
    ActualTraceQuotient e hd he U → PositiveUltraProduct (baseAlgebra e hd) U :=
  Quotient.lift (traceToUltra e hd he) (fun x y h => (traceToUltra_eq e hd he x y).mpr h)

def actualSepOrder (U : FreeUltrafilter) :
    ActualTraceQuotient e hd he U → ActualTraceQuotient e hd he U → Prop :=
  Quotient.lift₂ (TraceSepLe e hd he) (by
    intro x y x' y' hx hy
    have h1 := (traceToUltra_eq e hd he x x').mpr hx
    have h2 := (traceToUltra_eq e hd he y y').mpr hy
    apply propext
    rw [traceToUltra_order e hd he x y,traceToUltra_order e hd he x' y',h1,h2])

theorem actualToUltra_surj (U : FreeUltrafilter) (q : PositiveUltraProduct (baseAlgebra e hd) U) :
    ∃ x, actualToUltra e hd he U x = q := by
  obtain ⟨x,hx⟩ := traceToUltra_surj e hd he q
  exact ⟨Quotient.mk _ x,hx⟩

theorem actualToUltra_inj (U : FreeUltrafilter) :
    ∀ {x y}, actualToUltra e hd he U x = actualToUltra e hd he U y → x = y := by
  intro x y h
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound ((traceToUltra_eq e hd he x y).mp h)

-- Exact quotient of the concrete trace-ideal algebra over the support
-- projection, computed by a bijective order isomorphism to the nonzero
-- homogeneous Boolean ultraproduct.
noncomputable def actual_trace_quotient_iso (U : FreeUltrafilter) :
    PosetIso (ActualTraceQuotient e hd he U) (PositiveUltraProduct (baseAlgebra e hd) U)
      (actualSepOrder e hd he U)
      (fun x y => ultraLe (baseAlgebra e hd) U x.val y.val) where
  toFun := actualToUltra e hd he U
  invFun := fun q => Classical.choose (actualToUltra_surj e hd he U q)
  left_inv := fun _ => actualToUltra_inj e hd he U (Classical.choose_spec (actualToUltra_surj e hd he U _))
  right_inv := fun q => Classical.choose_spec (actualToUltra_surj e hd he U q)
  order_iff := fun x y => by
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    obtain ⟨y,rfl⟩ := Quotient.exists_rep y
    exact traceToUltra_order e hd he x y

#print axioms traceInduced_support
#print axioms actual_trace_quotient_iso
end TraceIdeal
