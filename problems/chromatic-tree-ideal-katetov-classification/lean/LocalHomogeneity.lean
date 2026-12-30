import ConcreteTraceCore

namespace TraceIdeal
open IdealHierarchy
open TraceQuotient

-- Pull a quotient back through an injective reindexing that preserves
-- smallness exactly. Surjectivity follows by pushing forward any subset
-- of the smaller point set.
def pullQuot {e e' : Nat → Chromatic.Branch} {s s' : List Nat} (f : Nat → Nat)
    (h : ∀ X, LaverSmall e' X s' ↔ LaverSmall e (Preimage f X) s) :
    LocalQuot e' s' → LocalQuot e s :=
  Quotient.lift (fun X => localClass e s (Preimage f X))
    (fun X Y hXY => Quotient.sound ((h (SymDiff X Y)).mp hXY))

theorem pullQuot_inj {e e' : Nat → Chromatic.Branch} {s s' : List Nat} (f : Nat → Nat)
    (h : ∀ X, LaverSmall e' X s' ↔ LaverSmall e (Preimage f X) s) :
    ∀ {x y}, pullQuot f h x = pullQuot f h y → x = y := by
  intro x y he
  obtain ⟨X,rfl⟩ := Quotient.exists_rep x
  obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound ((h (SymDiff X Y)).mpr (Quotient.exact he))

theorem pullQuot_surj {e e' : Nat → Chromatic.Branch} {s s' : List Nat} {f : Nat → Nat}
    (hf : Chromatic.Injective f)
    (h : ∀ X, LaverSmall e' X s' ↔ LaverSmall e (Preimage f X) s)
    (q : LocalQuot e s) : ∃ x, pullQuot f h x = q := by
  obtain ⟨X,rfl⟩ := Quotient.exists_rep q
  let Y : Points := fun n => ∃ i, f i = n ∧ X i
  have he : Preimage f Y = X := by
    funext i
    apply propext
    exact ⟨fun h => by obtain ⟨j,hj,hX⟩ := h; have he := hf hj; subst j; exact hX,
      fun hi => ⟨i,rfl,hi⟩⟩
  refine ⟨localClass e' s' Y,?_⟩
  change localClass e s (Preimage f Y) = localClass e s X
  rw [he]

theorem pullQuot_order {e e' : Nat → Chromatic.Branch} {s s' : List Nat} {f : Nat → Nat}
    (h : ∀ X, LaverSmall e' X s' ↔ LaverSmall e (Preimage f X) s) (x y : LocalQuot e' s') :
    localLe e' s' x y ↔ localLe e s (pullQuot f h x) (pullQuot f h y) := by
  obtain ⟨X,rfl⟩ := Quotient.exists_rep x
  obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
  exact h (Diff X Y)

noncomputable def pullQuotIso {e e' : Nat → Chromatic.Branch} {s s' : List Nat}
    {f : Nat → Nat} (hf : Chromatic.Injective f)
    (h : ∀ X, LaverSmall e' X s' ↔ LaverSmall e (Preimage f X) s) :
    PosetIso (LocalQuot e' s') (LocalQuot e s) (localLe e' s') (localLe e s) where
  toFun := pullQuot f h
  invFun := fun q => Classical.choose (pullQuot_surj hf h q)
  left_inv := fun _ => pullQuot_inj f h (Classical.choose_spec (pullQuot_surj hf h _))
  right_inv := fun q => Classical.choose_spec (pullQuot_surj hf h q)
  order_iff := pullQuot_order h

def posetIso_comp {P Q R : Type} {lp : P → P → Prop} {lq : Q → Q → Prop}
    {lr : R → R → Prop} (a : PosetIso P Q lp lq) (b : PosetIso Q R lq lr) :
    PosetIso P R lp lr where
  toFun := fun x => b.toFun (a.toFun x)
  invFun := fun z => a.invFun (b.invFun z)
  left_inv := fun x => by rw [b.left_inv,a.left_inv]
  right_inv := fun z => by rw [a.right_inv,b.right_inv]
  order_iff := fun x y => (a.order_iff x y).trans (b.order_iff _ _)

theorem trace_small_invariance {e e' : Nat → Chromatic.Branch} (τ : DictionaryIso e e')
    (X : Points) : LaverSmall e' X [] ↔ LaverSmall e (Preimage τ.point X) [] :=
  (trace_small_iff_full_small e' X).trans
    ((dictionary_full_invariance (J := FinIdeal) (fun _ h => h) τ X).trans
      (trace_small_iff_full_small e (Preimage τ.point X)).symm)

-- The local trace algebra is isomorphic to the global one:
-- no assumed homogeneity or arbitrary relabeling of child ideals.
noncomputable def localHomogeneity (e : Nat → Chromatic.Branch) (s : List Nat)
    (hd : DenseDictionary e) (he : Chromatic.Injective e) :
    PosetIso (LocalQuot e s) (LocalQuot e []) (localLe e s) (localLe e []) := by
  let e' := coneDict e s hd
  let τ : DictionaryIso e e' := dictionaryBackAndForth he (cone_injective hd he) hd (cone_dense e s hd)
  have henum := Chromatic.increasing_injective (coneEnum_increasing e s hd)
  have hpoint : Chromatic.Injective τ.point := by
    intro i j h
    have hh := congrArg τ.invPoint h
    simpa only [τ.left_inv] using hh
  let a := pullQuotIso henum (local_small_reindex e s hd)
  let b := pullQuotIso hpoint (trace_small_invariance τ)
  exact posetIso_comp a b

theorem localHome_zero (e : Nat → Chromatic.Branch) (s : List Nat)
    (hd : DenseDictionary e) (he : Chromatic.Injective e) :
    (localHomogeneity e s hd he).toFun (localZero e s) = localZero e [] := by
  change localClass e [] (fun _ => False) = localClass e [] (fun _ => False)
  rfl

def HomProductSetoid (B : Type) : Setoid (Nat → B) where
  r x y := TraceQuotient.Eventually (fun n => x n = y n)
  iseqv := ⟨fun _ => ⟨0,fun _ _ => rfl⟩,
    fun h => eventually_mono h (fun _ h => h.symm),
    fun h h' => eventually_mono (eventually_inter h h') (fun _ h => h.1.trans h.2)⟩

def HomProduct (B : Type) := Quotient (HomProductSetoid B)

def homClass {B : Type} (x : Nat → B) : HomProduct B :=
  Quotient.mk _ x

def homLe {B : Type} (A : BoolAlgebra B) : HomProduct B → HomProduct B → Prop :=
  Quotient.lift₂ (fun x y => LeFin A x y) (by
    intro x y x' y' hx hy
    apply propext
    constructor
    · intro h
      exact eventually_mono (eventually_inter (eventually_inter hx hy) h) (fun n hn => by
        change A.le (x' n) (y' n)
        rw [← hn.1.1,← hn.1.2]; exact hn.2)
    · intro h
      exact eventually_mono (eventually_inter (eventually_inter hx hy) h) (fun n hn => by
        change A.le (x n) (y n)
        rw [hn.1.1,hn.1.2]; exact hn.2))

noncomputable def convertProduct {e : Nat → Chromatic.Branch} {s : List Nat}
    (hd : DenseDictionary e) (he : Chromatic.Injective e) :
    ReducedProduct e s → HomProduct (LocalQuot e []) :=
  Quotient.lift (fun X => homClass (fun n => (localHomogeneity e (s++[n]) hd he).toFun (X n)))
    (fun _ _ h => Quotient.sound (eventually_mono h (fun _n hn => congrArg _ hn)))

noncomputable def unconvertProduct {e : Nat → Chromatic.Branch} {s : List Nat}
    (hd : DenseDictionary e) (he : Chromatic.Injective e) :
    HomProduct (LocalQuot e []) → ReducedProduct e s :=
  Quotient.lift (fun X => productClass e s
      (fun n => (localHomogeneity e (s++[n]) hd he).invFun (X n)))
    (fun _ _ h => Quotient.sound (eventually_mono h (fun _n hn => congrArg _ hn)))

-- Explicit homogeneous reduced-product decomposition, source Cor.8.3.
noncomputable def homogeneousProductIso {e : Nat → Chromatic.Branch} (s : List Nat)
    (hd : DenseDictionary e) (he : Chromatic.Injective e) :
    PosetIso (ReducedProduct e s) (HomProduct (LocalQuot e [])) (reducedLe e s)
      (homLe (localBoolAlgebra e [] (fun t n => by
        obtain ⟨i,hi,h⟩ := hd t n
        exact ⟨i,hi,extends_traceIdeal.mpr h⟩))) where
  toFun := convertProduct hd he
  invFun := unconvertProduct hd he
  left_inv := fun q => by
    obtain ⟨X,rfl⟩ := Quotient.exists_rep q
    exact Quotient.sound ⟨0,fun n _ => (localHomogeneity e (s++[n]) hd he).left_inv _⟩
  right_inv := fun q => by
    obtain ⟨X,rfl⟩ := Quotient.exists_rep q
    exact Quotient.sound ⟨0,fun n _ => (localHomogeneity e (s++[n]) hd he).right_inv _⟩
  order_iff := fun x y => by
    obtain ⟨X,rfl⟩ := Quotient.exists_rep x
    obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
    constructor
    · intro h
      exact eventually_mono h (fun n hn => (localHomogeneity e (s++[n]) hd he).order_iff _ _ |>.mp hn)
    · intro h
      exact eventually_mono h (fun n hn => (localHomogeneity e (s++[n]) hd he).order_iff _ _ |>.mpr hn)

noncomputable def global_reduced_product_iso (e : Nat → Chromatic.Branch)
    (hd : DenseDictionary e) (he : Chromatic.Injective e) :
    PosetIso (LocalQuot e []) (HomProduct (LocalQuot e [])) (localLe e [])
      (homLe (localBoolAlgebra e [] (fun t n => by
        obtain ⟨i,hi,h⟩ := hd t n
        exact ⟨i,hi,extends_traceIdeal.mpr h⟩))) :=
  posetIso_comp (local_reduced_product_iso e []) (homogeneousProductIso [] hd he)

#print axioms localHomogeneity
#print axioms global_reduced_product_iso
end TraceIdeal
