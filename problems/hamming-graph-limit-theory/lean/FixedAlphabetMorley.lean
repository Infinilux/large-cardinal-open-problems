import FixedAlphabetStability

/-!
Morley rank in fixed-alphabet infinite-direction Hamming models.
The finite-rank predicate is extended to arbitrary subsets by testing
their intersections with definable sets; on definable sets this is
exactly the usual Morley-rank recursion with parameters.
-/
namespace HammingLimit
open Set Function Finsupp FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u v w
variable {K : Type w} [AddCommGroup K] {F : Frame.{u,v}}

def UnaryDef (X : Set (Vertex K F)) : Prop :=
  ∃ φ : Language.graph.Formula (Vertex K F ⊕ Unit), ∀ x : Vertex K F,
    x∈X ↔ @Formula.Realize Language.graph _ (hammingGraph K F).structure _
      φ (Sum.elim id (fun _ => x))

theorem unaryDef_univ : UnaryDef (Set.univ : Set (Vertex K F)) := by
  let _ : Language.graph.Structure (Vertex K F) := (hammingGraph K F).structure
  exact ⟨⊤,fun _ => by simp⟩

theorem unaryDef_inter {X Y : Set (Vertex K F)} (hx : UnaryDef X) (hy : UnaryDef Y) :
    UnaryDef (X∩Y) := by
  let _ : Language.graph.Structure (Vertex K F) := (hammingGraph K F).structure
  obtain ⟨φ,hφ⟩ := hx
  obtain ⟨ψ,hψ⟩ := hy
  exact ⟨φ ⊓ ψ,fun x => (and_congr (hφ x) (hψ x)).trans BoundedFormula.realize_inf.symm⟩

theorem unaryDef_compl {X : Set (Vertex K F)} (hx : UnaryDef X) :
    UnaryDef Xᶜ := by
  let _ : Language.graph.Structure (Vertex K F) := (hammingGraph K F).structure
  obtain ⟨φ,hφ⟩ := hx
  exact ⟨φ.not,fun x => (not_congr (hφ x)).trans BoundedFormula.realize_not.symm⟩

/-- In the graph language this syntactic formulation is equivalent to
Mathlib's standard notion of definability with arbitrary parameters. -/
theorem unaryDef_iff_definable₁ (X : Set (Vertex K F)) :
    UnaryDef X ↔ @Set.Definable₁ (Vertex K F) Set.univ Language.graph
      (hammingGraph K F).structure X := by
  let _ : Language.graph.Structure (Vertex K F) := (hammingGraph K F).structure
  rw [Set.Definable₁,Set.definable_iff_exists_formula_sum]
  constructor
  · rintro ⟨φ,hφ⟩
    let f : Vertex K F ⊕ Unit → (↑(Set.univ : Set (Vertex K F))) ⊕ Fin 1 :=
      Sum.map (fun x => ⟨x,Set.mem_univ _⟩) (fun _ => 0)
    refine ⟨φ.relabel f,?_⟩
    ext z
    change z 0 ∈ X ↔ (φ.relabel f).Realize (Sum.elim Subtype.val z)
    rw [Formula.realize_relabel,hφ]
    have he : Sum.elim (fun x : ↑(Set.univ : Set (Vertex K F)) => x.val) z ∘ f =
      Sum.elim id (fun _ : Unit => z 0) := by funext i; cases i <;> rfl
    rw [he]
  · rintro ⟨φ,hφ⟩
    let f : (↑(Set.univ : Set (Vertex K F))) ⊕ Fin 1 → Vertex K F ⊕ Unit :=
      Sum.map Subtype.val (fun _ => ())
    refine ⟨φ.relabel f,fun x => ?_⟩
    rw [Formula.realize_relabel]
    have he : Sum.elim id (fun _ : Unit => x) ∘ f =
      Sum.elim (fun a : ↑(Set.univ : Set (Vertex K F)) => a.val) (fun _ : Fin 1 => x) := by
      funext i; cases i <;> rfl
    rw [he]
    exact Set.ext_iff.mp hφ (fun _ => x)

/-- Extended finite Morley-rank lower-bound recursion. The intersection
formulation allows taking rank bounds for even nondefinable regions. -/
def MRge : ℕ → Set (Vertex K F) → Prop
  | 0,X => X.Nonempty
  | n+1,X => ∃ D : ℕ→Set (Vertex K F), (∀ i, UnaryDef (D i)) ∧
      Pairwise (fun i j => Disjoint (X∩D i) (X∩D j)) ∧
      ∀ i, MRge n (X∩D i)

theorem MRge.mono {n : ℕ} {X Y : Set (Vertex K F)} (h : MRge n X) (hXY : X⊆Y) :
    MRge n Y := by
  -- Use the ordinary monotone lower-bound recursion with disjoint
  -- definable cuts. For a nondefinable X the intersections in Y need
  -- not be disjoint, so this statement is restricted below.
  induction n generalizing X Y with
  | zero => exact (show X.Nonempty from h).mono hXY
  | succ n ih =>
    obtain ⟨D,hD,hdis,hR⟩ := h
    -- Global disjointification of arbitrary definable witnesses.
    let E (i : ℕ) : Set (Vertex K F) := D i \ ⋃ j∈Finset.range i, D j
    refine ⟨E,?_,?_,?_⟩
    · intro i
      have hUnion : ∀ s : Finset ℕ, UnaryDef (⋃ j∈s, D j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using unaryDef_compl (unaryDef_univ (K:=K) (F:=F))
        | insert j s hj ih =>
          rw [Finset.set_biUnion_insert]
          exact (by
            have h := unaryDef_compl (unaryDef_inter (unaryDef_compl (hD j)) (unaryDef_compl ih))
            simpa [compl_inter] using h)
      exact unaryDef_inter (hD i) (unaryDef_compl (hUnion _))
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hi hj
      have hne : i<j ∨ j < i := lt_or_gt_of_ne hij
      rcases hne with hlt|hlt
      · exact hj.2.2 (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hlt,hi.2.1⟩⟩)
      · exact hi.2.2 (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hlt,hj.2.1⟩⟩)
    · intro i
      apply ih (hR i)
      intro x hx
      refine ⟨hXY hx.1,hx.2,?_⟩
      intro h
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      obtain ⟨hj',hxj⟩ := Set.mem_iUnion.mp hj
      exact Set.disjoint_left.mp (hdis (Finset.mem_range.mp hj').ne) ⟨hx.1,hxj⟩ hx

theorem MRge.nonempty {n : ℕ} {X : Set (Vertex K F)} (h : MRge n X) : X.Nonempty := by
  induction n generalizing X with
  | zero => exact h
  | succ n ih =>
    obtain ⟨D,_,_,hR⟩ := h
    exact (ih (hR 0)).mono Set.inter_subset_left

theorem MRge.one_iff_infinite (X : Set (Vertex K F)) : MRge 1 X ↔ X.Infinite := by
  constructor
  · rintro ⟨D,hD,hdis,hR⟩
    choose f hf using hR
    have hinj : Injective f := by
      intro i j he
      by_contra hn
      exact (Set.disjoint_left.mp (hdis hn)) (hf i) (he.symm ▸ hf j)
    intro hfin
    have : Finite X := hfin.to_subtype
    let g : ℕ→X := fun i => ⟨f i,(hf i).1⟩
    have : Finite ℕ := Finite.of_injective g (fun i j h => hinj (congrArg Subtype.val h))
    exact _root_.not_finite ℕ
  · intro h
    let e := h.natEmbedding X
    let D (i : ℕ) : Set (Vertex K F) := { (e i).val }
    refine ⟨D,fun i => ?_,?_,fun i => ⟨(e i).val,(e i).2,by simp [D]⟩⟩
    · let φ : Language.graph.Formula (Vertex K F ⊕ Unit) :=
        (Term.var (Sum.inr ())).equal (Term.var (Sum.inl (e i).val))
      exact ⟨φ,fun x => Iff.rfl⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hi hj
      exact hij (e.injective (Subtype.ext (hi.2.symm.trans hj.2)))

theorem MRge.lower {n : ℕ} {X : Set (Vertex K F)} (h : MRge (n+1) X) : MRge n X := by
  obtain ⟨D,_,_,hr⟩ := h
  exact (hr 0).mono Set.inter_subset_left

theorem MRge.le {n m : ℕ} {X : Set (Vertex K F)} (h : MRge n X) (hm : m≤n) :
    MRge m X := by
  induction n with
  | zero => simpa [Nat.eq_zero_of_le_zero hm] using h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hm with he|hlt
    · exact he ▸ h
    · exact ih h.lower (Nat.le_of_lt_succ hlt)

theorem MRge.union {n : ℕ} {X Y : Set (Vertex K F)} :
    MRge n (X∪Y) ↔ MRge n X ∨ MRge n Y := by
  constructor
  · induction n generalizing X Y with
    | zero => exact Set.union_nonempty.mp
    | succ n ih =>
      rintro ⟨D,hD,hdis,hr⟩
      have hsplit (i : ℕ) : MRge n (X∩D i) ∨ MRge n (Y∩D i) := by
        apply ih
        rw [← Set.union_inter_distrib_right]
        exact hr i
      let S : Set ℕ := {i | MRge n (X∩D i)}
      have hside : S.Infinite ∨ Sᶜ.Infinite := by
        by_contra! hn
        have h := hn.1.union hn.2
        rw [Set.union_compl_self] at h
        exact Set.infinite_univ h
      rcases hside with hS|hS
      · let e := hS.natEmbedding S
        left
        refine ⟨fun i => D (e i).val,fun i => hD _,?_,fun i => (e i).2⟩
        intro i j hij
        refine (hdis (fun he => hij (e.injective (Subtype.ext he)))).mono ?_ ?_
        all_goals exact Set.inter_subset_inter_left _ Set.subset_union_left
      · let e := hS.natEmbedding Sᶜ
        right
        refine ⟨fun i => D (e i).val,fun i => hD _,?_,fun i => (hsplit _).resolve_left (e i).2⟩
        intro i j hij
        refine (hdis (fun he => hij (e.injective (Subtype.ext he)))).mono ?_ ?_
        all_goals exact Set.inter_subset_inter_left _ Set.subset_union_right
  · exact fun h => h.elim (fun h => h.mono Set.subset_union_left)
      (fun h => h.mono Set.subset_union_right)

theorem MRge.finite_union {n : ℕ} {ι : Type*} (s : Finset ι)
    (X : ι→Set (Vertex K F)) :
    MRge n (⋃ i∈s,X i) ↔ ∃ i∈s,MRge n (X i) := by
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro h
      exact False.elim (by simpa using h.nonempty)
    · simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert,MRge.union,ih]
    simp

/-- A formula with finitely many parameters is preserved by every
coordinate permutation fixing their supports. -/
theorem unaryDef_support [Nontrivial K] {X : Set (Vertex K F)} (hX : UnaryDef X) :
    ∃ B : Finset F.D, ∀ (c : F.C) (σ : Equiv.Perm F.D)
      (hσ : ∀ d, d∈F.allowed c ↔ σ d∈F.allowed c),
      (∀ d∈B,σ d=d) → ∀ x, x∈X ↔ framePermEquiv c σ hσ x∈X := by
  obtain ⟨φ,hφ⟩ := hX
  obtain ⟨n,a,ψ,_,hψ⟩ := finite_unary_formula φ id
  let B := Finset.univ.biUnion fun i : Fin n => (a i).coord.support
  refine ⟨B,fun c σ hσ hfix x => ?_⟩
  let e : Vertex K F ≃ Vertex K F := framePermEquiv c σ hσ
  let _ : Language.graph.Structure (Vertex K F) := (hammingGraph K F).structure
  let E := graphFOEquiv (hammingGraph K F) (hammingGraph K F) e (framePerm_adj _ _ _)
  have hfixed (i : Fin n) : e (a i)=a i :=
    framePerm_fixed _ _ _ _ fun d hd => hfix d (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hd⟩)
  rw [hφ,hφ,hψ,hψ]
  change Realizes F K ψ (Fin.snoc a x) ↔ Realizes F K ψ (Fin.snoc a (e x))
  have hr : ψ.Realize ((E : Vertex K F→Vertex K F) ∘ Empty.elim) ((E : Vertex K F→Vertex K F) ∘ Fin.snoc a x) ↔
    ψ.Realize Empty.elim (Fin.snoc a x) := StrongHomClass.realize_boundedFormula E ψ
  have he : (E : Vertex K F→Vertex K F) ∘ Fin.snoc a x = Fin.snoc a (e x) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
      rfl
    · rw [Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_castSucc]
      exact hfixed j
  rw [he,show ((E : Vertex K F→Vertex K F) ∘ Empty.elim) = Empty.elim from Subsingleton.elim _ _] at hr
  exact hr.symm

def region (c : F.C) (S : Finset F.D) (k : ℕ) : Set (Vertex K F) :=
  {x | x.comp=c ∧ (anonSupp (↑S : Set F.D) x).card≤k}

theorem anonSupp_mono {A B : Set F.D} (h : A⊆B) (x : Vertex K F) :
    anonSupp B x⊆anonSupp A x := by
  intro d hd
  rw [anonSupp,Finset.mem_filter] at hd ⊢
  exact ⟨hd.1,fun ha => hd.2 (h ha)⟩

/-- A point generic over the new parameter supports has no support
coordinates there except those already in the old fixed finite set. -/
theorem generic_support_eq {S B : Finset F.D} {x : Vertex K F} {k : ℕ}
    (h₁ : (anonSupp (↑S : Set F.D) x).card≤k)
    (h₂ : (anonSupp (↑(S∪B) : Set F.D) x).card=k) :
    anonSupp (↑(S∪B) : Set F.D) x=anonSupp (↑S : Set F.D) x := by
  exact Finset.eq_of_subset_of_card_le
    (anonSupp_mono (by simp) x) (h₂ ▸ h₁)

theorem extend_support_injection (x : Vertex K F) (S : Set F.D) (f : F.D→F.D)
    (hfix : ∀ d∈x.coord.support, d∈S → f d=d)
    (himg : ∀ d∈anonSupp S x, f d∈F.allowed x.comp \ S)
    (hinj : Set.InjOn f (↑(anonSupp S x) : Set F.D)) :
    ∃ σ : Equiv.Perm F.D,
      (∀ d, d∈F.allowed x.comp ↔ σ d∈F.allowed x.comp) ∧
      (∀ d∈S, σ d=d) ∧
      ∀ d∈x.coord.support, σ d=f d := by
  let W : Set F.D := F.allowed x.comp \ S
  let A := anonSupp S x
  let a : A→W := fun d => ⟨d.val,by
    have hd := Finset.mem_filter.mp d.2
    exact ⟨x.valid _ (Finsupp.mem_support_iff.mp hd.1),hd.2⟩⟩
  let b : A→W := fun d => ⟨f d.val,himg _ d.2⟩
  have ha : Injective a := fun _ _ h => Subtype.ext (congrArg (fun z : W => z.val) h)
  have hb : Injective b := fun d e h => Subtype.ext (hinj d.2 e.2 (congrArg (fun z : W => z.val) h))
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  let σ := τ.extendDomain (Equiv.refl W)
  have hin (d : F.D) (hd : d∈W) : σ d=(τ ⟨d,hd⟩).1 :=
    τ.extendDomain_apply_subtype (Equiv.refl W) hd
  have hout (d : F.D) (hd : d∉W) : σ d=d :=
    τ.extendDomain_apply_not_subtype (Equiv.refl W) hd
  have hall (d : F.D) : d∈F.allowed x.comp ↔ σ d∈F.allowed x.comp := by
    by_cases hd : d∈W
    · rw [hin d hd]
      exact iff_of_true hd.1 (τ ⟨d,hd⟩).2.1
    · rw [hout d hd]
  have hfix' (d : F.D) (hd : d∈S) : σ d=d := hout d (fun h => h.2 hd)
  refine ⟨σ,hall,hfix',fun d hd => ?_⟩
  by_cases hd' : d∈S
  · exact (hfix' d hd').trans (hfix d hd hd').symm
  · let z : A := ⟨d,Finset.mem_filter.mpr ⟨hd,hd'⟩⟩
    change σ (a z).val=(b z).val
    rw [hin _ (a z).2]
    exact congrArg (fun z : W => z.val) (hτ z)

theorem domCongr_agree_on_support (σ τ : Equiv.Perm F.D) (f : F.D→₀ K)
    (h : ∀ d∈f.support, σ d=τ d) :
    Finsupp.domCongr σ f=Finsupp.domCongr τ f := by
  apply Finsupp.ext
  intro d
  simp only [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
  by_cases hx : σ.symm d∈f.support
  · have he : d=τ (σ.symm d) := by simpa using h _ hx
    rw [show τ.symm d=σ.symm d from τ.symm_apply_eq.mpr he]
  · have hy : τ.symm d∉f.support := by
      intro hy
      have he : σ (τ.symm d)=d := by simpa using h _ hy
      exact hx (σ.symm_apply_eq.mpr he.symm ▸ hy)
    rw [Finsupp.notMem_support_iff.mp hx,Finsupp.notMem_support_iff.mp hy]

theorem mem_anonSupp {S : Set F.D} {x : Vertex K F} {d : F.D} :
    d∈anonSupp S x ↔ d∈x.coord.support ∧ d∉S := by
  simp [anonSupp]

theorem generic_support_outside {S B : Finset F.D} {x : Vertex K F}
    (h : anonSupp (↑(S∪B) : Set F.D) x=anonSupp (↑S : Set F.D) x) :
    ∀ d∈x.coord.support, d∉S → d∉B := by
  intro d hd hS
  have hd' : d∈anonSupp (↑(S∪B) : Set F.D) x := by
    rw [h]
    exact mem_anonSupp.mpr ⟨hd,hS⟩
  exact fun hb => (mem_anonSupp.mp hd').2 (Finset.mem_union_right S hb)

/-- Two generic points with matching old coordinate codes can be moved
to a common point, while respecting the different new parameter
supports in their respective formulas. -/
theorem generic_common_point
    {c : F.C} (hInf : (F.allowed c).Infinite)
    (S A B : Finset F.D) (x y : Vertex K F)
    (hx : x.comp=c) (hy : y.comp=c)
    (hA : ∀ d∈x.coord.support, d∉S → d∉A)
    (hB : ∀ d∈y.coord.support, d∉S → d∉B)
    (hval : ∀ d∈S, x.coord d=y.coord d)
    (hcode : anonCodes (↑S : Set F.D) x=anonCodes (↑S : Set F.D) y) :
    ∃ σ τ : Equiv.Perm F.D, ∃ hs : ∀ d, d∈F.allowed c ↔ σ d∈F.allowed c,
      ∃ ht : ∀ d, d∈F.allowed c ↔ τ d∈F.allowed c,
      (∀ d∈S∪A,σ d=d) ∧ (∀ d∈S∪B,τ d=d) ∧
      framePermEquiv c σ hs x=framePermEquiv c τ ht y := by
  obtain ⟨π,hπ,hπfix,hπxy⟩ := same_coord_code (hx.trans hy.symm) hval hcode
  let W : Set F.D := F.allowed c \ ↑(S∪A∪B)
  have hW : W.Infinite := hInf.sdiff (S∪A∪B).finite_toSet
  let N := anonSupp (↑S : Set F.D) x
  obtain ⟨T,hT,hcard⟩ := hW.exists_subset_card_eq N.card
  let e : (↑N : Type v) ≃ ↑T := N.equivOfCardEq hcard.symm
  let f (d : F.D) : F.D := if hd : d∈N then (e ⟨d,hd⟩).val else d
  have hf (d : F.D) (hd : d∈N) : f d∈W := by
    simp only [f,dite_eq_left hd]
    exact hT (e ⟨d,hd⟩).2
  have hN : anonSupp (↑(S∪A) : Set F.D) x=N := by
    ext d
    change d∈anonSupp (↑(S∪A) : Set F.D) x ↔ d∈anonSupp (↑S : Set F.D) x
    simp only [mem_anonSupp,Finset.mem_coe,Finset.mem_union,not_or]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hA d h.1 h.2⟩⟩
  obtain ⟨σ,hσ,hσfix,hσf⟩ := extend_support_injection x (↑(S∪A) : Set F.D) f
    (fun d hd hS => by
      have hSd : d∈S := by
        by_contra hn
        exact hA d hd hn ((Finset.mem_union.mp hS).resolve_left hn)
      simp [f,N,anonSupp,hSd])
    (fun d hd => by
      rw [hN] at hd
      have hv := hf d hd
      exact ⟨hx.symm ▸ hv.1,fun h => hv.2 (Finset.mem_union_left _ h)⟩)
    (fun d hd d' hd' he => by
      rw [hN] at hd hd'
      change d∈N at hd
      change d'∈N at hd'
      simp only [f,dite_eq_left hd,dite_eq_left hd'] at he
      exact congrArg Subtype.val (e.injective (Subtype.ext he)))
  have hs (d : F.D) : d∈F.allowed c ↔ σ d∈F.allowed c := by simpa [hx] using hσ d
  have hπsupp (d : F.D) (hd : d∈y.coord.support) : π.symm d∈x.coord.support := by
    rw [Finsupp.mem_support_iff] at hd ⊢
    rw [← hπxy,Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply] at hd
    exact hd
  let g (d : F.D) := σ (π.symm d)
  obtain ⟨τ,hτ,hτfix,hτg⟩ := extend_support_injection y (↑(S∪B) : Set F.D) g
    (fun d hd hSB => by
      have hdS : d∈S := by
        by_contra hn
        exact hB d hd hn ((Finset.mem_union.mp hSB).resolve_left hn)
      have hp : π.symm d=d := π.symm_apply_eq.mpr (hπfix d hdS).symm
      change σ (π.symm d)=d
      rw [hp,hσfix d (Finset.mem_union_left _ hdS)])
    (fun d hd => by
      obtain ⟨hd,hSB⟩ := mem_anonSupp.mp hd
      have hdS : d∉S := fun h => hSB (Finset.mem_union_left _ h)
      have hpS : π.symm d∉S := by
        intro h
        have he : d=π.symm d := by simpa using hπfix _ h
        exact hdS (he.symm ▸ h)
      have hpN : π.symm d∈N := mem_anonSupp.mpr ⟨hπsupp d hd,hpS⟩
      have hh := hf _ hpN
      change σ (π.symm d) ∈ F.allowed y.comp \ ↑(S∪B)
      rw [hσf _ (hπsupp d hd)]
      exact ⟨hy.symm ▸ hh.1,fun h => hh.2 (Finset.mem_union.mpr
        ((Finset.mem_union.mp h).elim (fun h => Or.inl (Finset.mem_union_left _ h)) Or.inr))⟩)
    (σ.injective.comp π.symm.injective).injOn
  have ht (d : F.D) : d∈F.allowed c ↔ τ d∈F.allowed c := by simpa [hy] using hτ d
  refine ⟨σ,τ,hs,ht,hσfix,hτfix,?_⟩
  refine Vertex.ext' ?_ ?_
  · change (framePermFun c σ hs x).comp=(framePermFun c τ ht y).comp
    rw [framePermFun_comp,framePermFun_comp,hx,hy]
  · change (framePermFun c σ hs x).coord=(framePermFun c τ ht y).coord
    simp only [framePermFun,dite_eq_left hx,dite_eq_left hy]
    have hEq : Finsupp.domCongr τ y.coord = Finsupp.domCongr (π.symm.trans σ) y.coord :=
      domCongr_agree_on_support _ _ _ (fun d hd => hτg d hd)
    rw [hEq,← hπxy]
    change Finsupp.domCongr σ x.coord = ((Finsupp.domCongr π).trans (Finsupp.domCongr (π.symm.trans σ))) x.coord
    rw [Finsupp.domCongr_trans,show π.trans (π.symm.trans σ)=σ from by ext d; simp]

theorem region_perm {c : F.C} {S : Finset F.D} {k : ℕ} {x : Vertex K F}
    (hx : x∈region c S k) (σ : Equiv.Perm F.D)
    (hσ : ∀ d, d∈F.allowed c ↔ σ d∈F.allowed c) (hfix : ∀ d∈S,σ d=d) :
    framePermEquiv c σ hσ x∈region c S k := by
  let y := framePermEquiv c σ hσ x
  change y.comp=c ∧ (anonSupp (↑S : Set F.D) y).card≤k
  have hc : x.comp=c := hx.1
  have hyc : y.comp=c := (framePermFun_comp c σ hσ x).trans hc
  refine ⟨hyc,?_⟩
  have hSupp : anonSupp (↑S : Set F.D) y = (anonSupp (↑S : Set F.D) x).map σ.toEmbedding := by
    ext d
    rw [mem_anonSupp,Finset.mem_map]
    have he : d∈y.coord.support ↔ σ.symm d∈x.coord.support := by
      rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff]
      change (framePermFun c σ hσ x).coord d ≠ 0 ↔ _
      rw [framePermFun_coord,ite_eq_left hc]
    have hmem : d∈S ↔ σ.symm d∈S := by
      constructor
      · intro hd
        rwa [show σ.symm d=d from σ.symm_apply_eq.mpr (hfix d hd).symm]
      · intro hd
        have hh : d=σ.symm d := by simpa using hfix _ hd
        exact hh.symm ▸ hd
    constructor
    · rintro ⟨hd,hS⟩
      exact ⟨σ.symm d,mem_anonSupp.mpr ⟨he.mp hd,fun h => hS (hmem.mpr h)⟩,σ.apply_symm_apply _⟩
    · rintro ⟨a,ha,hd⟩
      have hh : σ.symm d=a := σ.symm_apply_eq.mpr hd.symm
      rw [he,hh]
      exact ⟨(mem_anonSupp.mp ha).1,fun h => (mem_anonSupp.mp ha).2 (hh ▸ hmem.mp h)⟩
  rw [hSupp,Finset.card_map]
  exact hx.2

/-- A bounded number of nonzero coordinates outside a fixed finite
set of named coordinates has Morley rank at most that number. -/
theorem region_rank_upper [Finite K] [Nontrivial K]
    (hInf : ∀ c, (F.allowed c).Infinite) (k : ℕ) (c : F.C) (S : Finset F.D) :
    ¬MRge (k+1) (region (K:=K) c S k) := by
  induction k generalizing S with
  | zero =>
    rw [MRge.one_iff_infinite]
    intro hinf
    apply hinf
    let f (x : region (K:=K) c S 0) : S→K := fun d => x.val.coord d.val
    have hf : Injective f := by
      intro x y he
      apply Subtype.ext
      refine Vertex.ext' (x.2.1.trans y.2.1.symm) ?_
      apply Finsupp.ext
      intro d
      by_cases hd : d∈S
      · exact congrFun he ⟨d,hd⟩
      · have hzero (z : region (K:=K) c S 0) : z.val.coord d=0 := by
          apply Finsupp.notMem_support_iff.mp
          intro h
          have hc := z.2.2
          have hd' : d∈anonSupp (↑S : Set F.D) z.val := mem_anonSupp.mpr ⟨h,hd⟩
          rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)] at hd'
          exact Finset.notMem_empty _ hd'
        rw [hzero x,hzero y]
    have : Finite (region (K:=K) c S 0) := Finite.of_injective f hf
    exact Set.toFinite _
  | succ k ih =>
    rintro ⟨D,hD,hdis,hr⟩
    choose B hB using fun i => unaryDef_support (hD i)
    have hx (i : ℕ) : ∃ x∈region c S (k+1)∩D i,
        (anonSupp (↑(S∪B i) : Set F.D) x).card=k+1 := by
      by_contra! hn
      have hsub : region c S (k+1)∩D i ⊆ region c (S∪B i) k := by
        intro x hx
        have hle := (Finset.card_le_card (anonSupp_mono (by simp : (↑S : Set F.D)⊆↑(S∪B i)) x)).trans hx.1.2
        exact ⟨hx.1.1,by have hh := hn x hx; omega⟩
      exact ih (S∪B i) ((hr i).mono hsub)
    choose x hx hcard using hx
    have hg (i : ℕ) := generic_support_eq (hx i).1.2 (hcard i)
    have hcard' (i : ℕ) : (anonSupp (↑S : Set F.D) (x i)).card=k+1 := by
      rw [← hg i,hcard i]
    let codes (i : ℕ) : (S→K) × (Fin (k+1)→K) :=
      (fun d => (x i).coord d.val,
        fun j => (x i).coord (anonEnum (↑S : Set F.D) (x i) (Fin.cast (hcard' i).symm j)).val)
    have hn : ¬Injective codes := by
      intro hinj
      have : Finite ℕ := Finite.of_injective codes hinj
      exact _root_.not_finite ℕ
    obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp hn
    have hval (d : F.D) (hd : d∈S) : (x i).coord d=(x j).coord d :=
      congrFun (congrArg Prod.fst he) ⟨d,hd⟩
    have hcode (i : ℕ) :
        anonCodes (↑S : Set F.D) (x i)=List.ofFn (codes i).2 :=
      List.ofFn_congr (hcard' i) _
    obtain ⟨σ,τ,hs,ht,hσ,hτ,hz⟩ := generic_common_point (hInf c) S (B i) (B j) (x i) (x j)
      (hx i).1.1 (hx j).1.1 (generic_support_outside (hg i)) (generic_support_outside (hg j))
      hval ((hcode i).trans ((congrArg (fun z => List.ofFn z.2) he).trans (hcode j).symm))
    let z := framePermEquiv c σ hs (x i)
    have hzR : z∈region c S (k+1) :=
      region_perm (hx i).1 σ hs (fun d hd => hσ d (Finset.mem_union_left _ hd))
    have hzD : z∈D i :=
      (hB i c σ hs (fun d hd => hσ d (Finset.mem_union_right _ hd)) (x i)).mp (hx i).2
    have hzD' : z∈D j := by
      change framePermEquiv c σ hs (x i)∈D j
      rw [hz]
      exact (hB j c τ ht (fun d hd => hτ d (Finset.mem_union_right _ hd)) (x j)).mp (hx j).2
    exact Set.disjoint_left.mp (hdis hij) ⟨hzR,hzD⟩ ⟨hzR,hzD'⟩

def ball (a : Vertex K F) (r : ℕ) : Set (Vertex K F) := {x | Close r a x}

theorem ball_subset_region (a : Vertex K F) (r : ℕ) :
    ball a r ⊆ region a.comp a.coord.support r := by
  intro x hx
  refine ⟨hx.1.symm,?_⟩
  have hsub : anonSupp (↑a.coord.support : Set F.D) x⊆(x.coord-a.coord).support := by
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_anonSupp.mp hd
    rw [Finsupp.mem_support_iff,Finsupp.sub_apply,Finsupp.notMem_support_iff.mp h₂,sub_zero]
    exact Finsupp.mem_support_iff.mp h₁
  have hcard := Finset.card_le_card hsub
  change (anonSupp (↑a.coord.support : Set F.D) x).card≤r
  have hd : dist x a ≤ r := by rw [dist_comm]; exact hx.2
  exact hcard.trans hd

theorem ball_rank_upper [Finite K] [Nontrivial K]
    (hInf : ∀ c, (F.allowed c).Infinite) (a : Vertex K F) (r : ℕ) :
    ¬MRge (r+1) (ball a r) :=
  fun h => region_rank_upper hInf r a.comp a.coord.support (h.mono (ball_subset_region a r))

/-- Every definable set is uniform off a finite union of finite-radius
balls, by the actual syntactic finite-parameter locality result. -/
theorem unaryDef_far [Nontrivial K] [Nonempty F.C]
    (hInf : ∀ c, (F.allowed c).Infinite)
    {X : Set (Vertex K F)} (hX : UnaryDef X) :
    ∃ n : ℕ, ∃ a : Fin n→Vertex K F, ∃ r : ℕ,
      ∀ x y, (∀ i, ¬Close r (a i) x) → (∀ i, ¬Close r (a i) y) →
        (x∈X ↔ y∈X) := by
  obtain ⟨φ,hφ⟩ := hX
  obtain ⟨n,a,ψ,_,hψ⟩ := finite_unary_formula φ id
  refine ⟨n,a,3^qRank ψ,fun x y hx hy => ?_⟩
  rw [hφ,hφ,hψ,hψ]
  exact finite_parameter_locality hInf ψ a hx hy

def MRgeOmega (X : Set (Vertex K F)) : Prop := ∀ n : ℕ, MRge n X

def MRgeOmegaSucc (X : Set (Vertex K F)) : Prop :=
  ∃ D : ℕ→Set (Vertex K F), (∀ i, UnaryDef (D i)) ∧
    Pairwise (fun i j => Disjoint (X∩D i) (X∩D j)) ∧
      ∀ i, MRgeOmega (X∩D i)

theorem large_definable_contains_far [Finite K] [Nontrivial K] [Nonempty F.C]
    (hInf : ∀ c, (F.allowed c).Infinite)
    {X : Set (Vertex K F)} (hX : UnaryDef X) (hLarge : MRgeOmega X) :
    ∃ n : ℕ, ∃ a : Fin n→Vertex K F, ∃ r : ℕ,
      ∀ x, (∀ i, ¬Close r (a i) x) → x∈X := by
  obtain ⟨n,a,r,hfar⟩ := unaryDef_far hInf hX
  have hsome : ∃ x∈X, ∀ i, ¬Close r (a i) x := by
    by_contra! hn
    have hs : X ⊆ ⋃ i∈Finset.univ, ball (a i) r := by
      intro x hx
      obtain ⟨i,hi⟩ := hn x hx
      exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨i,_,hi⟩ := MRge.finite_union Finset.univ (fun i => ball (a i) r) |>.mp
      ((hLarge (r+1)).mono hs)
    exact ball_rank_upper hInf (a i) r hi
  obtain ⟨x,hx,hx'⟩ := hsome
  exact ⟨n,a,r,fun y hy => (hfar x y hx' hy).mp hx⟩

/-- No infinite family of pairwise disjoint definable sets can all have
Morley rank at least omega. This is uniform over all infinite frames. -/
theorem universe_not_rank_omega_succ [Finite K] [Nontrivial K] [Nonempty F.C]
    (hInf : ∀ c, (F.allowed c).Infinite) :
    ¬MRgeOmegaSucc (Set.univ : Set (Vertex K F)) := by
  rintro ⟨D,hD,hdis,hL⟩
  have hl (i : ℕ) : MRgeOmega (D i) := by
    simpa only [Set.univ_inter] using hL i
  obtain ⟨n,a,r,ha⟩ := large_definable_contains_far hInf (hD 0) (hl 0)
  obtain ⟨m,b,s,hb⟩ := large_definable_contains_far hInf (hD 1) (hl 1)
  let e := Fintype.equivFin (Fin n ⊕ Fin m)
  let t := Sum.elim a b ∘ e.symm
  let R := max r s
  obtain ⟨x,hx⟩ := exists_far t R _ (enough_of_infinite F hInf _) le_rfl
  have h₀ : x∈D 0 := ha x (fun i h => hx (e (Sum.inl i)) (by
    have h' := close_mono h (le_max_left r s)
    simpa [t] using h'))
  have h₁ : x∈D 1 := hb x (fun i h => hx (e (Sum.inr i)) (by
    have h' := close_mono h (le_max_right r s)
    simpa [t] using h'))
  exact Set.disjoint_left.mp (hdis (by decide : (0:ℕ)≠1))
    ⟨Set.mem_univ _,h₀⟩ ⟨Set.mem_univ _,h₁⟩

#print axioms universe_not_rank_omega_succ
#print axioms region_rank_upper
#print axioms generic_common_point
#print axioms MRge.union
#print axioms unaryDef_support
#print axioms MRge.mono
#print axioms MRge.one_iff_infinite
end
end HammingLimit
