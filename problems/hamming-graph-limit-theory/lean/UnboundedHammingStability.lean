import UnboundedHammingTypes
import Mathlib.Data.DFinsupp.Encodable
import Mathlib.ModelTheory.Definability

namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical BigOperators
noncomputable section
universe u v w
variable {F : VariableFrame.{u,v,w}}

theorem var_finite_unary_formula {ι : Type*} (φ : Language.graph.Formula (ι ⊕ Unit))
    (a : ι → VarVertex F) :
    ∃ n : ℕ, ∃ b : Fin n → VarVertex F,
      ∃ ψ : Language.graph.BoundedFormula Empty (n+1),
        (∀ j, ∃ i, b j = a i) ∧
        ∀ x : VarVertex F,
          @Formula.Realize Language.graph _ (varHamming F).structure _
            φ (Sum.elim a (fun _ => x)) ↔ VarRealizes F ψ (Fin.snoc b x) := by
  let _ : Language.graph.Structure (VarVertex F) := (varHamming F).structure
  let S := φ.freeVarFinset.toLeft
  let n := S.card
  let e : (↑S : Type _) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [n])
  let f : φ.freeVarFinset → Fin (n+1) := fun p =>
    match h : p.1 with
    | .inl i => (e ⟨i,Finset.mem_toLeft.mpr (h ▸ p.2)⟩).castSucc
    | .inr _ => Fin.last n
  let b : Fin n → VarVertex F := fun j => a (e.symm j).1
  let ψ := BoundedFormula.relabel (β := Empty) Sum.inr (φ.restrictFreeVar f)
  refine ⟨n,b,ψ,fun j => ⟨(e.symm j).1,rfl⟩,fun x => ?_⟩
  rw [VarRealizes,Formula.realize_relabel_sumInr]
  rw [Formula.Realize,Formula.Realize]
  apply (BoundedFormula.realize_restrictFreeVar _ ?_).symm
  rintro ⟨p,hp⟩
  cases p with
  | inl i => simp [f,b]
  | inr j => simp [f]


theorem varFiniteLocality [Nonempty F.dirs.C]
    (hD : ∀ c, (F.dirs.allowed c).Infinite)
    (hA : ∀ d, Infinite (F.alphabet d)) {n : ℕ}
    (φ : GFormula (n+1)) (a : Fin n→VarVertex F) {x y : VarVertex F}
    (hx : ∀ i, ¬varClose (3^qRank φ) (a i) x)
    (hy : ∀ i, ¬varClose (3^qRank φ) (a i) y) :
    VarRealizes F φ (Fin.snoc a x) ↔ VarRealizes F φ (Fin.snoc a y) := by
  obtain ⟨c⟩ := ‹Nonempty F.dirs.C›
  have : Nonempty F.dirs.D := Nonempty.map Subtype.val (hD c).nonempty.to_subtype
  obtain ⟨B,hB⟩ := varGood_append_far a (3^qRank φ) hx hy
  exact (hB.bf (enough_of_infinite _ hD _) (enough_of_infinite _ hD _)
    (enoughValues_of_infinite hA _) (enoughValues_of_infinite hA _)).realize_iff φ le_rfl

def varNamedDirs {ι : Type*} (a : ι→VarVertex F) : Set F.dirs.D :=
  ⋃ i, (↑(a i).support : Set F.dirs.D)

theorem varNamedDirs_countable {ι : Type*} [Countable ι] (a : ι→VarVertex F) :
    (varNamedDirs a).Countable :=
  Set.countable_iUnion fun i => (a i).support.countable_toSet

def varAnonSupp (S : Set F.dirs.D) (x : VarVertex F) : Finset F.dirs.D :=
  x.support.filter fun d => d∉S

def varAnonEnum (S : Set F.dirs.D) (x : VarVertex F) :
    Fin (varAnonSupp S x).card ≃ ↑(varAnonSupp S x) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Any two finite anonymous supports of equal size are paired inside
the set of admissible unnamed directions; all named directions are fixed. -/
theorem varSameAnon {S : Set F.dirs.D} {x y : VarVertex F}
    (hc : x.comp=y.comp) (hn : (varAnonSupp S x).card=(varAnonSupp S y).card) :
    ∃ σ : Equiv.Perm F.dirs.D,
      (∀ d, d∈F.dirs.allowed x.comp ↔ σ d∈F.dirs.allowed x.comp) ∧
      (∀ d∈S, σ d=d) ∧
      (∀ d, d∈varAnonSupp S x ↔ σ d∈varAnonSupp S y) := by
  let sx := varAnonSupp S x
  let sy := varAnonSupp S y
  let W : Set F.dirs.D := F.dirs.allowed x.comp \ S
  let fx (i : Fin sx.card) : W :=
    ⟨(varAnonEnum S x i).1, by
      have hm := Finset.mem_filter.mp (varAnonEnum S x i).2
      exact ⟨x.valid _ hm.1,hm.2⟩⟩
  let fy (i : Fin sx.card) : W :=
    ⟨(varAnonEnum S y (Fin.cast hn i)).1, by
      have hm := Finset.mem_filter.mp (varAnonEnum S y (Fin.cast hn i)).2
      exact ⟨hc.symm ▸ y.valid _ hm.1,hm.2⟩⟩
  have hfx : Injective fx := fun i j he =>
    (varAnonEnum S x).injective (Subtype.ext (congrArg (fun z : W => z.val) he))
  have hfy : Injective fy := fun i j he =>
    (Fin.cast_injective hn) ((varAnonEnum S y).injective (Subtype.ext (congrArg (fun z : W => z.val) he)))
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair fx fy hfx hfy
  let σ : Equiv.Perm F.dirs.D := τ.extendDomain (Equiv.refl W)
  have hin (d : F.dirs.D) (hd : d∈W) : σ d=(τ ⟨d,hd⟩).1 :=
    τ.extendDomain_apply_subtype (Equiv.refl W) hd
  have hout (d : F.dirs.D) (hd : d∉W) : σ d=d :=
    τ.extendDomain_apply_not_subtype (Equiv.refl W) hd
  have hall (d : F.dirs.D) : d∈F.dirs.allowed x.comp ↔ σ d∈F.dirs.allowed x.comp := by
    by_cases hd : d∈W
    · rw [hin d hd]
      exact iff_of_true hd.1 (τ ⟨d,hd⟩).2.1
    · rw [hout d hd]
  have hfix (d : F.dirs.D) (hd : d∈S) : σ d=d := hout d (fun h => h.2 hd)
  refine ⟨σ,hall,hfix,?_⟩
  have hpair (i : Fin sx.card) : σ (fx i).1=(fy i).1 := by
    rw [hin _ (fx i).2,hτ]
  have hrx : ∀ d∈sx, ∃ i, (fx i).1=d := by
    intro d hd
    refine ⟨(varAnonEnum S x).symm ⟨d,hd⟩,?_⟩
    simp [fx]
  have hry : ∀ d∈sy, ∃ i, (fy i).1=d := by
    intro d hd
    refine ⟨Fin.cast hn.symm ((varAnonEnum S y).symm ⟨d,hd⟩),?_⟩
    simp [fy]
  intro d
  constructor
  · intro hd
    obtain ⟨i,hi⟩ := hrx d hd
    rw [← hi,hpair]
    exact (varAnonEnum S y (Fin.cast hn i)).2
  · intro hd
    obtain ⟨i,hi⟩ := hry (σ d) hd
    have he : (fx i).1=d := σ.injective ((hpair i).trans hi)
    rw [← he]
    exact (varAnonEnum S x i).2

/-- Finite parameter tuples have the same local equality patterns if a
direction pairing fixes every old parameter's coordinates. -/
theorem varSnocPattern {n : ℕ} (b : Fin n→VarVertex F) {x y : VarVertex F}
    (hc : x.comp=y.comp) (σ : Equiv.Perm F.dirs.D)
    (hσ : ∀ d, d∈F.dirs.allowed x.comp ↔ σ d∈F.dirs.allowed x.comp)
    (hOldZero : ∀ j d, (b j).coord d=none ↔ (b j).coord (σ d)=none)
    (hOldEq : ∀ j k d, (b j).coord d=(b k).coord d ↔
      (b j).coord (σ d)=(b k).coord (σ d))
    (hZero : ∀ d, x.coord d=none ↔ y.coord (σ d)=none)
    (hEq : ∀ j d, x.coord d=(b j).coord d ↔ y.coord (σ d)=(b j).coord (σ d))
    (r : ℕ) : ∃ B, VarGood r B (Fin.snoc b x) (Fin.snoc b y) := by
  let a := Fin.snoc (α:=fun _=>VarVertex F) b x
  let a' := Fin.snoc (α:=fun _=>VarVertex F) b y
  have hcc : ∀ j, (a j).comp=(a' j).comp := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [a,a'] using hc
    · simp [a,a']
  apply varComponentsGood a a' hcc _ r
  intro i
  by_cases hi : (a i).comp=x.comp
  · refine ⟨σ,by simpa [hi] using hσ,?_,?_⟩
    · intro j _
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [a,a'] using hZero
      · simpa [a,a'] using hOldZero j
    · intro j k _ _
      refine Fin.lastCases ?_ (fun j => ?_) j <;>
        refine Fin.lastCases ?_ (fun k => ?_) k
      · simp [a,a']
      · simpa [a,a'] using hEq k
      · simpa [a,a',eq_comm] using hEq j
      · simpa [a,a'] using hOldEq j k
  · have he (j : Fin (n+1)) (hj : (a j).comp=(a i).comp) : a j=a' j := by
      revert hj
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro hj
        exact False.elim (hi ((show x.comp=(a i).comp by simpa [a] using hj).symm))
      · simp [a,a']
    refine ⟨Equiv.refl _,fun _ => Iff.rfl,?_,?_⟩
    · intro j hj d
      simp only [Equiv.refl_apply,he j hj]
    · intro j k hj hk d
      simp only [Equiv.refl_apply,he j hj,he k hk]


abbrev VarMarker {ι : Type*} (a : ι→VarVertex F) (d : F.dirs.D) :=
  Option (Option (Set.range (fun j => (a j).coord d)))

instance {ι : Type*} (a : ι→VarVertex F) (d : F.dirs.D) : Zero (VarMarker a d) :=
  ⟨none⟩

instance {ι : Type*} [Countable ι] (a : ι→VarVertex F) (d : F.dirs.D) :
    Countable (VarMarker a d) := by
  let _ : Countable (Set.range (fun j => (a j).coord d)) :=
    (Set.countable_range _).to_subtype
  unfold VarMarker
  infer_instance

def varMarker {ι : Type*} (a : ι→VarVertex F) (d : F.dirs.D)
    (v : Option (F.alphabet d)) : VarMarker a d :=
  if v=none then none else
    if h : v∈Set.range (fun j => (a j).coord d) then some (some ⟨v,h⟩) else some none

theorem varMarker_zero {ι : Type*} (a : ι→VarVertex F) (d : F.dirs.D)
    (v : Option (F.alphabet d)) : varMarker a d v=0 ↔ v=none := by
  change varMarker a d v=none ↔ v=none
  by_cases hv : v=none
  · simp [varMarker,hv]
  · unfold varMarker
    rw [ite_eq_right hv]
    split <;> simp [hv]

theorem varMarker_eq_param {ι : Type*} (a : ι→VarVertex F) (d : F.dirs.D)
    (j : ι) {v w : Option (F.alphabet d)}
    (h : varMarker a d v=varMarker a d w) :
    v=(a j).coord d ↔ w=(a j).coord d := by
  have hz : v=none ↔ w=none := by rw [← varMarker_zero a d,← varMarker_zero a d,h]
  have one (v w : Option (F.alphabet d))
      (h : varMarker a d v=varMarker a d w)
      (hz : v=none ↔ w=none) (hv : v=(a j).coord d) : w=(a j).coord d := by
    by_cases hn : v=none
    · exact (hz.mp hn).trans (hv.symm.trans hn).symm
    have hw : w≠none := fun hh => hn (hz.mpr hh)
    have hv' : v∈Set.range (fun j => (a j).coord d) := ⟨j,hv.symm⟩
    by_cases hw' : w∈Set.range (fun j => (a j).coord d)
    · have he : v=w := by simpa [varMarker,hn,hw,hv',hw'] using h
      exact he.symm.trans hv
    · simp [varMarker,hn,hw,hv',hw'] at h
  exact ⟨one v w h hz,one w v h.symm hz.symm⟩

def varNamedCode {ι : Type*} (a : ι→VarVertex F) (x : VarVertex F) :
    Π₀ d : varNamedDirs a, VarMarker a d.val :=
  DFinsupp.mk (x.support.subtype (·∈varNamedDirs a))
    (fun d => varMarker a d.val.val (x.coord d.val.val))

theorem varNamedCode_apply {ι : Type*} (a : ι→VarVertex F) (x : VarVertex F)
    (d : varNamedDirs a) : varNamedCode a x d=varMarker a d.val (x.coord d.val) := by
  rw [varNamedCode,DFinsupp.mk_apply]
  split
  · rfl
  · rename_i hn
    have hv : x.coord d.val=none := by
      by_contra hne
      exact hn (Finset.mem_subtype.mpr ((x.mem_support _).mpr hne))
    exact ((varMarker_zero a d.val _).mpr hv).symm

abbrev VarProfileCode {ι : Type*} (a : ι→VarVertex F) :=
  Option (Set.range (fun i => (a i).comp) ×
    (Π₀ d : varNamedDirs a, VarMarker a d.val) × ℕ)

def varProfileCode {ι : Type*} (a : ι→VarVertex F) (x : VarVertex F) : VarProfileCode a :=
  if hc : x.comp∈Set.range (fun i => (a i).comp) then
    some (⟨x.comp,hc⟩,varNamedCode a x,(varAnonSupp (varNamedDirs a) x).card)
  else none

def varProfile {ι : Type*} (a : ι→VarVertex F) (x : VarVertex F) :
    Set (Language.graph.Formula (ι ⊕ Unit)) :=
  {φ | @Formula.Realize Language.graph _ (varHamming F).structure _ φ
    (Sum.elim a (fun _ => x))}

theorem varProfileCode_eq [Nonempty F.dirs.C]
    (hD : ∀ c, (F.dirs.allowed c).Infinite)
    (hA : ∀ d, Infinite (F.alphabet d)) {ι : Type*}
    (a : ι→VarVertex F) {x y : VarVertex F}
    (h : varProfileCode a x=varProfileCode a y) : varProfile a x=varProfile a y := by
  let _ : Nonempty F.dirs.D := Nonempty.map Subtype.val
    (hD (Classical.choice ‹Nonempty F.dirs.C›)).nonempty.to_subtype
  by_cases hx : x.comp∈Set.range (fun i => (a i).comp)
  · have hy : y.comp∈Set.range (fun i => (a i).comp) := by
      by_contra hn
      simp [varProfileCode,hx,hn] at h
    simp only [varProfileCode,dite_eq_left hx,dite_eq_left hy] at h
    have h₁ := Prod.mk.inj (Option.some.inj h)
    have h₂ := Prod.mk.inj h₁.2
    have hc : x.comp=y.comp := congrArg Subtype.val h₁.1
    obtain ⟨σ,hσ,hfix,hAnon⟩ := varSameAnon hc h₂.2
    have hMark (d : F.dirs.D) (hd : d∈varNamedDirs a) :
        varMarker a d (x.coord d)=varMarker a d (y.coord d) := by
      have he := congrArg (fun f : Π₀ d : varNamedDirs a, VarMarker a d.val => f ⟨d,hd⟩) h₂.1
      simpa only [varNamedCode_apply] using he
    have hout (d : F.dirs.D) (hd : d∉varNamedDirs a) : σ d∉varNamedDirs a := by
      intro h'
      exact hd ((σ.injective (hfix _ h').symm) ▸ h')
    have hOld (i : ι) (d : F.dirs.D) (hd : d∉varNamedDirs a) :
        (a i).coord d=none := by
      by_contra hn
      exact hd (Set.mem_iUnion.mpr ⟨i,((a i).mem_support _).mpr hn⟩)
    have hZero (d : F.dirs.D) : x.coord d=none ↔ y.coord (σ d)=none := by
      by_cases hd : d∈varNamedDirs a
      · rw [hfix d hd,← varMarker_zero a d,← varMarker_zero a d,hMark d hd]
      · have he := hAnon d
        simp only [varAnonSupp,Finset.mem_filter,hd,hout d hd,not_false_eq_true,and_true] at he
        rw [x.mem_support,y.mem_support] at he
        exact not_iff_not.mp he
    have hEq (i : ι) (d : F.dirs.D) :
        x.coord d=(a i).coord d ↔ y.coord (σ d)=(a i).coord (σ d) := by
      by_cases hd : d∈varNamedDirs a
      · rw [hfix d hd]
        exact varMarker_eq_param a d i (hMark d hd)
      · rw [hOld i d hd,hOld i _ (hout d hd)]
        exact hZero d
    have hOldZero (i : ι) (d : F.dirs.D) :
        (a i).coord d=none ↔ (a i).coord (σ d)=none := by
      by_cases hd : d∈varNamedDirs a
      · rw [hfix d hd]
      · rw [hOld i d hd,hOld i _ (hout d hd)]
        exact iff_of_true rfl rfl
    have hOldEq (i j : ι) (d : F.dirs.D) :
        (a i).coord d=(a j).coord d ↔ (a i).coord (σ d)=(a j).coord (σ d) := by
      by_cases hd : d∈varNamedDirs a
      · rw [hfix d hd]
      · rw [hOld i d hd,hOld j d hd,hOld i _ (hout d hd),hOld j _ (hout d hd)]
        exact iff_of_true rfl rfl
    ext φ
    obtain ⟨n,b,ψ,hb,hψ⟩ := var_finite_unary_formula φ a
    rw [show φ∈varProfile a x ↔ VarRealizes F ψ (Fin.snoc b x) from hψ x,
      show φ∈varProfile a y ↔ VarRealizes F ψ (Fin.snoc b y) from hψ y]
    let j (i : Fin n) := Classical.choose (hb i)
    have hj (i : Fin n) : b i=a (j i) := Classical.choose_spec (hb i)
    obtain ⟨B,hB⟩ := varSnocPattern b hc σ hσ
      (fun i d => by rw [hj]; exact hOldZero (j i) d)
      (fun i k d => by rw [hj i,hj k]; exact hOldEq (j i) (j k) d)
      hZero (fun i d => by rw [hj]; exact hEq (j i) d) (3^qRank ψ)
    exact (hB.bf (enough_of_infinite _ hD _) (enough_of_infinite _ hD _)
      (enoughValues_of_infinite hA _) (enoughValues_of_infinite hA _)).realize_iff ψ le_rfl
  · have hy : y.comp∉Set.range (fun i => (a i).comp) := by
      intro hp
      simp [varProfileCode,hx,hp] at h
    ext φ
    obtain ⟨n,b,ψ,hb,hψ⟩ := var_finite_unary_formula φ a
    rw [show φ∈varProfile a x ↔ VarRealizes F ψ (Fin.snoc b x) from hψ x,
      show φ∈varProfile a y ↔ VarRealizes F ψ (Fin.snoc b y) from hψ y]
    apply varFiniteLocality hD hA ψ b
    · intro j h
      obtain ⟨i,hi⟩ := hb j
      exact hx ⟨i,by simpa only [← hi] using h.1⟩
    · intro j h
      obtain ⟨i,hi⟩ := hb j
      exact hy ⟨i,by simpa only [← hi] using h.1⟩

theorem countable_var_profiles [Nonempty F.dirs.C]
    (hD : ∀ c, (F.dirs.allowed c).Infinite)
    (hA : ∀ d, Infinite (F.alphabet d)) {ι : Type*} [Countable ι]
    (a : ι→VarVertex F) : (Set.range (varProfile a)).Countable := by
  let _ : Countable (varNamedDirs a) := (varNamedDirs_countable a).to_subtype
  let _ : Countable (Set.range (fun i => (a i).comp)) := (Set.countable_range _).to_subtype
  have : Countable (VarProfileCode a) := by unfold VarProfileCode; infer_instance
  let g (p : Set.range (varProfileCode a)) := varProfile a (Classical.choose p.2)
  have hg : Set.range (varProfile a) ⊆ Set.range g := by
    rintro p ⟨x,rfl⟩
    let px : Set.range (varProfileCode a) := ⟨varProfileCode a x,⟨x,rfl⟩⟩
    exact ⟨px,varProfileCode_eq hD hA a (Classical.choose_spec px.2)⟩
  exact (Set.countable_range g).mono hg

theorem unbounded_omega_stable
    (M : Type u) [Language.graph.Structure M] [M ⊨ unboundedLimitTheory]
    [Nonempty M] {ι : Type v} [Countable ι] (a : ι→M) :
    let _ : (constantsOn ι).Structure M := constantsOn.structure a
    Countable ((Language.graph[[ι]].completeTheory M).CompleteType Unit) := by
  let _ : (constantsOn ι).Structure M := constantsOn.structure a
  let T := Language.graph[[ι]].completeTheory M
  change Countable (T.CompleteType Unit)
  have hT : T.IsComplete := completeTheory.isComplete _ _
  obtain ⟨N,hsurj⟩ := simultaneous_type_realization hT
  let _ : Language.graph.Structure N := (Language.graph.lhomWithConstants ι).reduct N
  have hN : N ⊨ unboundedLimitTheory := by
    constructor
    intro φ hφ
    apply (LHom.realize_onSentence N (Language.graph.lhomWithConstants ι) φ).mp
    apply N.is_model.realize_of_mem
    change M ⊨ (Language.graph.lhomWithConstants ι).onSentence φ
    exact (LHom.realize_onSentence M (Language.graph.lhomWithConstants ι) φ).mpr
      (Theory.realize_sentence_of_mem _ hφ)
  obtain ⟨F,hF,hD,hA,⟨E⟩⟩ := (unbounded_model_classification N).mp hN
  let _ : Nonempty F.dirs.C := hF
  let _ : Language.graph.Structure (VarVertex F) := (varHamming F).structure
  let b (i : ι) : VarVertex F := E (Language.graph.con i : N)
  have hcount := countable_var_profiles hD hA b
  let _ : Countable (Set.range (varProfile b)) := hcount.to_subtype
  let f (p : T.CompleteType Unit) : Set.range (varProfile b) :=
    ⟨varProfile b (E (Classical.choose (hsurj p))),⟨_,rfl⟩⟩
  refine Function.Injective.countable (f:=f) ?_
  intro p p' he
  have hp : T.typeOf (fun _ : Unit => Classical.choose (hsurj p))=p :=
    Classical.choose_spec (hsurj p)
  have hp' : T.typeOf (fun _ : Unit => Classical.choose (hsurj p'))=p' :=
    Classical.choose_spec (hsurj p')
  have hprof := congrArg Subtype.val he
  apply SetLike.ext
  intro φ
  rw [← hp,← hp',Theory.CompleteType.mem_typeOf,Theory.CompleteType.mem_typeOf]
  let ψ : Language.graph.Formula (ι ⊕ Unit) :=
    BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm φ)
  have hpv (z : N) : ψ.Realize (fun i => Sum.elim (fun i => (Language.graph.con i : N)) (fun _ => z) i) ↔
      (Formula.equivSentence.symm φ).Realize (fun _ : Unit => z) := by
    exact BoundedFormula.realize_constantsVarsEquiv
  have hev (z : N) :
      ψ.Realize (Sum.elim b (fun _ : Unit => E z)) ↔
        (Formula.equivSentence.symm φ).Realize (fun _ : Unit => z) := by
    refine _root_.trans ?_ (hpv z)
    have he := StrongHomClass.realize_formula E ψ
      (v := Sum.elim (fun i => (Language.graph.con i : N)) (fun _ : Unit => z))
    have hEq : (E : N→VarVertex F) ∘
      Sum.elim (fun i => (Language.graph.con i : N)) (fun _ : Unit => z) =
      Sum.elim b (fun _ : Unit => E z) := by funext i; cases i <;> rfl
    rwa [hEq] at he
  rw [← hev,← hev]
  change ψ ∈ varProfile b (E (Classical.choose (hsurj p))) ↔
    ψ ∈ varProfile b (E (Classical.choose (hsurj p')))
  exact Iff.of_eq (congrArg (fun S : Set (Language.graph.Formula (ι ⊕ Unit)) => ψ∈S) hprof)

#print axioms varFiniteLocality
#print axioms varSnocPattern
#print axioms unbounded_omega_stable
end
end HammingLimit
