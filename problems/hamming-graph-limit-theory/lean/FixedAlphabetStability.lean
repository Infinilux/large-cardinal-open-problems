import FixedAlphabetLimit
import SimultaneousTypes
import Mathlib.ModelTheory.Definability
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Logic.Equiv.Fintype

/-!
Fixed alphabet, infinite directions: finite-parameter locality and type counting.
-/

namespace HammingLimit
open Set Function Finsupp FirstOrder FirstOrder.Language
open scoped Classical BigOperators
noncomputable section
universe u v w
variable {K : Type w} [AddCommGroup K] [Nontrivial K] {F : Frame.{u,v}}

def identityPatch (x : Vertex K F) (S : Finset F.D)
    (hS : ∀ d ∈ S, d ∈ F.allowed x.comp) : Patch x x :=
  ⟨S,S,id,id,hS,hS,fun _ h => ⟨h,rfl⟩,fun _ h => ⟨h,rfl⟩⟩

omit [Nontrivial K] in
theorem good_self (r : ℕ) {n : ℕ} (a : Fin n → Vertex K F) :
    ∃ B, Good r B a a := by
  let S (i : Fin n) : Finset F.D :=
    (Finset.univ.filter fun j => Close r (a i) (a j)).biUnion
      fun j => ((a j).coord-(a i).coord).support
  refine ⟨∑ i, (S i).card,fun i => ?_⟩
  have hS : ∀ d ∈ S i, d∈F.allowed (a i).comp := by
    intro d hd
    obtain ⟨j,hj,hd'⟩ := Finset.mem_biUnion.mp hd
    exact diff_allowed (Finset.mem_filter.mp hj).2.1.symm d hd'
  let P := identityPatch (a i) (S i) hS
  refine ⟨P,Finset.single_le_sum (f := fun i => (S i).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i),?_⟩
  intro j
  refine ⟨Iff.rfl,fun hj => ?_⟩
  have hs : ((a j).coord-(a i).coord).support ⊆ S i := by
    intro d hd
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hd⟩
  exact ⟨hj.1.symm,hj.1.symm,hs,hs,fun _ _ => rfl⟩

omit [Nontrivial K] in
theorem good_snoc_far [Nonempty F.D] {n r B : ℕ} {a : Fin n → Vertex K F}
    (h : Good r B a a) {x y : Vertex K F}
    (hx : ∀ i, ¬Close r (a i) x) (hy : ∀ i, ¬Close r (a i) y) :
    Good r B (Fin.snoc a x) (Fin.snoc a y) := by
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last,Fin.snoc_last]
    let P := Patch.empty x y
    refine ⟨P,by change 0 ≤ B; omega,fun j => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last]
      exact ⟨Iff.intro (fun _ => close_refl _ _) (fun _ => close_refl _ _),fun _ => P.matches_self⟩
    · simp only [Fin.snoc_castSucc]
      exact ⟨⟨fun h => False.elim (hx j (close_symm h)),fun h => False.elim (hy j (close_symm h))⟩,
        fun h => False.elim (hx j (close_symm h))⟩
  · rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
    obtain ⟨P,hB,hP⟩ := h i
    refine ⟨P,hB,fun j => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last]
      exact ⟨⟨fun h => False.elim (hx i h),fun h => False.elim (hy i h)⟩,
        fun h => False.elim (hx i h)⟩
    · simpa only [Fin.snoc_castSucc] using hP j

/-- Truth of a finite-parameter unary formula is uniform sufficiently far
from the marked parameters, in every infinite-direction frame. -/
theorem finite_parameter_locality [Nonempty F.C]
    (hInf : ∀ c, (F.allowed c).Infinite) {n : ℕ}
    (φ : Language.graph.BoundedFormula Empty (n+1))
    (a : Fin n → Vertex K F) {x y : Vertex K F}
    (hx : ∀ i, ¬Close (3^qRank φ) (a i) x)
    (hy : ∀ i, ¬Close (3^qRank φ) (a i) y) :
    Realizes F K φ (Fin.snoc a x) ↔ Realizes F K φ (Fin.snoc a y) := by
  obtain ⟨c⟩ := ‹Nonempty F.C›
  have : Nonempty F.D := Nonempty.map Subtype.val (hInf c).nonempty.to_subtype
  obtain ⟨B,hB⟩ := good_self (3^qRank φ) a
  exact (good_snoc_far hB hx hy).bf (enough_of_infinite F hInf _)
    (enough_of_infinite F hInf _) |>.realize_iff φ le_rfl

omit [Nontrivial K] in
/-- A variable formula is converted, without losing any parameters, into
the bound-variable syntax used by the finite back-and-forth proof. -/
theorem finite_parameter_conversion {ι : Type*} [Fintype ι]
    (φ : Language.graph.Formula ι) (a : ι → Vertex K F) :
    let e := Fintype.equivFin ι
    let ψ := BoundedFormula.relabel (β := Empty) Sum.inr (φ.relabel e)
    Realizes F K ψ (a ∘ e.symm) ↔
      @Formula.Realize Language.graph _ (hammingGraph K F).structure _ φ a := by
  let _ : Language.graph.Structure (Vertex K F) := (hammingGraph K F).structure
  dsimp only
  rw [Realizes,Formula.realize_relabel_sumInr,Formula.realize_relabel]
  rw [show (a ∘ (Fintype.equivFin ι).symm) ∘ (Fintype.equivFin ι) = a from by funext i; simp]

omit [Nontrivial K] in
theorem finite_unary_formula {ι : Type*} (φ : Language.graph.Formula (ι ⊕ Unit))
    (a : ι → Vertex K F) :
    ∃ n : ℕ, ∃ b : Fin n → Vertex K F,
      ∃ ψ : Language.graph.BoundedFormula Empty (n+1),
        (∀ j, ∃ i, b j = a i) ∧
        ∀ x : Vertex K F,
          @Formula.Realize Language.graph _ (hammingGraph K F).structure _
            φ (Sum.elim a (fun _ => x)) ↔ Realizes F K ψ (Fin.snoc b x) := by
  let _ : Language.graph.Structure (Vertex K F) := (hammingGraph K F).structure
  let S := φ.freeVarFinset.toLeft
  let n := S.card
  let e : (↑S : Type _) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [n])
  let f : φ.freeVarFinset → Fin (n+1) := fun p =>
    match h : p.1 with
    | .inl i => (e ⟨i,Finset.mem_toLeft.mpr (h ▸ p.2)⟩).castSucc
    | .inr _ => Fin.last n
  let b : Fin n → Vertex K F := fun j => a (e.symm j).1
  let ψ := BoundedFormula.relabel (β := Empty) Sum.inr (φ.restrictFreeVar f)
  refine ⟨n,b,ψ,fun j => ⟨(e.symm j).1,rfl⟩,fun x => ?_⟩
  rw [Realizes,Formula.realize_relabel_sumInr]
  rw [Formula.Realize,Formula.Realize]
  apply (BoundedFormula.realize_restrictFreeVar _ ?_).symm
  rintro ⟨p,hp⟩
  cases p with
  | inl i => simp [f,b]
  | inr j => simp [f]

/-- A coordinate permutation acting on one component, with all other
components fixed. -/
def framePermFun (c : F.C) (σ : Equiv.Perm F.D)
    (hσ : ∀ d, d∈F.allowed c ↔ σ d∈F.allowed c)
    (x : Vertex K F) : Vertex K F :=
  if hc : x.comp=c then
    ⟨x.comp,Finsupp.domCongr σ x.coord,by
      intro d hd
      have hn : x.coord (σ.symm d) ≠ 0 := by
        simpa only [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply] using hd
      have h := (hσ (σ.symm d)).mp (hc ▸ x.valid _ hn)
      simpa [hc] using h⟩
  else x

omit [Nontrivial K] in
theorem framePermFun_comp (c : F.C) (σ : Equiv.Perm F.D)
    (hσ : ∀ d, d∈F.allowed c ↔ σ d∈F.allowed c) (x : Vertex K F) :
    (framePermFun c σ hσ x).comp=x.comp := by
  by_cases h : x.comp=c <;> simp [framePermFun,h]

omit [Nontrivial K] in
theorem framePermFun_coord (c : F.C) (σ : Equiv.Perm F.D)
    (hσ : ∀ d, d∈F.allowed c ↔ σ d∈F.allowed c) (x : Vertex K F) (d : F.D) :
    (framePermFun c σ hσ x).coord d = if x.comp=c then x.coord (σ.symm d) else x.coord d := by
  by_cases h : x.comp=c
  · simp [framePermFun,h,Finsupp.equivMapDomain_apply]
  · simp [framePermFun,h]

omit [Nontrivial K] in
theorem inverse_framePermFun (c : F.C) (σ : Equiv.Perm F.D)
    (hσ : ∀ d, d∈F.allowed c ↔ σ d∈F.allowed c)
    (hτ : ∀ d, d∈F.allowed c ↔ σ.symm d∈F.allowed c) (x : Vertex K F) :
    framePermFun c σ.symm hτ (framePermFun c σ hσ x)=x := by
  refine Vertex.ext' (by simp [framePermFun_comp]) ?_
  apply Finsupp.ext
  intro d
  simp [framePermFun_coord,framePermFun_comp]
  split <;> simp

def framePermEquiv (c : F.C) (σ : Equiv.Perm F.D)
    (hσ : ∀ d, d∈F.allowed c ↔ σ d∈F.allowed c) :
    Vertex K F ≃ Vertex K F :=
  let hτ : ∀ d, d∈F.allowed c ↔ σ.symm d∈F.allowed c := fun d => by
    simpa using (hσ (σ.symm d)).symm
  ⟨framePermFun c σ hσ,framePermFun c σ.symm hτ,
    inverse_framePermFun c σ hσ hτ, inverse_framePermFun c σ.symm hτ hσ⟩

omit [Nontrivial K] in
theorem framePerm_adj (c : F.C) (σ : Equiv.Perm F.D)
    (hσ : ∀ d, d∈F.allowed c ↔ σ d∈F.allowed c) (x y : Vertex K F) :
    (hammingGraph K F).Adj x y ↔
      (hammingGraph K F).Adj (framePermEquiv c σ hσ x) (framePermEquiv c σ hσ y) := by
  change x.comp=y.comp ∧ dist x y=1 ↔
    (framePermFun c σ hσ x).comp=(framePermFun c σ hσ y).comp ∧
    dist (framePermFun c σ hσ x) (framePermFun c σ hσ y)=1
  rw [framePermFun_comp,framePermFun_comp]
  apply and_congr_right
  intro hxy
  by_cases hx : x.comp=c
  · have hy : y.comp=c := hxy.symm.trans hx
    simp only [framePermFun,dite_eq_left hx,dite_eq_left hy,dist]
    have hS : (Finsupp.domCongr σ (x.coord-y.coord)).support = (x.coord-y.coord).support.map σ.toEmbedding := by
      ext d
      simp [Finsupp.mem_support_iff,Finsupp.equivMapDomain_apply]
    rw [← map_sub,hS,Finset.card_map]
  · have hy : y.comp≠c := fun h => hx (hxy.trans h)
    simp [framePermFun,hx,hy]

omit [Nontrivial K] in
theorem framePerm_fixed (c : F.C) (σ : Equiv.Perm F.D)
    (hσ : ∀ d, d∈F.allowed c ↔ σ d∈F.allowed c) (x : Vertex K F)
    (hfix : ∀ d∈x.coord.support, σ d=d) :
    framePermEquiv c σ hσ x=x := by
  change framePermFun c σ hσ x=x
  refine Vertex.ext' (framePermFun_comp c σ hσ x) ?_
  apply Finsupp.ext
  intro d
  rw [framePermFun_coord]
  by_cases hc : x.comp=c
  · rw [ite_eq_left hc]
    by_cases hd : d∈x.coord.support
    · rw [show σ.symm d=d from σ.symm_apply_eq.mpr (hfix d hd).symm]
    · have hd' : σ.symm d∉x.coord.support := by
        intro hs
        apply hd
        have he : d=σ.symm d := by simpa using hfix _ hs
        rwa [he]
      rw [Finsupp.notMem_support_iff.mp hd',Finsupp.notMem_support_iff.mp hd]
  · rw [ite_eq_right hc]

/-- Outside all components represented by the parameters there is only
one possible unary formula profile. -/
theorem unnamed_components_same_type [Nonempty F.C]
    (hInf : ∀ c, (F.allowed c).Infinite) {ι : Type*}
    (a : ι→Vertex K F) {x y : Vertex K F}
    (hx : ∀ i, (a i).comp≠x.comp) (hy : ∀ i, (a i).comp≠y.comp)
    (φ : Language.graph.Formula (ι ⊕ Unit)) :
    @Formula.Realize Language.graph _ (hammingGraph K F).structure _
      φ (Sum.elim a (fun _ => x)) ↔
    @Formula.Realize Language.graph _ (hammingGraph K F).structure _
      φ (Sum.elim a (fun _ => y)) := by
  obtain ⟨n,b,ψ,hb,hψ⟩ := finite_unary_formula φ a
  rw [hψ,hψ]
  apply finite_parameter_locality hInf ψ b
  · intro j h
    obtain ⟨i,hi⟩ := hb j
    exact hx i (hi ▸ h.1)
  · intro j h
    obtain ⟨i,hi⟩ := hb j
    exact hy i (hi ▸ h.1)

def namedDirs {ι : Type*} (a : ι→Vertex K F) : Set F.D :=
  ⋃ i, (↑(a i).coord.support : Set F.D)

omit [Nontrivial K] in
theorem namedDirs_countable {ι : Type*} [Countable ι] (a : ι→Vertex K F) :
    (namedDirs a).Countable :=
  Set.countable_iUnion fun i => ((a i).coord.support).countable_toSet

def anonSupp (S : Set F.D) (x : Vertex K F) : Finset F.D :=
  x.coord.support.filter fun d => d∉S

def anonEnum (S : Set F.D) (x : Vertex K F) : Fin (anonSupp S x).card ≃ ↑(anonSupp S x) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

def anonCodes (S : Set F.D) (x : Vertex K F) : List K :=
  List.ofFn fun i : Fin (anonSupp S x).card => x.coord (anonEnum S x i).1

omit [Nontrivial K] in
/-- A finite pairing of the unnamed nonzero coordinates induces a
permutation fixing all named directions. -/
theorem same_coord_code {S : Set F.D} {x y : Vertex K F}
    (hc : x.comp=y.comp)
    (hS : ∀ d∈S, x.coord d = y.coord d)
    (hCode : anonCodes S x=anonCodes S y) :
    ∃ σ : Equiv.Perm F.D,
      (∀ d, d∈F.allowed x.comp ↔ σ d∈F.allowed x.comp) ∧
      (∀ d∈S, σ d=d) ∧
      Finsupp.domCongr σ x.coord=y.coord := by
  let sx := anonSupp S x
  let sy := anonSupp S y
  have hn : sx.card=sy.card := by
    simpa [anonCodes,sx,sy] using congrArg List.length hCode
  let W : Set F.D := F.allowed x.comp \ S
  let fx (i : Fin sx.card) : W :=
    ⟨(anonEnum S x i).1, by
      have hm := Finset.mem_filter.mp (anonEnum S x i).2
      exact ⟨x.valid _ (Finsupp.mem_support_iff.mp hm.1),hm.2⟩⟩
  let fy (i : Fin sx.card) : W :=
    ⟨(anonEnum S y (Fin.cast hn i)).1, by
      have hm := Finset.mem_filter.mp (anonEnum S y (Fin.cast hn i)).2
      exact ⟨hc.symm ▸ y.valid _ (Finsupp.mem_support_iff.mp hm.1),hm.2⟩⟩
  have hfx : Injective fx := fun i j he =>
    (anonEnum S x).injective (Subtype.ext (congrArg (fun z : W => z.val) he))
  have hfy : Injective fy := fun i j he =>
    (Fin.cast_injective hn) ((anonEnum S y).injective (Subtype.ext (congrArg (fun z : W => z.val) he)))
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair fx fy hfx hfy
  let σ : Equiv.Perm F.D := τ.extendDomain (Equiv.refl W)
  have hin (d : F.D) (hd : d∈W) : σ d=(τ ⟨d,hd⟩).1 :=
    τ.extendDomain_apply_subtype (Equiv.refl W) hd
  have hout (d : F.D) (hd : d∉W) : σ d=d :=
    τ.extendDomain_apply_not_subtype (Equiv.refl W) hd
  have hall (d : F.D) : d∈F.allowed x.comp ↔ σ d∈F.allowed x.comp := by
    by_cases hd : d∈W
    · rw [hin d hd]
      exact iff_of_true hd.1 (τ ⟨d,hd⟩).2.1
    · rw [hout d hd]
  have hfix (d : F.D) (hd : d∈S) : σ d=d := hout d (fun h => h.2 hd)
  refine ⟨σ,hall,hfix,?_⟩
  have hpair (i : Fin sx.card) : σ (fx i).1=(fy i).1 := by
    rw [hin _ (fx i).2,hτ]
  have hvalues (i : Fin sx.card) : x.coord (fx i).1 = y.coord (fy i).1 := by
    have he := congrArg (fun l : List K => l[i.val]?) hCode
    have hx : i.val < (anonSupp S x).card := i.isLt
    have hy : i.val < (anonSupp S y).card := hn ▸ i.isLt
    simp only [anonCodes,List.getElem?_ofFn,dite_eq_left hx,dite_eq_left hy,Option.some.injEq] at he
    change x.coord (anonEnum S x i).1 = y.coord (anonEnum S y (Fin.cast hn i)).1
    rw [show Fin.cast hn i = (⟨i.val,hy⟩ : Fin (anonSupp S y).card) from Fin.ext rfl]
    exact he
  have hrx : ∀ d∈sx, ∃ i, (fx i).1=d := by
    intro d hd
    refine ⟨(anonEnum S x).symm ⟨d,hd⟩,?_⟩
    simp [fx]
  have hry : ∀ d∈sy, ∃ i, (fy i).1=d := by
    intro d hd
    refine ⟨Fin.cast hn.symm ((anonEnum S y).symm ⟨d,hd⟩),?_⟩
    simp [fy]
  apply Finsupp.ext
  intro d
  rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
  by_cases hd : d∈S
  · rw [show σ.symm d=d from σ.symm_apply_eq.mpr (hfix d hd).symm]
    exact hS d hd
  · by_cases hy : d∈y.coord.support
    · obtain ⟨i,hi⟩ := hry d (Finset.mem_filter.mpr ⟨hy,hd⟩)
      have he : σ.symm d=(fx i).1 := σ.symm_apply_eq.mpr ((hpair i).trans hi).symm
      rw [he,← hi]
      exact hvalues i
    · rw [Finsupp.notMem_support_iff.mp hy]
      apply Finsupp.notMem_support_iff.mp
      intro hx
      have hnS : σ.symm d∉S := by
        intro h
        have he : d=σ.symm d := by simpa using hfix _ h
        exact hd (he.symm ▸ h)
      obtain ⟨i,hi⟩ := hrx _ (Finset.mem_filter.mpr ⟨hx,hnS⟩)
      have he : (fy i).1=d := by
        rw [← hpair i,hi,σ.apply_symm_apply]
      exact hy (he ▸ (Finset.mem_filter.mp (anonEnum S y (Fin.cast hn i)).2).1)

def UnaryProfile {ι : Type*} (a : ι→Vertex K F) (x : Vertex K F) :
    Set (Language.graph.Formula (ι ⊕ Unit)) :=
  {φ | @Formula.Realize Language.graph _ (hammingGraph K F).structure _
    φ (Sum.elim a (fun _ => x))}

def ProfileCode {ι : Type*} (a : ι→Vertex K F) : Type (max u v w) :=
  Option (Set.range (fun i => (a i).comp) × ((namedDirs a) →₀ K) × List K)

def profileCode {ι : Type*} (a : ι→Vertex K F) (x : Vertex K F) : ProfileCode a :=
  if hc : x.comp∈Set.range (fun i => (a i).comp) then
    some (⟨x.comp,hc⟩,Finsupp.subtypeDomain (·∈namedDirs a) x.coord,anonCodes (namedDirs a) x)
  else none

theorem profileCode_determines_profile [Nonempty F.C]
    (hInf : ∀ c, (F.allowed c).Infinite) {ι : Type*}
    (a : ι→Vertex K F) {x y : Vertex K F} (h : profileCode a x=profileCode a y) :
    UnaryProfile a x=UnaryProfile a y := by
  by_cases hx : x.comp∈Set.range (fun i => (a i).comp)
  · have hy : y.comp∈Set.range (fun i => (a i).comp) := by
      by_contra hn
      simp [profileCode,hx,hn] at h
    simp [profileCode,hx,hy] at h
    have h₁ := Prod.mk.inj (Option.some.inj h)
    have h₂ := Prod.mk.inj h₁.2
    have hc : x.comp=y.comp := congrArg Subtype.val h₁.1
    have hv (d : F.D) (hd : d∈namedDirs a) : x.coord d=y.coord d :=
      congrArg (fun f : (namedDirs a) →₀ K => f ⟨d,hd⟩) h₂.1
    obtain ⟨σ,hσ,hfix,hcoords⟩ := same_coord_code hc hv h₂.2
    let e : Vertex K F ≃ Vertex K F := framePermEquiv x.comp σ hσ
    have he : e x=y := by
      change framePermFun x.comp σ hσ x=y
      refine Vertex.ext' ((framePermFun_comp _ _ _ _).trans hc) ?_
      simp only [framePermFun]
      exact hcoords
    have hfixed (i : ι) : e (a i)=a i :=
      framePerm_fixed _ _ _ _ fun d hd => hfix d (Set.mem_iUnion.mpr ⟨i,hd⟩)
    let _ : Language.graph.Structure (Vertex K F) := (hammingGraph K F).structure
    let E := graphFOEquiv (hammingGraph K F) (hammingGraph K F) e (framePerm_adj _ _ _)
    ext φ
    change φ.Realize (Sum.elim a (fun _ => x)) ↔ φ.Realize (Sum.elim a (fun _ => y))
    have hEq : (E : Vertex K F→Vertex K F) ∘ Sum.elim a (fun _ : Unit => x) =
      Sum.elim a (fun _ => y) := by
      funext t
      cases t with
      | inl i => exact hfixed i
      | inr i => exact he
    exact (StrongHomClass.realize_formula E φ).symm.trans (by rw [hEq])
  · have hy : y.comp∉Set.range (fun i => (a i).comp) := by
      intro hp
      simp [profileCode,hx,hp] at h
    ext φ
    exact unnamed_components_same_type hInf a
      (fun i hi => hx ⟨i,hi⟩) (fun i hi => hy ⟨i,hi⟩) φ

/-- The realized one-variable formula profiles over any countable
parameter family in any model-frame form a countable set. -/
theorem countable_realized_profiles [Countable K] [Nonempty F.C]
    (hInf : ∀ c, (F.allowed c).Infinite) {ι : Type*} [Countable ι]
    (a : ι→Vertex K F) : (Set.range (UnaryProfile a)).Countable := by
  let _ : Countable (namedDirs a) := (namedDirs_countable a).to_subtype
  let _ : Countable (Set.range (fun i => (a i).comp)) := (Set.countable_range _).to_subtype
  have : Countable (ProfileCode a) := by unfold ProfileCode; infer_instance
  let g (p : Set.range (profileCode a)) : Set (Language.graph.Formula (ι ⊕ Unit)) :=
    UnaryProfile a (Classical.choose p.2)
  have hg : Set.range (UnaryProfile a) ⊆ Set.range g := by
    rintro p ⟨x,rfl⟩
    let px : Set.range (profileCode a) := ⟨profileCode a x,⟨x,rfl⟩⟩
    refine ⟨px,?_⟩
    exact profileCode_determines_profile hInf a (Classical.choose_spec px.2)
  exact (Set.countable_range g).mono hg

/-- Actual omega-stability, not just a bound on types already realized:
the base theory is expanded by an arbitrary countable parameter family,
and the set of all Mathlib complete one-types is countable. Compactness
produces a single model realizing every such type. -/
theorem fixed_q_omega_stable (q : ℕ) [Fact (1<q)]
    (M : Type u) [Language.graph.Structure M] [M ⊨ limitTheory (ZMod q)]
    [Nonempty M] {ι : Type v} [Countable ι] (a : ι→M) :
    let _ : (constantsOn ι).Structure M := constantsOn.structure a
    Countable ((Language.graph[[ι]].completeTheory M).CompleteType Unit) := by
  let _ : (constantsOn ι).Structure M := constantsOn.structure a
  let T := Language.graph[[ι]].completeTheory M
  change Countable (T.CompleteType Unit)
  have hT : T.IsComplete := completeTheory.isComplete _ _
  obtain ⟨N,hsurj⟩ := simultaneous_type_realization hT
  let _ : Language.graph.Structure N := (Language.graph.lhomWithConstants ι).reduct N
  have hN : N ⊨ limitTheory (ZMod q) := by
    constructor
    intro φ hφ
    apply (LHom.realize_onSentence N (Language.graph.lhomWithConstants ι) φ).mp
    apply N.is_model.realize_of_mem
    change M ⊨ (Language.graph.lhomWithConstants ι).onSentence φ
    exact (LHom.realize_onSentence M (Language.graph.lhomWithConstants ι) φ).mpr
      (Theory.realize_sentence_of_mem _ hφ)
  obtain ⟨F,hF,hInf,⟨E⟩⟩ := (fixed_q_model_classification q N).mp hN
  let _ : Nonempty F.C := hF
  let _ : Language.graph.Structure (Vertex (ZMod q) F) := (hammingGraph (ZMod q) F).structure
  let b (i : ι) : Vertex (ZMod q) F := E (Language.graph.con i : N)
  have hcount := countable_realized_profiles hInf b
  let _ : Countable (Set.range (UnaryProfile b)) := hcount.to_subtype
  let f (p : T.CompleteType Unit) : Set.range (UnaryProfile b) :=
    ⟨UnaryProfile b (E (Classical.choose (hsurj p))),⟨_,rfl⟩⟩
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
    have hEq : (E : N→Vertex (ZMod q) F) ∘
      Sum.elim (fun i => (Language.graph.con i : N)) (fun _ : Unit => z) =
      Sum.elim b (fun _ : Unit => E z) := by funext i; cases i <;> rfl
    rwa [hEq] at he
  rw [← hev,← hev]
  change ψ ∈ UnaryProfile b (E (Classical.choose (hsurj p))) ↔
    ψ ∈ UnaryProfile b (E (Classical.choose (hsurj p')))
  exact Iff.of_eq (congrArg (fun S : Set (Language.graph.Formula (ι ⊕ Unit)) => ψ∈S) hprof)

#print axioms fixed_q_omega_stable
#print axioms countable_realized_profiles
#print axioms finite_unary_formula
#print axioms finite_parameter_locality
#print axioms finite_parameter_conversion
end
end HammingLimit
