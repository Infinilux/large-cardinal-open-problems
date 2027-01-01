/-
整题形式化（§1–§2，已有）：原文 adjacent-math/left-hausdorff/paper/IsometriesAndDirectedGeodesics.md
《Isometries of compact subsets with the left Hausdorff distance》。

整题覆盖（三文件完整一套）：
- 本文件：§1 定向等距群同构 groupIso（Isom(X) ≃* Isom(K(X),h)）、
  §2 双点集不对称 doubleton_asymmetry（h 非分离，Finsler 解释失败的数值核心）。
- LhInterp.lean：§3 有向常速插值 K_t（kt_directed）与 a≥h(B,A) 时
  连续插值 C_t（ct_directed，Arzelà–Ascoli）。
- LhMinkowski.lean：§4 Minkowski 段两向精确距离与 H 公式（mt_directed）。

不在范围：§1 末尾 E(2)/O(3)/Isom(H²) 具体识别是引用已知分类的注记、
非原文所证，未形式化。§2 中「Finsler 距离须分离」是引用源文定义的论述，
此处形式化其数值核心（h({x},{x,y})=0 而反向为 d(x,y)>0）。
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Group.Subgroup.Defs

namespace LeftHausdorff
open Set TopologicalSpace
open scoped ENNReal

variable {X : Type*} [MetricSpace X]


/-- Nonempty compact subsets of the indicated metric space. -/
structure K (X : Type*) [MetricSpace X] where
  carrier : Set X
  isCompact : IsCompact carrier
  nonempty : carrier.Nonempty

instance : Coe (K X) (Set X) := ⟨K.carrier⟩
instance : Membership X (K X) := ⟨fun A x => x∈ (A : Set X)⟩
instance : LE (K X) := ⟨fun A B => (A : Set X) ⊆ (B : Set X)⟩
instance : Singleton X (K X) := ⟨fun x => ⟨{x},isCompact_singleton,Set.singleton_nonempty x⟩⟩

namespace K

@[ext] theorem ext {A B : K X} (h : (A : Set X) = (B : Set X)) : A=B := by
  cases A; cases B; cases h; rfl

theorem subset_antisymm {A B : K X} (h : A≤B) (h' : B≤A) : A=B :=
  ext (Set.Subset.antisymm h h')

@[simp] theorem coe_singleton (x : X) : (({x} : K X) : Set X) = {x} := rfl

theorem singleton_injective : Function.Injective ({·} : X → K X) := by
  intro x y h
  have he := congrArg K.carrier h
  exact Set.singleton_injective he

theorem singleton_inj {x y : X} : ({x} : K X) = {y} ↔ x=y :=
  singleton_injective.eq_iff

theorem singleton_le_iff {x : X} {A : K X} : ({x} : K X)≤A ↔ x∈A :=
  Set.singleton_subset_iff

def map (A : K X) (f : X → X) (hf : Continuous f) : K X :=
  ⟨f '' A.carrier, A.isCompact.image hf, A.nonempty.image f⟩

theorem coe_map (f : X → X) (hf : Continuous f) (A : K X) :
    (A.map f hf : Set X) = f '' (A : Set X) := rfl

theorem map_singleton (f : X → X) (hf : Continuous f) (x : X) :
    ({x} : K X).map f hf = {f x} := by
  apply ext
  simp [coe_map]

end K


noncomputable def directedEDist (A B : K X) : ℝ≥0∞ :=
  ⨆ a ∈ (A : Set X), Metric.infEDist a (B : Set X)

noncomputable def directedDist (A B : K X) : ℝ :=
  (directedEDist A B).toReal

theorem directedEDist_ne_top (A B : K X) : directedEDist A B ≠ ⊤ := by
  have hf := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    A.nonempty B.nonempty A.isCompact.isBounded B.isCompact.isBounded
  have h : directedEDist A B ≤ Metric.hausdorffEDist (A : Set X) (B : Set X) := le_sup_left
  exact ne_top_of_le_ne_top hf h

theorem directed_eq_zero (A B : K X) :
    directedDist A B = 0 ↔ A ≤ B := by
  rw [directedDist, ENNReal.toReal_eq_zero_iff]
  simp only [directedEDist_ne_top,or_false]
  simp only [directedEDist,ENNReal.iSup_eq_zero]
  constructor
  · intro h x hx
    have hc := Metric.mem_closure_iff_infEDist_zero.mpr (h x hx)
    rwa [B.isCompact.isClosed.closure_eq] at hc
  · intro h x hx
    exact Metric.infEDist_zero_of_mem (h hx)

theorem directed_singletons (x y : X) :
    directedDist ({x} : K X) {y} = dist x y := by
  simp [directedDist,directedEDist,Metric.infEDist_singleton,dist_edist]

/-- The subgroup of permutations of the entire nonempty compact hyperspace
that preserve the ordered directed distance. -/
def Group (X : Type*) [MetricSpace X] : Subgroup (Equiv.Perm (K X)) where
  carrier := {F | ∀ A B, directedDist (F A) (F B) = directedDist A B}
  one_mem' := by intro A B; rfl
  mul_mem' := by
    intro f g hf hg A B
    change directedDist (f (g A)) (f (g B)) = _
    rw [hf,hg]
  inv_mem' := by
    intro f hf A B
    have h : directedDist (f (f.symm A)) (f (f.symm B)) =
        directedDist (f.symm A) (f.symm B) := hf _ _
    simpa using h.symm

theorem preserve (F : Group X) (A B : K X) :
    directedDist (F.1 A) (F.1 B) = directedDist A B := F.2 A B

theorem order_iff (F : Group X) (A B : K X) :
    F.1 A ≤ F.1 B ↔ A ≤ B := by
  rw [← directed_eq_zero, ← directed_eq_zero A B, preserve]

def Minimal (A : K X) : Prop := ∀ B : K X, B≤A → B=A

theorem minimal_iff_singleton (A : K X) :
    Minimal A ↔ ∃ x : X, A={x} := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := A.nonempty
    exact ⟨x,(h {x} (K.singleton_le_iff.mpr hx)).symm⟩
  · rintro ⟨x,rfl⟩ B hB
    obtain ⟨b,hb⟩ := B.nonempty
    have hbx : b=x := hB hb
    have hx : x∈B := hbx ▸ hb
    exact K.subset_antisymm hB (K.singleton_le_iff.mpr hx)

private theorem singleton_image (F : Group X) (x : X) :
    ∃ y : X, F.1 {x}={y} := by
  apply (minimal_iff_singleton _).mp
  intro A hA
  obtain ⟨B,rfl⟩ := F.1.surjective A
  have hb : B ≤ ({x} : K X) := (order_iff F _ _).mp hA
  have he := (minimal_iff_singleton ({x} : K X)).mpr ⟨x,rfl⟩ B hb
  exact congrArg F.1 he

private noncomputable def pointMap (F : Group X) (x : X) : X :=
  Classical.choose (singleton_image F x)

private theorem pointMap_spec (F : Group X) (x : X) :
    F.1 {x}={pointMap F x} := Classical.choose_spec (singleton_image F x)

private theorem pointMap_bijective (F : Group X) : Function.Bijective (pointMap F) := by
  constructor
  · intro x y he
    apply K.singleton_injective
    apply F.1.injective
    rw [pointMap_spec,pointMap_spec,he]
  · intro y
    obtain ⟨x,hx⟩ := singleton_image F⁻¹ y
    have hh := congrArg (fun A => F.1 A) hx
    change F.1 (F.1.symm {y}) = F.1 {x} at hh
    rw [Equiv.apply_symm_apply,pointMap_spec] at hh
    exact ⟨x, (K.singleton_inj.mp hh).symm⟩

/-- Restrict a directed hyperspace isometry to the singletons. -/
noncomputable def toBase (F : Group X) : X ≃ᵢ X where
  toEquiv := Equiv.ofBijective (pointMap F) (pointMap_bijective F)
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro x y
    change dist (pointMap F x) (pointMap F y) = dist x y
    rw [← directed_singletons,← directed_singletons x y,← pointMap_spec,← pointMap_spec,preserve]

theorem image_from_base (F : Group X) (A : K X) :
    (F.1 A : Set X) = (toBase F) '' (A : Set X) := by
  ext z
  obtain ⟨x,rfl⟩ := (toBase F).surjective z
  change pointMap F x ∈ F.1 A ↔ pointMap F x ∈ pointMap F '' (A : Set X)
  have hm : pointMap F x ∈ F.1 A ↔ x∈A := by
    rw [← K.singleton_le_iff, ← pointMap_spec, order_iff,
      K.singleton_le_iff]
  rw [hm]
  constructor
  · intro h
    exact ⟨x,h,rfl⟩
  · rintro ⟨y,hy,he⟩
    exact (pointMap_bijective F).1 he ▸ hy

theorem map_directedEDist (f : X ≃ᵢ X) (A B : K X) :
    directedEDist (A.map f f.continuous) (B.map f f.continuous) = directedEDist A B := by
  simp only [directedEDist,K.coe_map, iSup_image,Metric.infEDist_image f.isometry]

private noncomputable def liftPerm (f : X ≃ᵢ X) : Equiv.Perm (K X) where
  toFun A := A.map f f.continuous
  invFun A := A.map f.symm f.symm.continuous
  left_inv A := by
    ext x
    change x ∈ ((A.map f f.continuous).map f.symm f.symm.continuous : Set X) ↔ x∈(A : Set X)
    simp [K.coe_map,Set.image_image]
  right_inv A := by
    ext x
    change x ∈ ((A.map f.symm f.symm.continuous).map f f.continuous : Set X) ↔ x∈(A : Set X)
    simp [K.coe_map,Set.image_image]

/-- Every base isometry acts by direct image on nonempty compact sets. -/
noncomputable def ofBase (f : X ≃ᵢ X) : Group X :=
  ⟨liftPerm f,fun A B => congrArg ENNReal.toReal (map_directedEDist f A B)⟩

@[simp] theorem ofBase_image (f : X ≃ᵢ X) (A : K X) :
    ((ofBase f).1 A : Set X) = f '' (A : Set X) := rfl

private theorem of_to (F : Group X) : ofBase (toBase F) = F := by
  apply Subtype.ext
  apply Equiv.ext
  intro A
  apply K.ext
  rw [ofBase_image,image_from_base]

private theorem to_of (f : X ≃ᵢ X) : toBase (ofBase f) = f := by
  apply IsometryEquiv.ext
  intro x
  change pointMap (ofBase f) x=f x
  apply K.singleton_injective
  change ({pointMap (ofBase f) x} : K X) = {f x}
  rw [← pointMap_spec]
  exact K.map_singleton f f.continuous x

/-- Natural isomorphism from the base isometry group to the entire
directed hyperspace isometry group. Preserves actual composition. -/
noncomputable def groupIso (X : Type*) [MetricSpace X] :
    (X ≃ᵢ X) ≃* Group X where
  toFun := ofBase
  invFun := toBase
  left_inv := to_of
  right_inv := of_to
  map_mul' f g := by
    apply Subtype.ext
    apply Equiv.ext
    intro A
    apply K.ext
    change ((ofBase (f*g)).1 A : Set X) = ((ofBase f).1 ((ofBase g).1 A) : Set X)
    simp [Set.image_image]


/-- The supremum used in the definition is the attained real maximum
from the usual left Hausdorff formula. -/
theorem directed_maximum (A B : K X) :
    ∃ a ∈ A, directedDist A B = Metric.infDist a (B : Set X) ∧
      ∀ b ∈ A, Metric.infDist b (B : Set X) ≤ Metric.infDist a (B : Set X) := by
  obtain ⟨a,ha,hm⟩ := A.isCompact.exists_isMaxOn A.nonempty
    (Metric.continuous_infEDist (s := (B : Set X))).continuousOn
  have hmax : ∀ b∈A, Metric.infEDist b (B : Set X) ≤ Metric.infEDist a (B : Set X) :=
    fun b hb => hm hb
  have he : directedEDist A B = Metric.infEDist a (B : Set X) := by
    apply le_antisymm
    · unfold directedEDist
      exact iSup_le fun b => iSup_le fun hb => hmax b hb
    · unfold directedEDist
      exact le_iSup_of_le a (le_iSup_of_le ha le_rfl)
  refine ⟨a,ha,?_,?_⟩
  · simp [directedDist,Metric.infDist,he]
  · intro b hb
    unfold Metric.infDist
    exact ENNReal.toReal_mono (Metric.infEDist_ne_top B.nonempty) (hmax b hb)

def doubleton (x y : X) : K X :=
  ⟨{x,y},isCompact_singleton.insert x,⟨x,by simp⟩⟩

theorem doubleton_asymmetry (x y : X) (hxy : x≠y) :
    directedDist ({x} : K X) (doubleton x y) = 0 ∧
      directedDist (doubleton x y) ({x} : K X) = dist y x ∧
        0 < directedDist (doubleton x y) ({x} : K X) := by
  have fwd : directedDist ({x} : K X) (doubleton x y) = 0 := by
    apply (directed_eq_zero _ _).mpr
    intro z hz
    have he : z=x := hz
    change z∈({x,y} : Set X)
    simp [he]
  have back : directedDist (doubleton x y) ({x} : K X) = dist y x := by
    rw [directedDist,dist_edist]
    apply congrArg ENNReal.toReal
    simp only [directedEDist,K.coe_singleton,Metric.infEDist_singleton]
    change (⨆ a∈({x,y} : Set X), edist a x) = edist y x
    apply le_antisymm
    · refine iSup_le fun a => iSup_le fun ha => ?_
      rcases (show a=x ∨ a=y from ha) with rfl|rfl
      · simp
      · exact le_rfl
    · exact le_iSup_of_le y (le_iSup_of_le (show y∈({x,y}:Set X) by simp) le_rfl)
  exact ⟨fwd,back,back.symm ▸ dist_pos.mpr hxy.symm⟩


end LeftHausdorff
