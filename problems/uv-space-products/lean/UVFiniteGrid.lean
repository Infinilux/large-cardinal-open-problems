module

public import Mathlib.Topology.Spectral.Hom
public import Mathlib.Topology.Compactness.Bases
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Topology.Specialization
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Setoid.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Choose

/-! # UV 空间的有限网格积与一般配对
有限原子集的幂集布尔代数，其真滤子由唯一的非空最小集合生成。点不是单个原子。
网格点是原子对的非空关系；两个投影取边缘，并非两个底集的笛卡尔积。

有限情形见 `uv_grid_product`。一般情形见 `uv_general_product`：给出网格空间自身的 UV 性质、
实际边缘投影、可达格子配对及其唯一性。证明不调用超滤子扩张或 Stone 对偶；
使用 Lean/Mathlib 的经典逻辑，未把 ZF 无选择性另写成元数学命题。 -/

@[expose] public section

namespace UVGrid

open Set Filter
open scoped Topology

abbrev Pt (A : Type*) := Topology.WithLowerSet {s : Set A // s.Nonempty}

variable {A B C : Type*}

def uv_atom (a : A) : Pt A := ⟨{a}, singleton_nonempty a⟩

def uv_image (u : A → B) (x : Pt A) : Pt B := ⟨u '' x.1, x.2.image u⟩

/-- 原论文 Definition 6.1：谱映射，加上特化序的回溯条件（不是仅要求连续）。 -/
def uv_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  IsSpectralMap f ∧ ∀ x y, y ⤳ f x → ∃ z, z ⤳ x ∧ f z = y

private theorem pt_ext {x y : Pt A} (h : x.1 = y.1) : x = y := Subtype.ext h

private theorem pt_spec {x y : Pt A} : x ⤳ y ↔ x.1 ⊆ y.1 :=
  Topology.IsLowerSet.specializes_iff_le

private theorem pt_mono {f : Pt A → Pt B} (hf : uv_map f) {x y : Pt A}
    (h : x.1 ⊆ y.1) : (f x).1 ⊆ (f y).1 :=
  pt_spec.mp ((pt_spec.mpr h).map hf.1.continuous)

private theorem atom_sub {a : A} {x : Pt A} : (uv_atom a).1 ⊆ x.1 ↔ a ∈ x.1 :=
  singleton_subset_iff

private theorem sub_atom {x : Pt A} {a : A} (h : x.1 ⊆ (uv_atom a).1) : x = uv_atom a :=
  pt_ext (x.2.subset_singleton_iff.mp h)

/-- 有限幂集代数的真滤子表示，按所有基本开集的归属唯一识别点。 -/
theorem uv_filter_point [Finite A] (F : Filter A) [NeBot F] :
    ∃! x : Pt A, ∀ U : Set A, U ∈ F ↔ x.1 ⊆ U := by
  obtain ⟨s, rfl⟩ := Filter.eq_principal_of_finite F
  have hs : s.Nonempty := Filter.principal_neBot_iff.mp inferInstance
  refine ⟨⟨s, hs⟩, fun _ ↦ Iff.rfl, ?_⟩
  intro y hy
  exact pt_ext (Subset.antisymm ((hy s).mp (by simp)) ((hy y.1).mpr Subset.rfl))

/-- 原子集 U 对应的基本开集是所有包含于 U 的点，布尔并不等于普通的集合并。 -/
def uv_basic (U : Set A) : Set (Pt A) := {x | x.1 ⊆ U}

private theorem reg_hull (S : Set (Pt A)) :
    interior (closure S) = uv_basic {a | uv_atom a ∈ S} := by
  ext x
  rw [mem_interior_iff_mem_nhds, Topology.IsLowerSet.nhds_eq_principal_Iic,
    Topology.IsLowerSet.closure_eq_upperClosure]
  change (∀ ⦃y : Pt A⦄, y.1 ⊆ x.1 → ∃ z ∈ S, z.1 ⊆ y.1) ↔ _
  constructor
  · intro h a ha
    obtain ⟨z, hz, hza⟩ := h (atom_sub.mpr ha)
    change uv_atom a ∈ S
    rwa [← sub_atom hza]
  · intro h y hy
    obtain ⟨a, ha⟩ := y.2
    exact ⟨uv_atom a, h (hy ha), atom_sub.mpr ha⟩

/-- 有限原子情形下，所有紧正规开集恰是上述基本开集，不是假定一个布尔基。 -/
theorem uv_coro [Finite A] (S : Set (Pt A)) :
    (IsOpen S ∧ IsCompact S ∧ interior (closure S) = S) ↔ ∃! U, S = uv_basic U := by
  have h (U : Set A) : {a | uv_atom a ∈ uv_basic U} = U :=
    Set.ext fun _ ↦ singleton_subset_iff
  constructor
  · rintro ⟨_, _, hs⟩
    refine ⟨_, hs.symm.trans (reg_hull S), ?_⟩
    intro U hu
    rw [hu, h]
  · rintro ⟨U, rfl, _⟩
    have : Finite (Pt A) := inferInstanceAs (Finite {s : Set A // s.Nonempty})
    exact ⟨fun _ _ hxy hy ↦ Set.Subset.trans hxy hy, (Set.toFinite _).isCompact, by rw [reg_hull, h]⟩

/-- 布尔幂集代数的实际真滤子空间，以成员关系 F ↦ U∈F 为基本开条件。 -/
def Spec (A : Type*) := {F : Filter A // NeBot F}

instance : TopologicalSpace (Spec A) :=
  TopologicalSpace.generateFrom {s | ∃ U : Set A, s = {F : Spec A | U ∈ F.1}}

def uv_principal (x : Pt A) : Spec A := ⟨Filter.principal x.1, x.2.principal_neBot⟩

/-- 从实际真滤子取全体成员的交；有限性保证该交是滤子的非空最小元。 -/
def uv_least [Finite A] (F : Spec A) : Pt A :=
  ⟨⋂₀ F.1.sets, by
    have : NeBot F.1 := F.2
    obtain ⟨x, hx, _⟩ := uv_filter_point F.1
    obtain ⟨a, ha⟩ := x.2
    exact ⟨a, fun U hU ↦ (hx U).mp hU ha⟩⟩

@[simp] theorem uv_least_principal [Finite A] (x : Pt A) : uv_least (uv_principal x) = x := by
  apply pt_ext; ext a
  exact ⟨fun ha ↦ ha _ Subset.rfl, fun ha U hU ↦ hU ha⟩

@[simp] theorem uv_principal_least [Finite A] (F : Spec A) : uv_principal (uv_least F) = F := by
  have : NeBot F.1 := F.2
  obtain ⟨s, hs⟩ := Filter.eq_principal_of_finite F.1
  have hx : s.Nonempty := Filter.principal_neBot_iff.mp (hs ▸ this)
  let x : Pt A := ⟨s, hx⟩
  have he : uv_principal x = F := Subtype.ext hs.symm
  rw [← he, uv_least_principal]

/-- 原子点模型与 UV(幂集布尔代数) 的滤子模型同胚，包括空原子集。 -/
def uv_spectrum [Finite A] : Pt A ≃ₜ Spec A where
  toFun := uv_principal
  invFun := uv_least
  left_inv := uv_least_principal
  right_inv := uv_principal_least
  continuous_toFun := continuous_generateFrom_iff.mpr <| by
    rintro _ ⟨U, rfl⟩; exact fun _ _ hxy hy ↦ Set.Subset.trans hxy hy
  continuous_invFun := by
    apply continuous_def.mpr; intro S hS
    apply isOpen_iff_mem_nhds.mpr; intro F hF
    let U := (uv_least F).1
    have ho : IsOpen {K : Spec A | U ∈ K.1} :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, rfl⟩
    have hmem : U ∈ F.1 := by
      nth_rw 1 [← uv_principal_least F]
      exact Subset.rfl
    apply Filter.mem_of_superset (ho.mem_nhds hmem)
    intro K hK
    exact hS (fun a ha ↦ ha U hK) hF

/-- 原子函数给出的直接像是谱映射，也能把任一非空子关系提升回去。 -/
theorem uv_image_map [Finite A] (u : A → B) : uv_map (uv_image u) := by
  have : Finite (Pt A) := inferInstanceAs (Finite {s : Set A // s.Nonempty})
  refine ⟨⟨⟨fun _ h ↦ ?_⟩, fun _ _ _ ↦ (Set.toFinite _).isCompact⟩, ?_⟩
  · intro x y hxy hy
    exact h (Set.image_mono hxy) hy
  · intro x y hy
    have h := pt_spec.mp hy
    obtain ⟨b, hb⟩ := y.2
    obtain ⟨a, ha, hab⟩ := h hb
    let z : Pt A := ⟨x.1 ∩ u ⁻¹' y.1, a, ha, show u a ∈ y.1 from hab.symm ▸ hb⟩
    refine ⟨z, pt_spec.mpr inter_subset_left, pt_ext ?_⟩
    ext b
    constructor
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
    · intro hb
      obtain ⟨a, ha, rfl⟩ := h hb
      exact ⟨a, ⟨ha, hb⟩, rfl⟩

/-- 回溯条件迫使原子映成原子；任一点的像由其全部原子像决定。 -/
theorem uv_atom_classify {f : Pt A → Pt B} (hf : uv_map f) :
    ∃ u : A → B, f = uv_image u := by
  have hsing (a : A) : ∃ b : B, f (uv_atom a) = uv_atom b := by
    obtain ⟨b, hb⟩ := (f (uv_atom a)).2
    obtain ⟨z, hz, he⟩ := hf.2 _ (uv_atom b) (pt_spec.mpr (atom_sub.mpr hb))
    exact ⟨b, (sub_atom (pt_spec.mp hz)) ▸ he⟩
  choose u hu using hsing
  refine ⟨u, funext fun x ↦ pt_ext ?_⟩
  ext b
  constructor
  · intro hb
    obtain ⟨z, hz, he⟩ := hf.2 x (uv_atom b) (pt_spec.mpr (atom_sub.mpr hb))
    obtain ⟨a, ha⟩ := z.2
    have H := pt_mono hf (atom_sub.mpr ha)
    rw [hu, he] at H
    exact ⟨a, pt_spec.mp hz ha, atom_sub.mp H⟩
  · rintro ⟨a, ha, rfl⟩
    have H := pt_mono hf (atom_sub.mpr ha)
    rw [hu] at H
    exact atom_sub.mp H

/-- 式 (8)：关系中出现 (a,b)，当且仅当某个特化序上的共同细化同时落在两个原子基本开集中。 -/
def uv_relation (f : Pt C → Pt A) (g : Pt C → Pt B) (x : Pt C) : Set (A × B) :=
  {p | ∃ z : Pt C, z ⤳ x ∧ (f z).1 ⊆ {p.1} ∧ (g z).1 ⊆ {p.2}}

private theorem image_atom (u : A → B) (a : A) : uv_image u (uv_atom a) = uv_atom (u a) :=
  pt_ext (Set.image_singleton ..)

theorem uv_relation_image (u : C → A) (v : C → B) (x : Pt C) :
    uv_relation (uv_image u) (uv_image v) x = (fun c ↦ (u c, v c)) '' x.1 := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨z, hz, hu, hv⟩
    obtain ⟨c, hc⟩ := z.2
    exact ⟨c, pt_spec.mp hz hc, Prod.ext (hu ⟨c, hc, rfl⟩) (hv ⟨c, hc, rfl⟩)⟩
  · rintro ⟨c, hc, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine ⟨uv_atom c, pt_spec.mpr (atom_sub.mpr hc), ?_, ?_⟩ <;> rw [image_atom] <;> rfl

/-- 在有限 UV 滤子空间范畴中，两边缘是投影，且式 (8) 给出唯一的 UV 配对。
第三个原子集也可以为空；全程不需要给关系先选取一对代表。 -/
theorem uv_finite_product [Finite A] [Finite B] [Finite C]
    (f : Pt C → Pt A) (g : Pt C → Pt B) (hf : uv_map f) (hg : uv_map g) :
    uv_map (uv_image (Prod.fst : A × B → A)) ∧
    uv_map (uv_image (Prod.snd : A × B → B)) ∧
    ∃ h : Pt C → Pt (A × B), (∀ x, (h x).1 = uv_relation f g x) ∧
      uv_map h ∧ uv_image Prod.fst ∘ h = f ∧ uv_image Prod.snd ∘ h = g ∧
      ∀ k : Pt C → Pt (A × B), uv_map k → uv_image Prod.fst ∘ k = f →
        uv_image Prod.snd ∘ k = g → k = h := by
  obtain ⟨u, rfl⟩ := uv_atom_classify hf
  obtain ⟨v, rfl⟩ := uv_atom_classify hg
  let h := uv_image (fun c ↦ (u c, v c))
  refine ⟨uv_image_map _, uv_image_map _, h, fun x ↦ (uv_relation_image u v x).symm,
    uv_image_map _, funext (fun x ↦ pt_ext (Set.image_image ..)),
    funext (fun x ↦ pt_ext (Set.image_image ..)), ?_⟩
  intro k hk h₁ h₂
  obtain ⟨w, rfl⟩ := uv_atom_classify hk
  suffices w = fun c ↦ (u c, v c) by rw [this]
  funext c
  have hfst := congrFun h₁ (uv_atom c)
  have hsnd := congrFun h₂ (uv_atom c)
  simp only [Function.comp_apply, image_atom] at hfst hsnd
  exact Prod.ext (Set.singleton_injective (congrArg Subtype.val hfst))
    (Set.singleton_injective (congrArg Subtype.val hsnd))

section FiniteGrid

variable [Finite A] [Finite B]

/-- 有限原子集的划分用等价关系表示；点由各个网格的非空关系组成。
相容性要求细网格的像恰为粗网格，不能改为包含。 -/
@[ext] structure Grid (A B : Type*) [Finite A] [Finite B] where
  stage (p : Setoid A) (q : Setoid B) : Pt (Quotient p × Quotient q)
  exact_image {p p' : Setoid A} {q q' : Setoid B} (hp : p ≤ p') (hq : q ≤ q') :
    uv_image (Prod.map (Setoid.map_of_le hp) (Setoid.map_of_le hq)) (stage p q) = stage p' q'

omit [Finite A] [Finite B] in
private theorem pt_image_comp {D : Type*} (u : A → B) (v : B → D) (x : Pt A) :
    uv_image v (uv_image u x) = uv_image (v ∘ u) x := pt_ext (Set.image_image ..)

def uv_encode (x : Pt (A × B)) : Grid A B where
  stage p q := uv_image (Prod.map (Quotient.mk p) (Quotient.mk q)) x
  exact_image _ _ := Subtype.ext (Set.image_image ..)

def uv_decode (x : Grid A B) : Pt (A × B) :=
  uv_image (Prod.map Setoid.quotientBotEquiv Setoid.quotientBotEquiv) (x.stage ⊥ ⊥)

@[simp] theorem uv_decode_encode (x : Pt (A × B)) : uv_decode (uv_encode x) = x := by
  change uv_image _ (uv_image _ x) = x
  exact pt_ext ((Set.image_image ..).trans (Set.image_id _))

@[simp] theorem uv_encode_decode (x : Grid A B) : uv_encode (uv_decode x) = x := by
  apply Grid.ext; funext p q
  calc
    _ = uv_image (Prod.map (Setoid.map_of_le (bot_le : ⊥ ≤ p))
        (Setoid.map_of_le (bot_le : ⊥ ≤ q))) (x.stage ⊥ ⊥) := by
      change uv_image _ (uv_image _ _) = _
      rw [pt_image_comp]
      congr 1
      funext ⟨a, b⟩
      induction a using Quotient.ind with | _ a =>
        induction b using Quotient.ind with | _ b => rfl
    _ = _ := x.exact_image _ _

def uv_gridBasic (p : Setoid A) (q : Setoid B) (W : Set (Quotient p × Quotient q)) :
    Set (Grid A B) := {x | (x.stage p q).1 ⊆ W}

instance : TopologicalSpace (Grid A B) :=
  TopologicalSpace.generateFrom {s | ∃ p q W, s = uv_gridBasic p q W}

/-- 不是只做点集计数：式 (2) 生成的网格拓扑与最细网格的上 Vietoris 拓扑同胚。 -/
def uv_homeo : Pt (A × B) ≃ₜ Grid A B where
  toFun := uv_encode
  invFun := uv_decode
  left_inv := uv_decode_encode
  right_inv := uv_encode_decode
  continuous_toFun := continuous_generateFrom_iff.mpr <| by
    rintro _ ⟨p, q, W, rfl⟩
    intro x y hxy hy
    exact (Set.image_mono hxy).trans hy
  continuous_invFun := by
    apply continuous_def.mpr
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    let V := uv_gridBasic (⊥ : Setoid A) (⊥ : Setoid B) (x.stage ⊥ ⊥).1
    have ho : IsOpen V := TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, _, _, rfl⟩
    apply Filter.mem_of_superset (ho.mem_nhds (x := x) Subset.rfl)
    intro y hy
    exact hU (Set.image_mono hy) hx

private theorem homeo_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : uv_map e := by
  refine ⟨⟨e.continuous, fun s _ hs ↦ ?_⟩, ?_⟩
  · simpa only [e.image_symm] using hs.image e.symm.continuous
  · intro x y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply _⟩
    simpa using hy.map e.symm.continuous

private theorem map_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : Y → Z} (hg : uv_map g) (hf : uv_map f) :
    uv_map (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  intro x z hz
  obtain ⟨y, hy, rfl⟩ := hg.2 _ _ hz
  obtain ⟨w, hw, rfl⟩ := hf.2 _ _ hy
  exact ⟨w, hw, rfl⟩

/-- 在相容关系族上给出两条真正的 UV 投影（取边缘），
并对每一对有限 UV 空间的映射给出唯一配对。 -/
theorem uv_grid_product [Finite C] (f : Pt C → Pt A) (g : Pt C → Pt B)
    (hf : uv_map f) (hg : uv_map g) :
    let l := uv_image (Prod.fst : A × B → A) ∘ uv_decode
    let r := uv_image (Prod.snd : A × B → B) ∘ uv_decode
    uv_map l ∧ uv_map r ∧
    ∃! h : Pt C → Grid A B, uv_map h ∧ l ∘ h = f ∧ r ∘ h = g := by
  dsimp only
  obtain ⟨hl, hr, h, _, hh, h₁, h₂, hu⟩ := uv_finite_product f g hf hg
  have hd := homeo_map (uv_homeo (A := A) (B := B)).symm
  refine ⟨map_comp hl hd, map_comp hr hd, uv_encode ∘ h, ?_, ?_⟩
  · refine ⟨map_comp (homeo_map uv_homeo) hh, ?_, ?_⟩
    · simpa only [Function.comp_def, uv_decode_encode] using h₁
    · simpa only [Function.comp_def, uv_decode_encode] using h₂
  · rintro k ⟨hk, hk₁, hk₂⟩
    have he := hu (uv_decode ∘ k) (map_comp hd hk) hk₁ hk₂
    funext x
    simpa only [Function.comp_apply, uv_encode_decode] using congrArg uv_encode (congrFun he x)

theorem uv_point_count (T : Type*) [Finite T] : Nat.card (Pt T) = 2 ^ Nat.card T - 1 := by
  classical
  let _ := Fintype.ofFinite T
  change Nat.card {s : Set T // s.Nonempty} = _
  simp_rw [Set.nonempty_iff_ne_empty]
  rw [Nat.card_eq_fintype_card]
  calc
    _ = Fintype.card (Set T) - 1 := Set.card_ne_eq (∅ : Set T)
    _ = _ := by rw [Fintype.card_set, Nat.card_eq_fintype_card]

/-- UV(4) 的两个因子各有三点，而它们的有限网格积有十五点。 -/
theorem uv_four_example : Nat.card (Pt (Fin 2)) = 3 ∧
    Nat.card (Grid (Fin 2) (Fin 2)) = 15 := by
  constructor
  · rw [uv_point_count, Nat.card_fin]; decide
  · rw [← Nat.card_congr uv_homeo.toEquiv, uv_point_count, Nat.card_prod, Nat.card_fin]; decide

end FiniteGrid

section GeneralGrid

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- 任意原空间上的有限 CORO 划分。Lean 的 y ⤳ x 表示 y 位于论文中的 ↑x。
regular 是上集拓扑的 int(cl(U)) ⊆ U；另一包含由开性给出。
布尔并为顶用上集拓扑的稠密性表示，并不要求各块的集合并覆盖。 -/
structure Part (X : Type*) [TopologicalSpace X] where
  blocks : Set (Set X)
  finite : blocks.Finite
  nonempty (u : blocks) : u.1.Nonempty
  op (u : blocks) : IsOpen u.1
  compact (u : blocks) : IsCompact u.1
  regular (u : blocks) (x : X) : (∀ y, y ⤳ x → ∃ z, z ⤳ y ∧ z ∈ u.1) → x ∈ u.1
  disjoint (u v : blocks) (x : X) : x ∈ u.1 → x ∈ v.1 → u = v
  dense (x : X) : ∃ y, y ⤳ x ∧ ∃ u : blocks, y ∈ u.1

/-- 原子划分是此定义的具体实例；例如双原子空间的两块遗漏其第三个点。 -/
def uv_atomPart [Finite A] : Part (Pt A) where
  blocks := Set.range (fun a : A ↦ uv_basic {a})
  finite := Set.finite_range _
  nonempty := by
    rintro ⟨_, a, rfl⟩
    exact ⟨uv_atom a, Subset.rfl⟩
  op := by rintro ⟨_, a, rfl⟩; exact fun _ _ hxy hy ↦ Set.Subset.trans hxy hy
  compact := by
    have : Finite (Pt A) := inferInstanceAs (Finite {s : Set A // s.Nonempty})
    exact fun u ↦ (Set.toFinite u.1).isCompact
  regular := by
    rintro ⟨_, a, rfl⟩ x h b hb
    obtain ⟨z, hz, ha⟩ := h (uv_atom b) (pt_spec.mpr (atom_sub.mpr hb))
    obtain rfl := sub_atom (pt_spec.mp hz)
    exact ha (Set.mem_singleton b)
  disjoint := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ x ha hb
    obtain ⟨c, hc⟩ := x.2
    have h : a = b := (Set.mem_singleton_iff.mp (ha hc)).symm.trans (hb hc)
    cases h; rfl
  dense := by
    intro x
    obtain ⟨a, ha⟩ := x.2
    exact ⟨uv_atom a, pt_spec.mpr (atom_sub.mpr ha),
      ⟨_, a, rfl⟩, Subset.rfl⟩

/-- 细块归入唯一的粗块，不预设任何关系已满足精确像条件。 -/
structure Refinement (p q : Part X) where
  block : p.blocks → q.blocks
  subset (u : p.blocks) : u.1 ⊆ (block u).1

/-- 两空间全部有限 CORO 网格的精确像相容点；X、Y 无须是有限空间。 -/
structure Family (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  stage (p : Part X) (q : Part Y) : Pt (p.blocks × q.blocks)
  exact_image {p p' : Part X} {q q' : Part Y} (r : Refinement p p') (s : Refinement q q') :
    uv_image (Prod.map r.block s.block) (stage p q) = stage p' q'

private theorem lift_cell {f : Z → X} (hf : uv_map f) (p : Part X) (z : Z) :
    ∃ w, w ⤳ z ∧ ∃ u : p.blocks, f w ∈ u.1 := by
  obtain ⟨y, hy, u, hu⟩ := p.dense (f z)
  obtain ⟨w, hw, he⟩ := hf.2 z y hy
  exact ⟨w, hw, u, he ▸ hu⟩

/-- 先把第一坐标提升到细块，再提升第二坐标；开性保证第一坐标不会丢失。 -/
private theorem joint_lift {f : Z → X} {g : Z → Y} (hf : uv_map f) (hg : uv_map g)
    (p : Part X) (q : Part Y) (z : Z) :
    ∃ w, w ⤳ z ∧ ∃ u : p.blocks, ∃ v : q.blocks, f w ∈ u.1 ∧ g w ∈ v.1 := by
  obtain ⟨w, hw, u, hu⟩ := lift_cell hf p z
  obtain ⟨t, ht, v, hv⟩ := lift_cell hg q w
  exact ⟨t, ht.trans hw, u, v, (ht.map hf.1.continuous).mem_open (p.op u) hu, hv⟩

/-- 论文式 (8) 对任意两个实际 UV 映射都给出网格点。尤其式 (1) 确为等式：
每一个粗格见证可以同时细化两个坐标，而不是只证明精细见证能投影回去。 -/
def uv_pair_family (f : Z → X) (g : Z → Y) (hf : uv_map f) (hg : uv_map g)
    (z : Z) : Family X Y where
  stage p q := ⟨{c | ∃ w, w ⤳ z ∧ f w ∈ c.1.1 ∧ g w ∈ c.2.1}, by
    obtain ⟨w, hw, u, v, hu, hv⟩ := joint_lift hf hg p q z
    exact ⟨(u, v), w, hw, hu, hv⟩⟩
  exact_image {p p'} {q q'} r s := by
    apply Subtype.ext
    ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨a, b⟩, ⟨w, hw, ha, hb⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨w, hw, r.subset a ha, s.subset b hb⟩
    · rintro ⟨w, hw, hu, hv⟩
      obtain ⟨t, ht, a, b, ha, hb⟩ := joint_lift hf hg p q w
      refine ⟨(a,b), ⟨t, ht.trans hw, ha, hb⟩, Prod.ext ?_ ?_⟩
      · exact p'.disjoint _ u (f t) (r.subset a ha)
          ((ht.map hf.1.continuous).mem_open (p'.op u) hu)
      · exact q'.disjoint _ v (g t) (s.subset b hb)
          ((ht.map hg.1.continuous).mem_open (q'.op v) hv)

/-- 上集拓扑的布尔否定：没有更高的点落在 U 中。 -/
def uv_neg (U : Set Z) : Set Z := {z | ∀ w, w ⤳ z → w ∉ U}

def CORO (U : Set Z) : Prop := IsOpen U ∧ IsCompact U ∧
  ∀ z, (∀ w, w ⤳ z → ∃ t, t ⤳ w ∧ t ∈ U) → z ∈ U

/-- 这里只需 Definition 5.1(1) 的两个闭合条件，不需要滤子表示或对偶定理。 -/
structure CoroClosed (Z : Type*) [TopologicalSpace Z] : Prop where
  inter {U V : Set Z} : CORO U → CORO V → CORO (U ∩ V)
  neg {U : Set Z} : CORO U → CORO (uv_neg U)

private theorem pt_coro (U : Set (Pt A)) [Finite A] :
    CORO U ↔ ∃ s : Set A, U = uv_basic s := by
  have eqv : CORO U ↔ IsOpen U ∧ IsCompact U ∧ interior (closure U) = U := by
    refine and_congr_right fun hU ↦ and_congr_right fun _ ↦ ?_
    constructor
    · intro h
      apply Subset.antisymm _ (hU.subset_interior_closure)
      intro x hx
      rw [reg_hull] at hx
      apply h
      intro y hy
      obtain ⟨a, ha⟩ := y.2
      exact ⟨uv_atom a, pt_spec.mpr (atom_sub.mpr ha), hx (pt_spec.mp hy ha)⟩
    · intro he x h
      rw [← he, reg_hull]
      intro a ha
      obtain ⟨z, hz, hU⟩ := h (uv_atom a) (pt_spec.mpr (atom_sub.mpr ha))
      change uv_atom a ∈ U
      rwa [← sub_atom (pt_spec.mp hz)]
  rw [eqv, uv_coro]
  refine ⟨ExistsUnique.exists, ?_⟩
  rintro ⟨s, rfl⟩
  refine ⟨s, rfl, fun t ht ↦ ?_⟩
  ext a
  have hm : ({a} : Set A) ⊆ t ↔ ({a} : Set A) ⊆ s := (Set.ext_iff.mp ht (uv_atom a)).symm
  simpa only [singleton_subset_iff] using hm

theorem uv_finite_coroClosed [Finite A] : CoroClosed (Pt A) where
  inter h k := by
    obtain ⟨s, rfl⟩ := (pt_coro _).mp h
    obtain ⟨t, rfl⟩ := (pt_coro _).mp k
    exact (pt_coro _).mpr ⟨s ∩ t, Set.ext fun _ ↦ subset_inter_iff.symm⟩
  neg h := by
    obtain ⟨s, rfl⟩ := (pt_coro _).mp h
    apply (pt_coro _).mpr; refine ⟨sᶜ, ?_⟩
    ext x
    constructor
    · intro hx a ha hs
      exact hx _ (pt_spec.mpr (atom_sub.mpr ha)) (singleton_subset_iff.mpr hs)
    · intro hx y hy hys
      obtain ⟨a, ha⟩ := y.2
      exact hx (pt_spec.mp hy ha) (hys ha)

private theorem coro_pull {f : Z → X} (hf : uv_map f) {U : Set X} (hU : CORO U) :
    CORO (f ⁻¹' U) := by
  refine ⟨hU.1.preimage hf.1.continuous, hf.1.isCompact_preimage_of_isOpen hU.1 hU.2.1, ?_⟩
  intro z h
  apply hU.2.2
  intro y hy
  obtain ⟨w, hw, rfl⟩ := hf.2 z y hy
  obtain ⟨t, ht, hm⟩ := h w hw
  exact ⟨f t, ht.map hf.1.continuous, hm⟩

private theorem coro_biInter {ι : Type*} (hc : CoroClosed Z) {I : Set ι} (hI : I.Finite)
    {U : ι → Set Z} (h : ∀ i ∈ I, CORO (U i)) : CORO (⋂ i ∈ I, U i) := by
  induction I, hI using Set.Finite.induction_on with
  | empty =>
    rw [biInter_empty]
    have hemp : CORO (∅ : Set Z) := ⟨isOpen_empty, isCompact_empty, fun z hz ↦ by
      obtain ⟨_, _, h⟩ := hz z specializes_rfl; exact h⟩
    simpa [uv_neg] using hc.neg hemp
  | @insert i I _ _ ih =>
    rw [biInter_insert]
    exact hc.inter (h _ (mem_insert ..)) (ih fun j hj ↦ h j (mem_insert_of_mem _ hj))

def uv_cylinder (p : Part X) (q : Part Y) (W : Set (p.blocks × q.blocks)) : Set (Family X Y) :=
  {R | (R.stage p q).1 ⊆ W}

instance : TopologicalSpace (Family X Y) :=
  TopologicalSpace.generateFrom {s | ∃ p q W, s = uv_cylinder p q W}

/-- 一个网格基本开集的逆像，是所有被排除的格子的布尔否定之交。 -/
theorem uv_pair_coro {f : Z → X} {g : Z → Y} (hf : uv_map f) (hg : uv_map g)
    (hc : CoroClosed Z) (p : Part X) (q : Part Y) (W : Set (p.blocks × q.blocks)) :
    CORO (uv_pair_family f g hf hg ⁻¹' uv_cylinder p q W) := by
  have : Finite p.blocks := p.finite
  have : Finite q.blocks := q.finite
  let E (c : p.blocks × q.blocks) := (f ⁻¹' c.1.1) ∩ (g ⁻¹' c.2.1)
  have he : uv_pair_family f g hf hg ⁻¹' uv_cylinder p q W = ⋂ c ∈ Wᶜ, uv_neg (E c) := by
    ext z
    simp only [mem_iInter]
    constructor
    · intro h c hc w hw hwc
      exact hc (h ⟨w, hw, hwc⟩)
    · intro h c hw; by_contra hn
      obtain ⟨w, hzw, hcw⟩ := hw
      exact h c hn w hzw hcw
  rw [he]
  exact coro_biInter hc (Set.toFinite _) fun c _ ↦ hc.neg <| hc.inter
    (coro_pull hf ⟨p.op _, p.compact _, p.regular _⟩)
    (coro_pull hg ⟨q.op _, q.compact _, q.regular _⟩)

/-- 对无限输入也成立：一般配对为谱映射；这里尚不声称其回溯性质或范畴唯一性。 -/
theorem uv_pair_spectral {f : Z → X} {g : Z → Y} (hf : uv_map f) (hg : uv_map g)
    (hc : CoroClosed Z) : IsSpectralMap (uv_pair_family f g hf hg) := by
  let h := uv_pair_family f g hf hg
  let B : Set (Set (Family X Y)) := {s | ∃ p q W, s = uv_cylinder p q W}
  have hb (s : Set (Family X Y)) (hs : s ∈ B) : CORO (h ⁻¹' s) := by
    obtain ⟨p, q, W, rfl⟩ := hs; exact uv_pair_coro hf hg hc p q W
  refine ⟨continuous_generateFrom_iff.mpr (fun s hs ↦ (hb s hs).1), ?_⟩
  intro K ho hk
  let b := (fun F : Set (Set (Family X Y)) ↦ ⋂₀ F) '' {F | F.Finite ∧ F ⊆ B}
  have hB : TopologicalSpace.IsTopologicalBasis b := TopologicalSpace.isTopologicalBasis_of_subbasis rfl
  obtain ⟨J, hJ, rfl⟩ := eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
    (fun j : b ↦ j.1) (by simpa using hB) K hk ho
  simp only [preimage_iUnion]
  apply hJ.isCompact_biUnion
  rintro ⟨S, F, ⟨hF, hFB⟩, rfl⟩ _
  rw [preimage_sInter]
  exact (coro_biInter hc hF (fun s hs ↦ hb s (hFB hs))).2.1

/-- 某点在有限划分上的边缘：哪些块仍可由这个点细化到达。 -/
def uv_margin (p : Part X) (x : X) : Set p.blocks := {u | ∃ y, y ⤳ x ∧ y ∈ u.1}

/-- 配对的两个边缘分别只由 f z 和 g z 决定，与另一侧取哪个划分无关。 -/
theorem uv_pair_margins {f : Z → X} {g : Z → Y} (hf : uv_map f) (hg : uv_map g)
    (z : Z) (p : Part X) (q : Part Y) :
    let R := ((uv_pair_family f g hf hg z).stage p q).1
    Prod.fst '' R = uv_margin p (f z) ∧ Prod.snd '' R = uv_margin q (g z) := by
  constructor
  · ext u
    constructor
    · rintro ⟨⟨a,b⟩, ⟨w, hw, hu, _⟩, rfl⟩
      exact ⟨f w, hw.map hf.1.continuous, hu⟩
    · rintro ⟨y, hy, hu⟩
      obtain ⟨w, hw, rfl⟩ := hf.2 _ _ hy
      obtain ⟨t, ht, v, hv⟩ := lift_cell hg q w
      exact ⟨(u,v), ⟨t, ht.trans hw, (ht.map hf.1.continuous).mem_open (p.op u) hu, hv⟩, rfl⟩
  · ext v
    constructor
    · rintro ⟨⟨a,b⟩, ⟨w, hw, _, hv⟩, rfl⟩
      exact ⟨g w, hw.map hg.1.continuous, hv⟩
    · rintro ⟨y, hy, hv⟩
      obtain ⟨w, hw, rfl⟩ := hg.2 _ _ hy
      obtain ⟨t, ht, u, hu⟩ := lift_cell hf p w
      exact ⟨(u,v), ⟨t, ht.trans hw, hu, (ht.map hg.1.continuous).mem_open (q.op v) hv⟩, rfl⟩

/-- 边缘包含于 W 等价于原点属于相应块的布尔并（即普通并的上集正规化）。 -/
theorem uv_margin_test (p : Part X) (x : X) (W : Set p.blocks) :
    uv_margin p x ⊆ W ↔ ∀ y, y ⤳ x → ∃ t, t ⤳ y ∧ ∃ u ∈ W, t ∈ u.1 := by
  constructor
  · intro h y hy
    obtain ⟨t, ht, u, hu⟩ := p.dense y
    exact ⟨t, ht, u, h ⟨t, ht.trans hy, hu⟩, hu⟩
  · rintro h u ⟨y, hy, hu⟩
    obtain ⟨t, ht, v, hv, htv⟩ := h y hy
    rwa [p.disjoint u v t (ht.mem_open (p.op u) hu) htv]

/-- 两个 CORO 划分的共同细化：所有非空的逐块交。 -/
def uv_refine (hc : CoroClosed X) (p q : Part X) : Part X where
  blocks := {U | U.Nonempty ∧ ∃ a : p.blocks, ∃ b : q.blocks, U = a.1 ∩ b.1}
  finite := by
    have : Finite p.blocks := p.finite
    have : Finite q.blocks := q.finite
    apply (Set.finite_range fun c : p.blocks × q.blocks ↦ c.1.1 ∩ c.2.1).subset
    rintro U ⟨_, a, b, rfl⟩; exact ⟨(a,b), rfl⟩
  nonempty u := u.2.1
  op := by rintro ⟨_, _, a, b, rfl⟩; exact (p.op a).inter (q.op b)
  compact := by
    rintro ⟨_, _, a, b, rfl⟩
    exact (hc.inter ⟨p.op _, p.compact _, p.regular _⟩
      ⟨q.op _, q.compact _, q.regular _⟩).2.1
  regular := by
    rintro ⟨_, _, a, b, rfl⟩
    exact (hc.inter ⟨p.op _, p.compact _, p.regular _⟩
      ⟨q.op _, q.compact _, q.regular _⟩).2.2
  disjoint := by
    rintro ⟨_, _, a, b, rfl⟩ ⟨_, _, c, d, rfl⟩ x ⟨ha,hb⟩ ⟨hc,hd⟩
    cases p.disjoint a c x ha hc
    cases q.disjoint b d x hb hd
    rfl
  dense x := by
    obtain ⟨y,hy,a,ha⟩ := p.dense x
    obtain ⟨z,hz,b,hb⟩ := q.dense y
    have h := hz.mem_open (p.op a) ha
    exact ⟨z,hz.trans hy,⟨a.1 ∩ b.1,⟨z,h,hb⟩,a,b,rfl⟩,h,hb⟩

theorem uv_refine_exists (hc : CoroClosed X) (p q : Part X) :
    Nonempty (Refinement (uv_refine hc p q) p × Refinement (uv_refine hc p q) q) := by
  have H (u : (uv_refine hc p q).blocks) :
      ∃ ab : p.blocks × q.blocks, u.1 ⊆ ab.1.1 ∧ u.1 ⊆ ab.2.1 := by
    obtain ⟨a,b,h⟩ := u.2.2
    refine ⟨(a,b), ?_, ?_⟩ <;> rw [h]
    exact inter_subset_left
    exact inter_subset_right
  choose f hf using H
  exact ⟨⟨Prod.fst ∘ f,fun u ↦ (hf u).1⟩,⟨Prod.snd ∘ f,fun u ↦ (hf u).2⟩⟩

def uv_ref_id (p : Part X) : Refinement p p := ⟨id,fun _ ↦ Subset.rfl⟩

def uv_ref_comp {p q r : Part X} (a : Refinement p q) (b : Refinement q r) :
    Refinement p r := ⟨b.block ∘ a.block, fun u ↦ (a.subset u).trans (b.subset _)⟩

theorem uv_ref_unique {p q : Part X} (a b : Refinement p q) : a = b := by
  have he : a.block = b.block := funext fun u ↦ by
    obtain ⟨x,hx⟩ := p.nonempty u
    exact q.disjoint _ _ x (a.subset u hx) (b.subset u hx)
  cases a; cases b; cases he; rfl

theorem uv_ref_surj {p q : Part X} (r : Refinement p q) : Function.Surjective r.block := by
  intro u
  obtain ⟨x,hx⟩ := q.nonempty u
  obtain ⟨y,hy,v,hv⟩ := p.dense x
  exact ⟨v,q.disjoint _ _ y (r.subset v hv) (hy.mem_open (q.op u) hx)⟩

abbrev GIdx (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] := Part X × Part Y
abbrev Cells (i : GIdx X Y) := i.1.blocks × i.2.blocks
abbrev Arrow (i j : GIdx X Y) := Refinement i.1 j.1 × Refinement i.2 j.2

def uv_down {i j : GIdx X Y} (r : Arrow i j) : Cells i → Cells j :=
  Prod.map r.1.block r.2.block

def uv_comp {i j k : GIdx X Y} (r : Arrow i j) (s : Arrow j k) : Arrow i k :=
  ⟨uv_ref_comp r.1 s.1,uv_ref_comp r.2 s.2⟩

theorem uv_arrow_unique {i j : GIdx X Y} (r s : Arrow i j) : r = s :=
  Prod.ext (uv_ref_unique _ _) (uv_ref_unique _ _)

def uv_id (i : GIdx X Y) : Arrow i i := ⟨uv_ref_id _,uv_ref_id _⟩

theorem uv_down_comp {i j k : GIdx X Y} (r : Arrow i j) (s : Arrow j k) (c : Cells i) :
    uv_down (uv_comp r s) c = uv_down s (uv_down r c) := rfl

theorem uv_down_id (i : GIdx X Y) (c : Cells i) : uv_down (uv_id i) c = c := rfl

def uv_at (R : Family X Y) (i : GIdx X Y) : Set (Cells i) := (R.stage i.1 i.2).1

theorem uv_exact (R : Family X Y) {i j : GIdx X Y} (r : Arrow i j) :
    uv_down r '' uv_at R i = uv_at R j :=
  congrArg Subtype.val (R.exact_image r.1 r.2)

/-- 共同细化存在，不引入不可计算的实例或全局细化选择函数。 -/
theorem uv_join_exists (hx : CoroClosed X) (hy : CoroClosed Y) (i j : GIdx X Y) :
    ∃ k : GIdx X Y, Nonempty (Arrow k i × Arrow k j) := by
  obtain ⟨a,b⟩ := uv_refine_exists hx i.1 j.1
  obtain ⟨c,d⟩ := uv_refine_exists hy i.2 j.2
  exact ⟨(uv_refine hx i.1 j.1,uv_refine hy i.2 j.2),⟨(a,c),(b,d)⟩⟩

private theorem uv_exact_mem (R : Family X Y) {i j : GIdx X Y} (r : Arrow i j) {c : Cells i}
    (h : c ∈ uv_at R i) : uv_down r c ∈ uv_at R j := by rw [← uv_exact R r]; exact ⟨_,h,rfl⟩

/-- 生成拓扑的特化顺序恰为各级关系逐项包含。 -/
theorem uv_family_spec {S R : Family X Y} : S ⤳ R ↔ ∀ i, uv_at S i ⊆ uv_at R i := by
  constructor
  · intro h i
    have ho : IsOpen (uv_cylinder i.1 i.2 (uv_at R i)) :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨_,_,_,rfl⟩
    exact h.mem_open ho Subset.rfl
  · intro h
    apply specializes_iff_forall_open.mpr
    intro U ho hR
    change TopologicalSpace.GenerateOpen {s | ∃ p q W, s = uv_cylinder p q W} U at ho
    induction ho with
    | basic U hU =>
      obtain ⟨p,q,W,rfl⟩ := hU
      exact (h (p,q)).trans hR
    | univ => exact mem_univ _
    | inter _ _ _ _ ih₁ ih₂ => exact ⟨ih₁ hR.1,ih₂ hR.2⟩
    | sUnion U _ ih =>
      obtain ⟨V,hV,hRV⟩ := hR
      exact ⟨V,hV,ih V hV hRV⟩

private theorem uv_cyl_inter {i j : GIdx X Y} {W : Set (Cells i)} {V : Set (Cells j)}
    {k : GIdx X Y} (r : Arrow k i) (s : Arrow k j) :
    uv_cylinder i.1 i.2 W ∩ uv_cylinder j.1 j.2 V =
      uv_cylinder k.1 k.2 ((uv_down r ⁻¹' W) ∩ (uv_down s ⁻¹' V)) := by
  ext R
  change (uv_at R i ⊆ W ∧ uv_at R j ⊆ V) ↔ _
  rw [← uv_exact R r,← uv_exact R s,Set.image_subset_iff,Set.image_subset_iff]
  exact subset_inter_iff.symm

private theorem uv_down_commute {i j k : GIdx X Y} (r : Arrow i j) (s : Arrow j k)
    (t : Arrow i k) (c : Cells i) : uv_down s (uv_down r c) = uv_down t c := by
  rw [← uv_down_comp, uv_arrow_unique (uv_comp r s) t]

/-- 将点在一个固定网格的关系限缩到 W。任意其他网格的关系通过共同细化决定。 -/
def uv_cut_rel (R : Family X Y) (i : GIdx X Y) (W : Set (Cells i)) (j : GIdx X Y) :
    Set (Cells j) :=
  {d | ∃ (k : GIdx X Y) (r : Arrow k i) (s : Arrow k j), ∃ c ∈ uv_at R k,
    uv_down r c ∈ W ∧ uv_down s c = d}

theorem uv_cut_nonempty (hx : CoroClosed X) (hy : CoroClosed Y)
    (R : Family X Y) (i : GIdx X Y) (W : Set (Cells i))
    (h : (uv_at R i ∩ W).Nonempty) (j : GIdx X Y) : (uv_cut_rel R i W j).Nonempty := by
  obtain ⟨k,⟨r,s⟩⟩ := uv_join_exists hx hy i j
  obtain ⟨d,hR,hW⟩ := h
  rw [← uv_exact R r] at hR
  obtain ⟨c,hc,rfl⟩ := hR
  exact ⟨uv_down s c,k,r,s,c,hc,hW,rfl⟩

theorem uv_cut_coherent (hx : CoroClosed X) (hy : CoroClosed Y)
    (R : Family X Y) (i : GIdx X Y) (W : Set (Cells i))
    {j j' : GIdx X Y} (t : Arrow j j') :
    uv_down t '' uv_cut_rel R i W j = uv_cut_rel R i W j' := by
  ext d
  constructor
  · rintro ⟨_,⟨k,r,s,c,hc,hr,rfl⟩,rfl⟩
    exact ⟨k,r,uv_comp s t,c,hc,hr,rfl⟩
  · rintro ⟨k,r,s,c,hc,hr,rfl⟩
    obtain ⟨l,⟨a,b⟩⟩ := uv_join_exists hx hy k j
    rw [← uv_exact R a] at hc
    obtain ⟨e,he,rfl⟩ := hc
    refine ⟨uv_down b e,⟨l,uv_comp a r,b,e,he,hr,rfl⟩,?_⟩
    exact (uv_down_commute b t (uv_comp a s) e)

def uv_cut (hx : CoroClosed X) (hy : CoroClosed Y) (R : Family X Y)
    (i : GIdx X Y) (W : Set (Cells i)) (h : (uv_at R i ∩ W).Nonempty) : Family X Y where
  stage p q := ⟨uv_cut_rel R i W (p,q),uv_cut_nonempty hx hy R i W h (p,q)⟩
  exact_image {p p'} {q q'} r s := Subtype.ext (uv_cut_coherent hx hy R i W (j := (p,q)) (j' := (p',q')) (r,s))

theorem uv_cut_subset (hx : CoroClosed X) (hy : CoroClosed Y) (R : Family X Y)
    (i : GIdx X Y) (W : Set (Cells i)) (h : (uv_at R i ∩ W).Nonempty) :
    uv_cut hx hy R i W h ⤳ R := by
  apply uv_family_spec.mpr
  intro j
  change uv_cut_rel R i W j ⊆ uv_at R j
  rintro _ ⟨k,r,s,c,hc,hr,rfl⟩
  exact uv_exact_mem R s hc

theorem uv_cut_at (hx : CoroClosed X) (hy : CoroClosed Y) (R : Family X Y)
    (i : GIdx X Y) (W : Set (Cells i)) (h : (uv_at R i ∩ W).Nonempty) :
    uv_at (uv_cut hx hy R i W h) i = uv_at R i ∩ W := by
  ext d
  change d ∈ uv_cut_rel R i W i ↔ _
  constructor
  · rintro ⟨k,r,s,c,hc,hr,rfl⟩
    exact ⟨uv_exact_mem R s hc,uv_arrow_unique r s ▸ hr⟩
  · rintro ⟨hR,hW⟩
    exact ⟨i,uv_id i,uv_id i,d,hR,hW,rfl⟩

/-- 柱状集的否定具有同一网格的补标号。这里使用了真正的相容子点限缩。 -/
theorem uv_cyl_neg (hx : CoroClosed X) (hy : CoroClosed Y) (i : GIdx X Y)
    (W : Set (Cells i)) :
    uv_neg (uv_cylinder i.1 i.2 W) = uv_cylinder i.1 i.2 Wᶜ := by
  ext R
  constructor
  · intro h c hc hcW
    have H : (uv_at R i ∩ W).Nonempty := ⟨c,hc,hcW⟩
    apply h (uv_cut hx hy R i W H) (uv_cut_subset hx hy R i W H)
    change uv_at (uv_cut hx hy R i W H) i ⊆ W
    rw [uv_cut_at]
    exact inter_subset_right
  · intro h S hSR hS
    obtain ⟨c,hc⟩ := (S.stage i.1 i.2).2
    exact h (uv_family_spec.mp hSR i hc) (hS hc)

theorem uv_cyl_regular (hx : CoroClosed X) (hy : CoroClosed Y) (i : GIdx X Y)
    (W : Set (Cells i)) (R : Family X Y) :
    (∀ S, S ⤳ R → ∃ T, T ⤳ S ∧ T ∈ uv_cylinder i.1 i.2 W) →
      R ∈ uv_cylinder i.1 i.2 W := by
  intro H
  by_contra hR
  change ¬uv_at R i ⊆ W at hR
  obtain ⟨c,hc,hn⟩ := Set.not_subset.mp hR
  have H' : (uv_at R i ∩ Wᶜ).Nonempty := ⟨c,hc,hn⟩
  let S := uv_cut hx hy R i Wᶜ H'
  obtain ⟨T,hT,hTW⟩ := H S (uv_cut_subset ..)
  have hS : S ∈ uv_cylinder i.1 i.2 Wᶜ := by
    change uv_at S i ⊆ Wᶜ
    rw [uv_cut_at]
    exact inter_subset_right
  rw [← uv_cyl_neg hx hy] at hS
  exact hS T hT hTW

/-- 用满足固定网格标号的实际矩形点来生成其最大关系。 -/
def uv_hit {i j : GIdx X Y} (c : Cells i) (d : Cells j) : Prop :=
  (c.1.1 ∩ d.1.1).Nonempty ∧ (c.2.1 ∩ d.2.1).Nonempty

def uv_max_rel (i : GIdx X Y) (W : Set (Cells i)) (j : GIdx X Y) : Set (Cells j) :=
  {d | ∃ c ∈ W, uv_hit c d}

theorem uv_max_nonempty {i : GIdx X Y} {W : Set (Cells i)} (h : W.Nonempty)
    (j : GIdx X Y) : (uv_max_rel i W j).Nonempty := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨x,hx⟩ := i.1.nonempty c.1
  obtain ⟨y,hy⟩ := i.2.nonempty c.2
  obtain ⟨x',h'x,a,ha⟩ := j.1.dense x
  obtain ⟨y',h'y,b,hb⟩ := j.2.dense y
  exact ⟨(a,b),c,hc,⟨x',h'x.mem_open (i.1.op _) hx,ha⟩,
    ⟨y',h'y.mem_open (i.2.op _) hy,hb⟩⟩

theorem uv_max_coherent (i : GIdx X Y) (W : Set (Cells i))
    {j k : GIdx X Y} (r : Arrow j k) :
    uv_down r '' uv_max_rel i W j = uv_max_rel i W k := by
  ext d
  constructor
  · rintro ⟨e,⟨c,hc,⟨x,hx,he⟩,⟨y,hy,hf⟩⟩,rfl⟩
    exact ⟨c,hc,⟨x,hx,r.1.subset _ he⟩,⟨y,hy,r.2.subset _ hf⟩⟩
  · rintro ⟨c,hc,⟨x,hx,hd⟩,⟨y,hy,hf⟩⟩
    obtain ⟨x',h'x,a,ha⟩ := j.1.dense x
    obtain ⟨y',h'y,b,hb⟩ := j.2.dense y
    exact ⟨(a,b),⟨c,hc,⟨x',h'x.mem_open (i.1.op _) hx,ha⟩,
      ⟨y',h'y.mem_open (i.2.op _) hy,hb⟩⟩,
      Prod.ext (k.1.disjoint _ _ x' (r.1.subset _ ha) (h'x.mem_open (k.1.op _) hd))
        (k.2.disjoint _ _ y' (r.2.subset _ hb) (h'y.mem_open (k.2.op _) hf))⟩

def uv_max_point (i : GIdx X Y) (W : Set (Cells i)) (h : W.Nonempty) : Family X Y where
  stage p q := ⟨uv_max_rel i W (p,q),uv_max_nonempty h (p,q)⟩
  exact_image {p p'} {q q'} a b := Subtype.ext (uv_max_coherent i W (j := (p,q)) (k := (p',q')) (a,b))

theorem uv_max_at (i : GIdx X Y) (W : Set (Cells i)) (h : W.Nonempty) :
    uv_at (uv_max_point i W h) i = W := by
  ext d
  change d ∈ uv_max_rel i W i ↔ _
  constructor
  · rintro ⟨c,hc,⟨x,hx,hd⟩,⟨y,hy,hf⟩⟩
    have he : c = d := Prod.ext (i.1.disjoint _ _ x hx hd) (i.2.disjoint _ _ y hy hf)
    exact he ▸ hc
  · intro hd
    exact ⟨d,hd,by simpa using i.1.nonempty d.1,by simpa using i.2.nonempty d.2⟩

/-- 最大点的整个特化锥恰是柱状开集。由此不依赖 Tychonoff 紧性。 -/
theorem uv_cyl_principal (hx : CoroClosed X) (hy : CoroClosed Y)
    (i : GIdx X Y) (W : Set (Cells i)) (h : W.Nonempty) :
    uv_cylinder i.1 i.2 W = {R | R ⤳ uv_max_point i W h} := by
  ext R
  constructor
  · intro hR
    apply uv_family_spec.mpr
    intro j d hd
    obtain ⟨k,⟨r,s⟩⟩ := uv_join_exists hx hy i j
    rw [← uv_exact R s] at hd
    obtain ⟨c,hc,rfl⟩ := hd
    obtain ⟨x,hx⟩ := k.1.nonempty c.1
    obtain ⟨y,hy⟩ := k.2.nonempty c.2
    change uv_down s c ∈ uv_max_rel i W j
    exact ⟨uv_down r c,hR (uv_exact_mem R r hc),⟨x,r.1.subset _ hx,s.1.subset _ hx⟩,
      ⟨y,r.2.subset _ hy,s.2.subset _ hy⟩⟩
  · intro hR
    have H := uv_family_spec.mp hR i
    rwa [uv_max_at] at H

/-- 所有柱状集确为紧正规开集，不是通过定义将其当作 CORO。 -/
theorem uv_cyl_coro (hx : CoroClosed X) (hy : CoroClosed Y)
    (i : GIdx X Y) (W : Set (Cells i)) : CORO (uv_cylinder i.1 i.2 W) := by
  refine ⟨TopologicalSpace.isOpen_generateFrom_of_mem ⟨_,_,_,rfl⟩,?_,uv_cyl_regular hx hy i W⟩
  by_cases h : W.Nonempty
  · rw [uv_cyl_principal hx hy i W h]
    apply isCompact_of_finite_subcover
    intro J U hU hcov
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hcov (specializes_refl _))
    classical
    refine ⟨{a},?_⟩
    intro R hR
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨Finset.mem_singleton_self _,hR.mem_open (hU a) ha⟩⟩
  · have he : uv_cylinder i.1 i.2 W = ∅ := by
      ext R; exact ⟨fun H ↦ h ((R.stage i.1 i.2).2.mono H),False.elim⟩
    rw [he]; exact isCompact_empty

theorem uv_coro_univ (hc : CoroClosed X) : CORO (univ : Set X) := by
  have h : CORO (∅ : Set X) := ⟨isOpen_empty,isCompact_empty,fun x H ↦ by
    obtain ⟨_,_,h⟩ := H x specializes_rfl; exact h⟩
  simpa [uv_neg] using hc.neg h

/-- 单块划分，若空间为空则是空划分。 -/
def uv_unitPart (hc : CoroClosed X) : Part X where
  blocks := {U | U = univ ∧ U.Nonempty}
  finite := (Set.finite_singleton _).subset fun _ h ↦ h.1
  nonempty u := u.2.2
  op u := u.2.1.symm ▸ (uv_coro_univ hc).1
  compact u := u.2.1.symm ▸ (uv_coro_univ hc).2.1
  regular u := u.2.1.symm ▸ (uv_coro_univ hc).2.2
  disjoint u v _ _ _ := Subtype.ext (u.2.1.trans v.2.1.symm)
  dense x := ⟨x,specializes_rfl,⟨univ,rfl,x,mem_univ _⟩,mem_univ _⟩

def uv_Cyls (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Set (Set (Family X Y)) := {U | ∃ i : GIdx X Y, ∃ W, U = uv_cylinder i.1 i.2 W}

private theorem uv_Cyls_univ (hx : CoroClosed X) (hy : CoroClosed Y) :
    univ ∈ uv_Cyls X Y := ⟨(uv_unitPart hx,uv_unitPart hy),univ,(Set.eq_univ_of_forall fun (_ : Family X Y) ↦ subset_univ _).symm⟩

private theorem uv_Cyls_inter (hx : CoroClosed X) (hy : CoroClosed Y)
    {U V : Set (Family X Y)} (hU : U ∈ uv_Cyls X Y) (hV : V ∈ uv_Cyls X Y) :
    U ∩ V ∈ uv_Cyls X Y := by
  obtain ⟨i,W,rfl⟩ := hU
  obtain ⟨j,V,rfl⟩ := hV
  obtain ⟨k,⟨r,s⟩⟩ := uv_join_exists hx hy i j
  exact ⟨k,_,uv_cyl_inter r s⟩

private theorem uv_Cyls_neg (hx : CoroClosed X) (hy : CoroClosed Y)
    {U : Set (Family X Y)} (hU : U ∈ uv_Cyls X Y) : uv_neg U ∈ uv_Cyls X Y := by
  obtain ⟨i,W,rfl⟩ := hU
  exact ⟨i,Wᶜ,uv_cyl_neg hx hy i W⟩

theorem uv_cyl_basis (hx : CoroClosed X) (hy : CoroClosed Y) :
    TopologicalSpace.IsTopologicalBasis (uv_Cyls X Y) := by
  have H : (inferInstance : TopologicalSpace (Family X Y)) =
      TopologicalSpace.generateFrom (uv_Cyls X Y) := by
    change TopologicalSpace.generateFrom _ = TopologicalSpace.generateFrom _
    congr 1
    ext U
    exact ⟨fun ⟨p,q,W,h⟩ ↦ ⟨(p,q),W,h⟩,fun ⟨i,W,h⟩ ↦ ⟨i.1,i.2,W,h⟩⟩
  simpa only [Set.insert_eq_of_mem (uv_Cyls_univ hx hy)] using
    TopologicalSpace.isTopologicalBasis_of_subbasis_of_inter H (fun _ hs _ ht ↦ uv_Cyls_inter hx hy hs ht)

private theorem uv_neg_neg {U : Set X} (hU : CORO U) : uv_neg (uv_neg U) = U := by
  ext x
  constructor
  · intro h
    apply hU.2.2
    intro y hy
    classical
    by_contra H
    exact h y hy (fun z hz hm ↦ H ⟨z,hz,hm⟩)
  · intro h y hy hy'
    exact hy' y specializes_rfl (hy.mem_open hU.1 h)

private theorem uv_neg_union {U V : Set X} : uv_neg (U ∪ V) = uv_neg U ∩ uv_neg V := by
  ext x
  constructor
  · exact fun h ↦ ⟨fun z hz hm ↦ h z hz (Or.inl hm),fun z hz hm ↦ h z hz (Or.inr hm)⟩
  · rintro ⟨h,h'⟩ z hz (hm|hm)
    exact h z hz hm
    exact h' z hz hm

private theorem uv_Cyls_finite_neg_union (hx : CoroClosed X) (hy : CoroClosed Y)
    {ι : Type*} {J : Set ι} (hJ : J.Finite) {U : ι → Set (Family X Y)}
    (hU : ∀ j ∈ J, U j ∈ uv_Cyls X Y) :
    uv_neg (⋃ j ∈ J, U j) ∈ uv_Cyls X Y := by
  induction J,hJ using Set.Finite.induction_on with
  | empty =>
    rw [biUnion_empty]
    simpa [uv_neg] using uv_Cyls_univ hx hy
  | @insert j J _ _ ih =>
    rw [biUnion_insert,uv_neg_union]
    exact uv_Cyls_inter hx hy (uv_Cyls_neg hx hy (hU _ (mem_insert ..)))
      (ih fun k hk ↦ hU k (mem_insert_of_mem _ hk))

/-- 网格空间中全部紧正规开集正好是有限网格柱状集。 -/
theorem uv_cyl_characterize (hx : CoroClosed X) (hy : CoroClosed Y) (U : Set (Family X Y)) :
    CORO U ↔ U ∈ uv_Cyls X Y := by
  constructor
  · intro hU
    obtain ⟨J,hJ,h⟩ := eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
      (fun s : uv_Cyls X Y ↦ s.1) (by simpa using uv_cyl_basis hx hy) U hU.2.1 hU.1
    rw [← uv_neg_neg hU,h]
    exact uv_Cyls_neg hx hy (uv_Cyls_finite_neg_union hx hy hJ (fun j _ ↦ j.2))
  · rintro ⟨i,W,rfl⟩
    exact uv_cyl_coro hx hy i W

theorem uv_grid_closed (hx : CoroClosed X) (hy : CoroClosed Y) : CoroClosed (Family X Y) where
  inter h k := (uv_cyl_characterize hx hy _).mpr (uv_Cyls_inter hx hy
    ((uv_cyl_characterize hx hy _).mp h) ((uv_cyl_characterize hx hy _).mp k))
  neg h := (uv_cyl_characterize hx hy _).mpr (uv_Cyls_neg hx hy ((uv_cyl_characterize hx hy _).mp h))

/-- CORO 上的真滤子可用实际集合滤子表示，其基由 CORO 组成。
与定义 5.1 等价：上闭包在任意集合上取，而限制到 CORO 就是原来的滤子。 -/
def uv_CoroBase (F : Filter X) : Prop :=
  ∀ U ∈ F, ∃ V ∈ F, CORO V ∧ V ⊆ U

structure UVSpace (X : Type*) [TopologicalSpace X] : Prop where
  t0 : T0Space X
  closed : CoroClosed X
  basis : TopologicalSpace.IsTopologicalBasis {U : Set X | CORO U}
  realize (F : Filter X) : F.NeBot → uv_CoroBase F →
    ∃ x : X, ∀ U, CORO U → (U ∈ F ↔ x ∈ U)

theorem uv_cyl_same_inter (i : GIdx X Y) (U V : Set (Cells i)) :
    uv_cylinder i.1 i.2 (U ∩ V) =
    uv_cylinder i.1 i.2 U ∩ uv_cylinder i.1 i.2 V :=
  Set.ext fun _ ↦ subset_inter_iff

/-- 真滤子在每个有限网格中的限制是实际 Mathlib 滤子。 -/
def uv_grid_filter (F : Filter (Family X Y)) (i : GIdx X Y) : Filter (Cells i) where
  sets := {W | uv_cylinder i.1 i.2 W ∈ F}
  univ_sets := by
    change uv_cylinder i.1 i.2 univ ∈ F
    have he : uv_cylinder i.1 i.2 univ = univ := Set.eq_univ_of_forall fun _ ↦ subset_univ _
    rw [he]; exact Filter.univ_mem
  sets_of_superset h e := Filter.mem_of_superset h fun _ hr ↦ hr.trans e
  inter_sets h k := by
    change uv_cylinder i.1 i.2 (_ ∩ _) ∈ F
    rw [uv_cyl_same_inter]
    exact Filter.inter_mem h k

theorem uv_grid_filter_nebot (F : Filter (Family X Y)) (hF : F.NeBot) (i : GIdx X Y) :
    (uv_grid_filter F i).NeBot := by
  have he : uv_cylinder i.1 i.2 (∅ : Set (Cells i)) = ∅ := by
    ext R; exact ⟨fun H ↦ (R.stage i.1 i.2).2.not_subset_empty H,False.elim⟩
  constructor
  intro e
  have hm : (∅ : Set (Cells i)) ∈ uv_grid_filter F i := e ▸ Filter.mem_bot
  change uv_cylinder i.1 i.2 ∅ ∈ F at hm
  rw [he] at hm
  exact hF.ne (Filter.empty_mem_iff_bot.mp hm)

theorem uv_grid_realize (hx : CoroClosed X) (hy : CoroClosed Y)
    (F : Filter (Family X Y)) (hF : F.NeBot) :
    ∃ R : Family X Y, ∀ U, CORO U → (U ∈ F ↔ R ∈ U) := by
  have h (i : GIdx X Y) : ∃ R : Pt (Cells i), ∀ W,
      uv_cylinder i.1 i.2 W ∈ F ↔ R.1 ⊆ W := by
    have : Finite i.1.blocks := i.1.finite
    have : Finite i.2.blocks := i.2.finite
    have : NeBot (uv_grid_filter F i) := uv_grid_filter_nebot F hF i
    exact (uv_filter_point (uv_grid_filter F i)).exists
  choose R hR using h
  let S : Family X Y := ⟨fun p q ↦ R (p,q), fun {p p'} {q q'} a b ↦ by
    let i : GIdx X Y := (p,q)
    let j : GIdx X Y := (p',q')
    let r : Arrow i j := (a,b)
    apply Subtype.ext
    change uv_down r '' (R i).1 = (R j).1
    have H (W : Set (Cells j)) : uv_down r '' (R i).1 ⊆ W ↔ (R j).1 ⊆ W := by
      rw [Set.image_subset_iff,← hR i,← hR j]
      have he : uv_cylinder i.1 i.2 (uv_down r ⁻¹' W) = uv_cylinder j.1 j.2 W := by
        ext T
        change uv_at T i ⊆ uv_down r ⁻¹' W ↔ uv_at T j ⊆ W
        rw [← uv_exact T r,Set.image_subset_iff]
      rw [he]
    exact Subset.antisymm ((H _).mpr Subset.rfl) ((H _).mp Subset.rfl)⟩
  refine ⟨S,?_⟩
  intro U hU
  obtain ⟨i,W,rfl⟩ := (uv_cyl_characterize hx hy _).mp hU
  exact hR i W

/-- 任意两个 UV 输入的直接有限网格空间自身是 UV 空间。 -/
theorem uv_family_space (hx : CoroClosed X) (hy : CoroClosed Y) : UVSpace (Family X Y) where
  t0 := (t0Space_iff_inseparable _).mpr fun a b h ↦ by
    obtain ⟨h₁,h₂⟩ := inseparable_iff_specializes_and.mp h
    have H : a.stage = b.stage := funext fun p ↦ funext fun q ↦
      Subtype.ext (Subset.antisymm (uv_family_spec.mp h₁ (p,q)) (uv_family_spec.mp h₂ (p,q)))
    cases a; cases b; cases H; rfl
  closed := uv_grid_closed hx hy
  basis := by
    have h : {U : Set (Family X Y) | CORO U} = uv_Cyls X Y :=
      Set.ext (uv_cyl_characterize hx hy)
    rw [h]
    exact uv_cyl_basis hx hy
  realize F hF _ := uv_grid_realize hx hy F hF

/-- 配对的回溯：给定目标的任意相容子关系，利用源空间的 CORO 真滤子实现精确提升。 -/
theorem uv_pair_map (hx : CoroClosed X) (hy : CoroClosed Y) (hz : UVSpace Z)
    {f : Z → X} {g : Z → Y} (hf : uv_map f) (hg : uv_map g) :
    uv_map (uv_pair_family f g hf hg) := by
  let h := uv_pair_family f g hf hg
  refine ⟨uv_pair_spectral hf hg hz.closed,?_⟩
  intro z R hR
  -- 同一细网格见证所有有限条件，并可强制目标的任意一格仍存在。
  have H {U : Set Z} (hU : IsOpen U) (hzU : z ∈ U) {i : GIdx X Y} {W : Set (Cells i)}
      (hW : R ∈ uv_cylinder i.1 i.2 W) (j : GIdx X Y) {d : Cells j} (hd : d ∈ uv_at R j) :
      ∃ t, t ∈ U ∧ h t ∈ uv_cylinder i.1 i.2 W ∧ d ∈ uv_at (h t) j := by
    obtain ⟨k,⟨r,s⟩⟩ := uv_join_exists hx hy i j
    rw [← uv_exact R s] at hd
    obtain ⟨c,hc,rfl⟩ := hd
    obtain ⟨t,ht,ht₁,ht₂⟩ := uv_family_spec.mp hR k hc
    refine ⟨t,ht.mem_open hU hzU,?_,t,specializes_rfl,s.1.subset _ ht₁,s.2.subset _ ht₂⟩
    rintro e ⟨w,hw,hw₁,hw₂⟩
    have he : uv_down r c = e := Prod.ext
      (i.1.disjoint _ _ (f w) ((hw.map hf.1.continuous).mem_open (i.1.op _) (r.1.subset _ ht₁)) hw₁)
      (i.2.disjoint _ _ (g w) ((hw.map hg.1.continuous).mem_open (i.2.op _) (r.2.subset _ ht₂)) hw₂)
    exact he ▸ hW (uv_exact_mem R r hc)
  let B : FilterBasis Z := {
    sets := {V | ∃ U, CORO U ∧ z ∈ U ∧ ∃ K ∈ uv_Cyls X Y, R ∈ K ∧ V = U ∩ h ⁻¹' K}
    nonempty := ⟨_,univ,uv_coro_univ hz.closed,mem_univ _,univ,uv_Cyls_univ hx hy,mem_univ _,rfl⟩
    inter_sets := by
      rintro _ _ ⟨U,hU,hu,K,hK,hk,rfl⟩ ⟨V,hV,hv,L,hL,hl,rfl⟩
      refine ⟨_,⟨U∩V,hz.closed.inter hU hV,⟨hu,hv⟩,K∩L,uv_Cyls_inter hx hy hK hL,⟨hk,hl⟩,rfl⟩,?_⟩
      exact fun _ ⟨⟨a,b⟩,c,d⟩ ↦ ⟨⟨a,c⟩,b,d⟩ }
  have hn : B.filter.NeBot := by
    constructor; intro e
    have hm : (∅ : Set Z) ∈ B.filter := e ▸ Filter.mem_bot
    obtain ⟨_,⟨U,hU,hu,K,⟨i,W,rfl⟩,hk,rfl⟩,he⟩ := B.mem_filter_iff.mp hm
    obtain ⟨d,hd⟩ := (R.stage i.1 i.2).2
    obtain ⟨t,ht,hk, _⟩ := H hU.1 hu hk i hd
    exact he ⟨ht,hk⟩
  obtain ⟨w,hw⟩ := hz.realize B.filter hn (by
    intro V hV
    obtain ⟨_,⟨U,hU,hu,K,⟨i,W,rfl⟩,hk,rfl⟩,he⟩ := B.mem_filter_iff.mp hV
    exact ⟨_,B.mem_filter_of_mem ⟨U,hU,hu,_,⟨i,W,rfl⟩,hk,rfl⟩,
      hz.closed.inter hU (uv_pair_coro hf hg hz.closed _ _ _),he⟩)
  refine ⟨w,?_,?_⟩
  · apply specializes_iff_forall_open.mpr
    intro U hU hu
    obtain ⟨V,hV,hv,hVU⟩ := hz.basis.exists_subset_of_mem_open hu hU
    apply hVU
    apply (hw V hV).mp
    exact B.mem_filter_iff.mpr ⟨_,⟨V,hV,hv,univ,uv_Cyls_univ hx hy,mem_univ _,rfl⟩,inter_subset_left⟩
  · have E (i : GIdx X Y) (W : Set (Cells i)) :
        uv_at (h w) i ⊆ W ↔ uv_at R i ⊆ W := by
      change w ∈ uv_pair_family f g hf hg ⁻¹' uv_cylinder i.1 i.2 W ↔ uv_at R i ⊆ W
      rw [← hw _ (uv_pair_coro hf hg hz.closed i.1 i.2 W)]
      constructor
      · intro hmem
        by_contra hn
        obtain ⟨d,hd,hn⟩ := Set.not_subset.mp hn
        obtain ⟨_,⟨V,hV,hv,K,⟨j,L,rfl⟩,hk,rfl⟩,he⟩ := B.mem_filter_iff.mp hmem
        obtain ⟨t,ht,hk,hd'⟩ := H hV.1 hv hk i hd
        exact hn (he ⟨ht,hk⟩ hd')
      · intro hW
        exact B.mem_filter_iff.mpr ⟨_,⟨univ,uv_coro_univ hz.closed,mem_univ _,_,⟨i,W,rfl⟩,hW,rfl⟩,inter_subset_right⟩
    have H' : (h w).stage = R.stage := funext fun p ↦ funext fun q ↦
      Subtype.ext (Subset.antisymm ((E (p,q) _).mpr Subset.rfl) ((E (p,q) _).mp Subset.rfl))
    cases h w; cases R; cases H'; rfl

private theorem uv_margin_single (p : Part X) (x : X) (u : p.blocks) :
    uv_margin p x ⊆ {u} ↔ x ∈ u.1 := by
  constructor
  · intro h
    apply p.regular u
    intro y hy
    obtain ⟨t,ht,v,hv,hm⟩ := (uv_margin_test p x {u}).mp h y hy
    exact ⟨t,ht,(Set.mem_singleton_iff.mp hv) ▸ hm⟩
  · rintro h v ⟨y,hy,hv⟩
    exact Set.mem_singleton_iff.mpr (p.disjoint v u y hv (hy.mem_open (p.op u) h))

/-- 任何 UV 映射若具有指定的两个边缘，则必定是式 (8) 的配对。
此唯一性真正使用回溯：将某一网格限缩到单格后提升到源空间。 -/
theorem uv_pair_unique_margins (hx : CoroClosed X) (hy : CoroClosed Y)
    {f : Z → X} {g : Z → Y} (hf : uv_map f) (hg : uv_map g)
    {k : Z → Family X Y} (hk : uv_map k)
    (hm : ∀ z p q,
      Prod.fst '' uv_at (k z) (p,q) = uv_margin p (f z) ∧
      Prod.snd '' uv_at (k z) (p,q) = uv_margin q (g z)) :
    k = uv_pair_family f g hf hg := by
  funext z
  have H : (k z).stage = (uv_pair_family f g hf hg z).stage := by
    funext p q
    let i : GIdx X Y := (p,q)
    apply Subtype.ext
    change uv_at (k z) i = uv_at (uv_pair_family f g hf hg z) i
    ext c
    constructor
    · intro hc
      have hc' : (uv_at (k z) i ∩ {c}).Nonempty := ⟨c,hc,by simp⟩
      obtain ⟨w,hw,he⟩ := hk.2 z _ (uv_cut_subset hx hy (k z) i {c} hc')
      have hS : uv_at (k w) i ⊆ {c} := by rw [he,uv_cut_at]; exact inter_subset_right
      apply Exists.intro w; refine ⟨hw,?_ ,?_⟩
      · apply (uv_margin_single p _ c.1).mp
        rw [← (hm w p q).1]; rintro _ ⟨e,he,rfl⟩; exact congrArg Prod.fst (hS he)
      · apply (uv_margin_single q _ c.2).mp
        rw [← (hm w p q).2]; rintro _ ⟨e,he,rfl⟩; exact congrArg Prod.snd (hS he)
    · rintro ⟨w,hw,hf',hg'⟩
      obtain ⟨d,hd⟩ := (k w |>.stage p q).2
      have hl := (uv_margin_single p _ c.1).mpr hf'
      have hr := (uv_margin_single q _ c.2).mpr hg'
      rw [← (hm w p q).1] at hl
      rw [← (hm w p q).2] at hr
      have he : d = c := Prod.ext (hl ⟨d,hd,rfl⟩) (hr ⟨d,hd,rfl⟩)
      exact he ▸ uv_family_spec.mp (hw.map hk.1.continuous) i hd
  have ext_stage (a b : Family X Y) (e : a.stage = b.stage) : a = b := by
    cases a; cases b; cases e; rfl
  exact ext_stage _ _ H

/-- 一个划分内的布尔并：逐个排除不属于 W 的块，而不是普通集合并。 -/
def uv_block_join (p : Part X) (W : Set p.blocks) : Set X :=
  ⋂ u ∈ Wᶜ, uv_neg u.1

theorem uv_join_test (p : Part X) (x : X) (W : Set p.blocks) :
    x ∈ uv_block_join p W ↔ uv_margin p x ⊆ W := by
  change x ∈ (⋂ u ∈ Wᶜ, uv_neg u.1) ↔ _
  simp only [mem_iInter]
  constructor
  · rintro h u ⟨y,hy,hu⟩
    by_contra hn; exact h u hn y hy hu
  · intro h u hu y hy hv
    exact hu (h ⟨y,hy,hv⟩)

private theorem uv_join_coro (hx : CoroClosed X) (p : Part X) (W : Set p.blocks) :
    CORO (uv_block_join p W) := by
  have : Finite p.blocks := p.finite
  exact coro_biInter hx (Set.toFinite _) fun u _ ↦ hx.neg ⟨p.op u,p.compact u,p.regular u⟩

private theorem uv_margin_refine {p q : Part X} (r : Refinement p q) (x : X) :
    r.block '' uv_margin p x = uv_margin q x := by
  ext v
  constructor
  · rintro ⟨a,⟨y,hy,ha⟩,rfl⟩; exact ⟨y,hy,r.subset _ ha⟩
  · rintro ⟨y,hy,hv⟩
    obtain ⟨z,hz,a,ha⟩ := p.dense y
    exact ⟨a,⟨z,hz.trans hy,ha⟩,q.disjoint _ _ z (r.subset _ ha) (hz.mem_open (q.op _) hv)⟩

/-- U 与其正规补构成二块划分（去除空块）。 -/
def uv_binary (hx : CoroClosed X) (U : Set X) (hU : CORO U) : Part X where
  blocks := {V | V.Nonempty ∧ (V = U ∨ V = uv_neg U)}
  finite := (Set.finite_singleton U |>.insert (uv_neg U)).subset fun V h ↦ by rcases h.2 with rfl|rfl <;> simp
  nonempty u := u.2.1
  op := by rintro ⟨_,_,rfl|rfl⟩; exact hU.1; exact (hx.neg hU).1
  compact := by rintro ⟨_,_,rfl|rfl⟩; exact hU.2.1; exact (hx.neg hU).2.1
  regular := by rintro ⟨_,_,rfl|rfl⟩; exact hU.2.2; exact (hx.neg hU).2.2
  disjoint := by
    rintro ⟨_,_,rfl|rfl⟩ ⟨_,_,rfl|rfl⟩ x h k
    · rfl
    · exact (k _ specializes_rfl h).elim
    · exact (h _ specializes_rfl k).elim
    · rfl
  dense x := by
    by_cases h : ∃ y, y ⤳ x ∧ y ∈ U
    · obtain ⟨y,hy,hm⟩ := h; exact ⟨y,hy,⟨U,⟨y,hm⟩,Or.inl rfl⟩,hm⟩
    · have hm : x ∈ uv_neg U := fun y hy hm ↦ h ⟨y,hy,hm⟩
      exact ⟨x,specializes_rfl,⟨uv_neg U,⟨x,hm⟩,Or.inr rfl⟩,hm⟩

theorem uv_binary_test (hx : CoroClosed X) (U : Set X) (hU : CORO U) (x : X) :
    uv_margin (uv_binary hx U hU) x ⊆ {u | u.1 ⊆ U} ↔ x ∈ U := by
  constructor
  · intro h
    exact hU.2.2 x fun y hy ↦ by
      obtain ⟨t,ht,u,hu,hm⟩ := (uv_margin_test _ _ _).mp h y hy
      exact ⟨t,ht,hu hm⟩
  · rintro h u ⟨y,hy,hu⟩
    rcases u.2.2 with e|e
    · change u.1 ⊆ U; rw [e]
    · rw [e] at hu
      exact (hu y specializes_rfl (hy.mem_open hU.1 h)).elim

/-- CORO 基分离 UV 空间的点。 -/
theorem uv_coro_ext (hx : UVSpace X) {x y : X}
    (h : ∀ U : Set X, CORO U → (x ∈ U ↔ y ∈ U)) : x = y := by
  refine (t0Space_iff_inseparable _).mp hx.t0 x y ?_
  apply inseparable_iff_specializes_and.mpr
  constructor
  · apply specializes_iff_forall_open.mpr
    intro U hU hy
    obtain ⟨V,hV,hyV,hVU⟩ := hx.basis.exists_subset_of_mem_open hy hU
    exact hVU ((h V hV).mpr hyV)
  · apply specializes_iff_forall_open.mpr
    intro U hU hx'
    obtain ⟨V,hV,hxV,hVU⟩ := hx.basis.exists_subset_of_mem_open hx' hU
    exact hVU ((h V hV).mp hxV)

/-- 全部有限划分上的边缘决定唯一的源空间点。 -/
theorem uv_margin_ext (hx : UVSpace X) {x y : X}
    (h : ∀ p : Part X, uv_margin p x = uv_margin p y) : x = y :=
  uv_coro_ext hx fun U hU ↦ by
    rw [← uv_binary_test hx.closed U hU x,← uv_binary_test hx.closed U hU y,h]

/-- 左边缘由 CORO 上的真滤子实现；无需选择每级关系中的一个格子。 -/
theorem uv_left_exists (hx : UVSpace X) (hy : CoroClosed Y) (R : Family X Y) :
    ∃! x : X, ∀ i : GIdx X Y, Prod.fst '' uv_at R i = uv_margin i.1 x := by
  let B : FilterBasis X := {
    sets := {U | ∃ (i : GIdx X Y) (W : Set i.1.blocks), Prod.fst '' uv_at R i ⊆ W ∧ U = uv_block_join i.1 W}
    nonempty := ⟨_,(uv_unitPart hx.closed,uv_unitPart hy),univ,subset_univ _,rfl⟩
    inter_sets := by
      rintro _ _ ⟨i,W,hW,rfl⟩ ⟨j,V,hV,rfl⟩
      obtain ⟨k,⟨r,s⟩⟩ := uv_join_exists hx.closed hy i j
      let T := r.1.block ⁻¹' W ∩ s.1.block ⁻¹' V
      refine ⟨uv_block_join k.1 T,⟨k,T,?_,rfl⟩,?_⟩
      · rintro _ ⟨c,hc,rfl⟩
        exact ⟨hW ⟨_,uv_exact_mem R r hc,rfl⟩,hV ⟨_,uv_exact_mem R s hc,rfl⟩⟩
      · intro x hx
        have H := (uv_join_test _ _ _).mp hx
        constructor
        · apply (uv_join_test _ _ _).mpr
          rw [← uv_margin_refine r.1]
          rintro _ ⟨u,hu,rfl⟩; exact (H hu).1
        · apply (uv_join_test _ _ _).mpr
          rw [← uv_margin_refine s.1]
          rintro _ ⟨u,hu,rfl⟩; exact (H hu).2 }
  have hB : B.filter.NeBot := by
    constructor; intro e
    have hm : (∅ : Set X) ∈ B.filter := e ▸ Filter.mem_bot
    obtain ⟨_,⟨i,W,hW,rfl⟩,he⟩ := B.mem_filter_iff.mp hm
    obtain ⟨c,hc⟩ := (R.stage i.1 i.2).2
    obtain ⟨x,hx'⟩ := i.1.nonempty c.1
    exact he ((uv_join_test _ _ _).mpr ((uv_margin_single _ _ _).mpr hx' |>.trans
      (singleton_subset_iff.mpr (hW ⟨c,hc,rfl⟩))))
  obtain ⟨x,hx'⟩ := hx.realize B.filter hB (by
    intro U hU
    obtain ⟨_,⟨i,W,hW,rfl⟩,he⟩ := B.mem_filter_iff.mp hU
    exact ⟨_,B.mem_filter_of_mem ⟨i,W,hW,rfl⟩,uv_join_coro hx.closed _ _,he⟩)
  have H (i : GIdx X Y) (W : Set i.1.blocks) :
      uv_margin i.1 x ⊆ W ↔ Prod.fst '' uv_at R i ⊆ W := by
    rw [← uv_join_test,← hx' _ (uv_join_coro hx.closed _ _)]
    constructor
    · intro h
      by_contra hn
      obtain ⟨_,⟨c,hc,rfl⟩,hn⟩ := Set.not_subset.mp hn
      obtain ⟨_,⟨j,V,hV,rfl⟩,he⟩ := B.mem_filter_iff.mp h
      obtain ⟨k,⟨r,s⟩⟩ := uv_join_exists hx.closed hy i j
      rw [← uv_exact R r] at hc
      obtain ⟨d,hd,rfl⟩ := hc
      obtain ⟨y,hy'⟩ := k.1.nonempty d.1
      have h₁ := (uv_margin_single j.1 y (s.1.block d.1)).mpr (s.1.subset _ hy')
      have h₂ := he ((uv_join_test _ _ _).mpr (h₁.trans
        (singleton_subset_iff.mpr (hV ⟨_,uv_exact_mem R s hd,rfl⟩))))
      exact hn ((uv_join_test _ _ _).mp h₂ ⟨y,specializes_rfl,r.1.subset _ hy'⟩)
    · intro hw
      exact B.mem_filter_of_mem ⟨i,W,hw,rfl⟩
  have hX (i : GIdx X Y) : Prod.fst '' uv_at R i = uv_margin i.1 x :=
    Subset.antisymm ((H i _).mp Subset.rfl) ((H i _).mpr Subset.rfl)
  refine ⟨x,hX,fun y hy' ↦ uv_margin_ext hx ?_⟩
  intro p
  exact (hy' (p,uv_unitPart hy)).symm.trans (hX (p,uv_unitPart hy))

/-- 任一具有规定左边缘的函数，在 CORO 上的逆像恰由二块划分读出。 -/
theorem uv_left_preimage (hx : CoroClosed X) (hy : CoroClosed Y)
    {l : Family X Y → X}
    (hl : ∀ R (i : GIdx X Y), Prod.fst '' uv_at R i = uv_margin i.1 (l R))
    (U : Set X) (hU : CORO U) : ∃ K ∈ uv_Cyls X Y, l ⁻¹' U = K := by
  let i : GIdx X Y := (uv_binary hx U hU,uv_unitPart hy)
  refine ⟨uv_cylinder i.1 i.2 (Prod.fst ⁻¹' {u | u.1 ⊆ U}),⟨i,_,rfl⟩,?_⟩
  ext R
  change l R ∈ U ↔ uv_at R i ⊆ Prod.fst ⁻¹' {u | u.1 ⊆ U}
  rw [← Set.image_subset_iff,hl R i]
  exact (uv_binary_test hx U hU _).symm

/-- 真实左投影存在，并且每个 CORO 原像恰是一个实际柱状集。 -/
theorem uv_left_spectral (hx : UVSpace X) (hy : CoroClosed Y) :
    ∃ l : Family X Y → X, IsSpectralMap l ∧
      ∀ R (i : GIdx X Y), Prod.fst '' uv_at R i = uv_margin i.1 (l R) := by
  have H (R : Family X Y) := (uv_left_exists hx hy R).exists
  choose l hl using H
  have hpre (U : Set X) (hU : CORO U) : CORO (l ⁻¹' U) := by
    obtain ⟨K,hK,rfl⟩ := uv_left_preimage hx.closed hy hl U hU
    exact (uv_cyl_characterize hx.closed hy _).mpr hK
  refine ⟨l,⟨?_,?_⟩,hl⟩
  · rw [hx.basis.continuous_iff]
    exact fun U hU ↦ (hpre U hU).1
  · intro U hU hk
    obtain ⟨J,hJ,rfl⟩ := eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
      (fun s : {V : Set X | CORO V} ↦ s.1) (by simpa using hx.basis) U hk hU
    simp only [preimage_iUnion]
    exact hJ.isCompact_biUnion fun V _ ↦ (hpre V.1 V.2).2.1

/-- 交换两个网格坐标是实际同胚。 -/
def uv_swap (R : Family X Y) : Family Y X where
  stage p q := uv_image Prod.swap (R.stage q p)
  exact_image {p p'} {q q'} a b := by
    apply Subtype.ext
    change Prod.map a.block b.block '' (Prod.swap '' uv_at R (q,p)) = Prod.swap '' uv_at R (q',p')
    rw [← uv_exact R (i := (q,p)) (j := (q',p')) (b,a),Set.image_image,Set.image_image]; congr 1

@[simp] theorem uv_swap_swap (R : Family X Y) : uv_swap (uv_swap R) = R := by
  have H : (uv_swap (uv_swap R)).stage = R.stage := funext fun p ↦ funext fun q ↦
    Subtype.ext ((Set.image_image ..).trans (Set.image_id _))
  generalize uv_swap (uv_swap R) = S at H ⊢
  cases S; cases R; cases H; rfl

def uv_swap_homeo : Family X Y ≃ₜ Family Y X where
  toFun := uv_swap
  invFun := uv_swap
  left_inv := uv_swap_swap
  right_inv := uv_swap_swap
  continuous_toFun := continuous_generateFrom_iff.mpr fun U ⟨p,q,W,e⟩ ↦ by
    rw [e]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨q,p,Prod.swap ⁻¹' W,Set.ext fun _ ↦ Set.image_subset_iff⟩
  continuous_invFun := continuous_generateFrom_iff.mpr fun U ⟨p,q,W,e⟩ ↦ by
    rw [e]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨q,p,Prod.swap ⁻¹' W,Set.ext fun _ ↦ Set.image_subset_iff⟩

theorem uv_right_spectral (hx : CoroClosed X) (hy : UVSpace Y) :
    ∃ r : Family X Y → Y, IsSpectralMap r ∧
      ∀ R (i : GIdx X Y), Prod.snd '' uv_at R i = uv_margin i.2 (r R) := by
  obtain ⟨l,hl,h⟩ := uv_left_spectral hy hx
  exact ⟨l ∘ uv_swap,hl.comp (homeo_map uv_swap_homeo).1,fun R i ↦
    (Set.image_image Prod.fst Prod.swap (uv_at R i)).symm.trans (h (uv_swap R) (i.2,i.1))⟩

/-- 给定 R 的任意上方左点 y，以及有限的网格和 CORO 条件，
细化到单个实际矩形，便能同时实现这些条件。 -/
private theorem uv_left_witness (hx : UVSpace X) (hy : CoroClosed Y)
    {l : Family X Y → X}
    (hl : ∀ R (i : GIdx X Y), Prod.fst '' uv_at R i = uv_margin i.1 (l R))
    {R : Family X Y} {y : X} (hyR : y ⤳ l R)
    {U : Set X} (hU : CORO U) (hyU : y ∈ U)
    {K : Set (Family X Y)} (hK : K ∈ uv_Cyls X Y) (hRK : R ∈ K) :
    ∃ S ∈ K, l S ∈ U := by
  obtain ⟨i,W,rfl⟩ := hK
  let j : GIdx X Y := (uv_binary hx.closed U hU,uv_unitPart hy)
  obtain ⟨k,⟨r,s⟩⟩ := uv_join_exists hx.closed hy i j
  obtain ⟨t,ht,u,hu⟩ := k.1.dense y
  have hm : u ∈ uv_margin k.1 (l R) := ⟨t,ht.trans hyR,hu⟩
  rw [← hl R k] at hm
  obtain ⟨c,hc,he⟩ := hm
  let S := uv_max_point k {c} (singleton_nonempty _)
  have hS : uv_at S k = {c} := uv_max_at ..
  refine ⟨S,?_,?_⟩
  · change uv_at S i ⊆ W
    rw [← uv_exact S r,hS,Set.image_singleton]
    exact singleton_subset_iff.mpr (hRK (uv_exact_mem R r hc))
  · have h₁ : l S ∈ c.1.1 := by
      apply (uv_margin_single k.1 _ _).mp
      rw [← hl S k,hS,Set.image_singleton]
    have h₂ : (s.1.block c.1).1 ⊆ U := by
      rcases (s.1.block c.1).2.2 with e|e
      · rw [e]
      · have hm := s.1.subset c.1 (he.symm ▸ hu)
        rw [e] at hm
        exact (hm t specializes_rfl (ht.mem_open hU.1 hyU)).elim
    exact h₂ (s.1.subset _ h₁)

/-- 一般左边缘投影满足回溯：对 y ⤳ π(R) 实现一个关系逐级包含于 R 的 S，
且 π(S)=y；不是从连续性直接推断 p-morphism。 -/
theorem uv_left_map (hx : UVSpace X) (hy : CoroClosed Y) :
    ∃ l : Family X Y → X, uv_map l ∧
      ∀ R (i : GIdx X Y), Prod.fst '' uv_at R i = uv_margin i.1 (l R) := by
  obtain ⟨l,hspec,hl⟩ := uv_left_spectral hx hy
  refine ⟨l,⟨hspec,?_⟩,hl⟩
  intro R y hyR
  have hpre (U : Set X) (hU : CORO U) : CORO (l ⁻¹' U) := by
    obtain ⟨K,hK,rfl⟩ := uv_left_preimage hx.closed hy hl U hU
    exact (uv_cyl_characterize hx.closed hy _).mpr hK
  let B : FilterBasis (Family X Y) := {
    sets := {V | ∃ U, CORO U ∧ y ∈ U ∧ ∃ K ∈ uv_Cyls X Y, R ∈ K ∧ V = K ∩ l ⁻¹' U}
    nonempty := ⟨_,univ,uv_coro_univ hx.closed,mem_univ _,univ,uv_Cyls_univ hx.closed hy,mem_univ _,rfl⟩
    inter_sets := by
      rintro _ _ ⟨U,hU,hu,K,hK,hk,rfl⟩ ⟨V,hV,hv,L,hL,hl',rfl⟩
      refine ⟨_,⟨U∩V,hx.closed.inter hU hV,⟨hu,hv⟩,K∩L,
        uv_Cyls_inter hx.closed hy hK hL,⟨hk,hl'⟩,rfl⟩,?_⟩
      exact fun _ ⟨⟨a,b⟩,c,d⟩ ↦ ⟨⟨a,c⟩,b,d⟩ }
  have hB : B.filter.NeBot := by
    constructor; intro e
    have hm : (∅ : Set (Family X Y)) ∈ B.filter := e ▸ Filter.mem_bot
    obtain ⟨_,⟨U,hU,hu,K,hK,hk,rfl⟩,he⟩ := B.mem_filter_iff.mp hm
    obtain ⟨S,hSK,hSU⟩ := uv_left_witness hx hy hl hyR hU hu hK hk
    exact he ⟨hSK,hSU⟩
  obtain ⟨S,hS⟩ := uv_grid_realize hx.closed hy B.filter hB
  refine ⟨S,?_,?_⟩
  · apply uv_family_spec.mpr
    intro i
    apply (hS _ (uv_cyl_coro hx.closed hy i _)).mp
    exact B.mem_filter_iff.mpr ⟨_,⟨univ,uv_coro_univ hx.closed,mem_univ _,
      _,⟨i,uv_at R i,rfl⟩,Subset.rfl,rfl⟩,inter_subset_left⟩
  · apply uv_coro_ext hx
    intro U hU
    change S ∈ l ⁻¹' U ↔ y ∈ U
    rw [← hS _ (hpre U hU)]
    constructor
    · intro hm
      by_contra hn
      obtain ⟨V,⟨W,hW,hw,K,hK,hk,rfl⟩,he⟩ := B.mem_filter_iff.mp hm
      have H : ¬ (∀ z, z ⤳ y → ∃ t, t ⤳ z ∧ t ∈ U) := fun h ↦ hn (hU.2.2 y h)
      classical
      push Not at H
      obtain ⟨z,hz,hzU⟩ := H
      have hN : z ∈ uv_neg U := fun t ht hm ↦ hzU t ht hm
      obtain ⟨T,hTK,hTU⟩ := uv_left_witness hx hy hl (hz.trans hyR)
        (hx.closed.inter hW (hx.closed.neg hU)) ⟨hz.mem_open hW.1 hw,hN⟩ hK hk
      exact hTU.2 (l T) specializes_rfl (he ⟨hTK,hTU.1⟩)
    · intro hu
      exact B.mem_filter_iff.mpr ⟨_,⟨U,hU,hu,univ,uv_Cyls_univ hx.closed hy,mem_univ _,rfl⟩,inter_subset_right⟩

theorem uv_right_map (hx : CoroClosed X) (hy : UVSpace Y) :
    ∃ r : Family X Y → Y, uv_map r ∧
      ∀ R (i : GIdx X Y), Prod.snd '' uv_at R i = uv_margin i.2 (r R) := by
  obtain ⟨l,hl,h⟩ := uv_left_map hy hx
  exact ⟨l ∘ uv_swap,map_comp hl (homeo_map uv_swap_homeo),fun R i ↦
    (Set.image_image Prod.fst Prod.swap (uv_at R i)).symm.trans (h (uv_swap R) (i.2,i.1))⟩

/-- 原论文上集拓扑：原空间特化序的 Alexandrov 上集拓扑。 -/
abbrev UVUp (X : Type*) [TopologicalSpace X] := Topology.WithUpperSet (Specialization X)

def uv_up_of : UVUp X ≃ X :=
  Topology.WithUpperSet.ofUpperSet.trans Specialization.ofEquiv

def uv_up_set (U : Set X) : Set (UVUp X) := uv_up_of ⁻¹' U

theorem uv_neg_interior (U : Set X) :
    uv_up_set (uv_neg U) = interior (uv_up_set U)ᶜ := by
  ext x
  rw [mem_interior_iff_mem_nhds,Topology.IsUpperSet.nhds_eq_principal_Ici]
  exact Iff.rfl

/-- CORO 的关系定义与原文的紧开、上集拓扑正规开定义完全相同。 -/
theorem uv_coro_topology (U : Set X) :
    CORO U ↔ IsOpen U ∧ IsCompact U ∧ interior (closure (uv_up_set U)) = uv_up_set U := by
  have H (x : UVUp X) : x ∈ interior (closure (uv_up_set U)) ↔
      ∀ y, y ⤳ uv_up_of x → ∃ z, z ⤳ y ∧ z ∈ U := by
    rw [mem_interior_iff_mem_nhds,Topology.IsUpperSet.nhds_eq_principal_Ici,
      Topology.IsUpperSet.closure_eq_lowerClosure]
    change (∀ ⦃y : X⦄, y ⤳ uv_up_of x → ∃ z ∈ U, z ⤳ y) ↔ _
    constructor
    · intro h y hy; obtain ⟨z,hu,hz⟩ := h hy; exact ⟨z,hz,hu⟩
    · intro h y hy; obtain ⟨z,hz,hu⟩ := h y hy; exact ⟨z,hu,hz⟩
  refine and_congr_right fun hU ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    exact Set.ext fun x ↦ ⟨fun hx ↦ h (uv_up_of x) ((H x).mp hx),
      fun hx ↦ (H x).mpr fun y hy ↦ ⟨y,specializes_rfl,hy.mem_open hU hx⟩⟩
  · intro h x hx
    have H' : uv_up_of.symm x ∈ interior (closure (uv_up_set U)) := (H _).mpr (by simpa using hx)
    rw [h] at H'
    exact H'

/-- 定义 5.1 的 CORO 布尔代数真滤子，直接以紧正规开集为成员。 -/
structure CoroProperFilter (X : Type*) [TopologicalSpace X] where
  sets : Set (Set X)
  coro {U : Set X} : U ∈ sets → CORO U
  top : univ ∈ sets
  proper : ∅ ∉ sets
  inter {U V : Set X} : U ∈ sets → V ∈ sets → U ∩ V ∈ sets
  up {U V : Set X} : U ∈ sets → CORO V → U ⊆ V → V ∈ sets

/-- 原文真滤子取所有集合上的上闭包，不添加新的数学假设。 -/
def uv_coro_filter (F : CoroProperFilter X) : Filter X where
  sets := {U | ∃ V ∈ F.sets, V ⊆ U}
  univ_sets := ⟨univ,F.top,subset_univ _⟩
  sets_of_superset := fun ⟨V,hV,hsub⟩ h ↦ ⟨V,hV,hsub.trans h⟩
  inter_sets := fun ⟨V,hV,hsub⟩ ⟨W,hW,hsub'⟩ ↦
    ⟨V∩W,F.inter hV hW,inter_subset_inter hsub hsub'⟩

private theorem uv_coro_filter_nebot (F : CoroProperFilter X) : (uv_coro_filter F).NeBot := by
  constructor; intro e
  have h : (∅ : Set X) ∈ uv_coro_filter F := e ▸ Filter.mem_bot
  obtain ⟨V,hV,h⟩ := h
  exact F.proper ((subset_empty_iff.mp h) ▸ hV)

theorem uv_coro_filter_mem (F : CoroProperFilter X) {U : Set X} (hU : CORO U) :
    U ∈ uv_coro_filter F ↔ U ∈ F.sets :=
  ⟨fun ⟨_,h,hsub⟩ ↦ F.up h hU hsub,fun h ↦ ⟨U,h,Subset.rfl⟩⟩

def uv_coro_restrict (hc : CoroClosed X) (F : Filter X) (hF : F.NeBot) :
    CoroProperFilter X where
  sets := {U | CORO U ∧ U ∈ F}
  coro h := h.1
  top := ⟨uv_coro_univ hc,Filter.univ_mem⟩
  proper h := hF.ne (Filter.empty_mem_iff_bot.mp h.2)
  inter h k := ⟨hc.inter h.1 k.1,Filter.inter_mem h.2 k.2⟩
  up h hV hsub := ⟨hV,Filter.mem_of_superset h.2 hsub⟩

/-- 所用 UVSpace 不是比定义 5.1 更强的表示假设：与逐字的 CORO 真滤子实现条件等价。 -/
theorem uv_space_def :
    UVSpace X ↔ T0Space X ∧ CoroClosed X ∧
      TopologicalSpace.IsTopologicalBasis {U : Set X | CORO U} ∧
      ∀ F : CoroProperFilter X, ∃ x : X, ∀ U, CORO U → (U ∈ F.sets ↔ x ∈ U) := by
  constructor
  · intro h
    refine ⟨h.t0,h.closed,h.basis,fun F ↦ ?_⟩
    obtain ⟨x,hx⟩ := h.realize (uv_coro_filter F) (uv_coro_filter_nebot F) (by
      rintro U ⟨V,hV,hsub⟩
      exact ⟨V,⟨V,hV,Subset.rfl⟩,F.coro hV,hsub⟩)
    exact ⟨x,fun U hU ↦ (uv_coro_filter_mem F hU).symm.trans (hx U hU)⟩
  · rintro ⟨ht,hc,hb,h⟩
    refine ⟨ht,hc,hb,fun F hF _ ↦ ?_⟩
    obtain ⟨x,hx⟩ := h (uv_coro_restrict hc F hF)
    exact ⟨x,fun U hU ↦ ⟨fun hm ↦ (hx U hU).mp ⟨hU,hm⟩,
      fun hm ↦ ((hx U hU).mpr hm).2⟩⟩

/-- 此前的有限原子空间确实满足定义 5.1，而不仅有 UV 映射的拓扑结构。 -/
theorem uv_finite_space [Finite A] : UVSpace (Pt A) where
  t0 := (t0Space_iff_inseparable _).mpr fun x y h ↦ by
    obtain ⟨h₁,h₂⟩ := inseparable_iff_specializes_and.mp h
    exact pt_ext (Subset.antisymm (pt_spec.mp h₁) (pt_spec.mp h₂))
  closed := uv_finite_coroClosed
  basis := TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) (by
    intro x U hx ho
    refine ⟨uv_basic x.1,(pt_coro _).mpr ⟨_,rfl⟩,Subset.rfl,?_⟩
    exact fun y hy ↦ (pt_spec.mpr hy).mem_open ho hx)
  realize F hF hb := by
    have : Finite (Pt A) := inferInstanceAs (Finite {s : Set A // s.Nonempty})
    obtain ⟨S,rfl⟩ := Filter.eq_principal_of_finite F
    obtain ⟨V,hV,hC,hVS⟩ := hb S Subset.rfl
    have he : V = S := Subset.antisymm hVS hV
    obtain ⟨W,hW⟩ := (pt_coro V).mp hC
    have hs : S.Nonempty := Filter.principal_neBot_iff.mp hF
    have hSW : S = uv_basic W := he.symm.trans hW
    obtain ⟨t,ht⟩ := hs
    have hsub : t.1 ⊆ W := by
      change t ∈ uv_basic W
      rwa [← hSW]
    let x : Pt A := ⟨W,t.2.mono hsub⟩
    refine ⟨x,fun U hU ↦ ?_⟩
    change S ⊆ U ↔ x ∈ U
    rw [hSW]
    exact ⟨fun h ↦ h Subset.rfl,fun h y hy ↦ (pt_spec.mpr (show y.1 ⊆ x.1 from hy)).mem_open hU.1 h⟩

/-- 有限幂集代数上，原子划分细化每个实际 CORO 划分。 -/
theorem uv_atom_finest [Finite A] (p : Part (Pt A)) :
    Nonempty (Refinement uv_atomPart p) := by
  have H (u : (uv_atomPart (A := A)).blocks) : ∃ v : p.blocks, u.1 ⊆ v.1 := by
    obtain ⟨a,ha⟩ := u.2
    obtain ⟨y,hy,v,hv⟩ := p.dense (uv_atom a)
    have he := sub_atom (pt_spec.mp hy)
    refine ⟨v,?_⟩
    rw [← ha]
    intro t ht
    have ht' : t = uv_atom a := sub_atom ht
    exact ht'.symm ▸ (he ▸ hv)
  choose f hf using H
  exact ⟨f,hf⟩

/-- 在真实网格空间中，从最细原子网格读取整个点；不依赖另一个有限模型的定义。 -/
def uv_family_atoms [Finite A] [Finite B] :
    Family (Pt A) (Pt B) ≃ₜ Pt ((uv_atomPart (A := A)).blocks × (uv_atomPart (A := B)).blocks) where
  toFun R := R.stage uv_atomPart uv_atomPart
  invFun W := uv_max_point (uv_atomPart,uv_atomPart) W.1 W.2
  left_inv R := by
    let S := uv_max_point (uv_atomPart,uv_atomPart) (R.stage uv_atomPart uv_atomPart).1
      (R.stage uv_atomPart uv_atomPart).2
    have h : S.stage = R.stage := funext fun p ↦ funext fun q ↦ by
      obtain ⟨a⟩ := uv_atom_finest p
      obtain ⟨b⟩ := uv_atom_finest q
      rw [← S.exact_image a b,← R.exact_image a b]
      congr 1
      exact Subtype.ext (uv_max_at ..)
    have E (a b : Family (Pt A) (Pt B)) (e : a.stage = b.stage) : a = b := by
      cases a; cases b; cases e; rfl
    exact E _ _ h
  right_inv W := Subtype.ext (uv_max_at ..)
  continuous_toFun := by
    apply continuous_def.mpr
    intro U hU
    have h : (fun R : Family (Pt A) (Pt B) ↦ R.stage uv_atomPart uv_atomPart) ⁻¹' U =
        ⋃ W ∈ U, uv_cylinder uv_atomPart uv_atomPart W.1 := by
      ext R
      constructor
      · intro h; exact mem_iUnion₂.mpr ⟨R.stage uv_atomPart uv_atomPart,h,Subset.rfl⟩
      · intro h
        obtain ⟨W,hW,hsub⟩ := mem_iUnion₂.mp h
        exact hU hsub hW
    rw [h]
    exact isOpen_biUnion fun W _ ↦ TopologicalSpace.isOpen_generateFrom_of_mem ⟨_,_,_,rfl⟩
  continuous_invFun := continuous_generateFrom_iff.mpr <| by
    rintro _ ⟨p,q,W,rfl⟩
    obtain ⟨a⟩ := uv_atom_finest p
    obtain ⟨b⟩ := uv_atom_finest q
    intro S T hTS hS
    let i : GIdx (Pt A) (Pt B) := (uv_atomPart,uv_atomPart)
    let j : GIdx (Pt A) (Pt B) := (p,q)
    let r : Arrow i j := (a,b)
    change uv_at (uv_max_point i T.1 T.2) j ⊆ W
    change uv_at (uv_max_point i S.1 S.2) j ⊆ W at hS
    rw [← uv_exact _ r,uv_max_at] at hS ⊢
    exact (Set.image_mono hTS).trans hS

theorem uv_atom_block_count [Finite A] :
    Nat.card (uv_atomPart (A := A)).blocks = Nat.card A := by
  let f (a : A) : (uv_atomPart (A := A)).blocks := ⟨uv_basic {a},a,rfl⟩
  have hb : Function.Bijective f := ⟨fun a b h ↦ by
    have he : uv_basic {a} = uv_basic {b} := congrArg Subtype.val h
    have ha : uv_atom a ∈ uv_basic {a} := Subset.rfl
    exact ((he ▸ ha : uv_atom a ∈ uv_basic {b}) (Set.mem_singleton a)),
    fun u ↦ by obtain ⟨a,ha⟩ := u.2; exact ⟨a,Subtype.ext ha⟩⟩
  exact Nat.card_congr (Equiv.ofBijective f hb).symm

/-- 直接的一般网格构造用于 UV(4) 时有 15 点，而非笛卡尔底集的 9 点。 -/
theorem uv_actual_four_example :
    Nat.card (Family (Pt (Fin 2)) (Pt (Fin 2))) = 15 := by
  have : Finite (uv_atomPart (A := Fin 2)).blocks := (uv_atomPart (A := Fin 2)).finite
  rw [Nat.card_congr (uv_family_atoms (A := Fin 2) (B := Fin 2)).toEquiv,
    uv_point_count,Nat.card_prod,uv_atom_block_count,Nat.card_fin]
  decide

universe u

/-- Remark 8.26 的完整答案：由输入空间的有限紧正规开划分所定义的实际网格空间，
连同取边缘的 UV 投影，在 UV-map 范畴中是积。源空间与两个因子可任意，
包括空空间；配对就是可达共同细化格子的关系 (8)，而且唯一。 -/
theorem uv_general_product (hx : UVSpace X) (hy : UVSpace Y) :
    UVSpace (Family X Y) ∧ ∃ (l : Family X Y → X) (r : Family X Y → Y),
    (uv_map l ∧ uv_map r) ∧
    (∀ R (i : GIdx X Y), Prod.fst '' uv_at R i = uv_margin i.1 (l R) ∧
      Prod.snd '' uv_at R i = uv_margin i.2 (r R)) ∧
    ∀ (Z : Type u) [TopologicalSpace Z], UVSpace Z →
      ∀ (f : Z → X) (g : Z → Y) (hf : uv_map f) (hg : uv_map g),
      let h := uv_pair_family f g hf hg
      uv_map h ∧ l ∘ h = f ∧ r ∘ h = g ∧
        ∀ k : Z → Family X Y, uv_map k → l ∘ k = f → r ∘ k = g → k = h := by
  obtain ⟨l,hl,hL⟩ := uv_left_map hx hy.closed
  obtain ⟨r,hr,hR⟩ := uv_right_map hx.closed hy
  refine ⟨uv_family_space hx.closed hy.closed,l,r,⟨hl,hr⟩,fun R i ↦ ⟨hL R i,hR R i⟩,?_⟩
  intro Z _ hz f g hf hg
  let h := uv_pair_family f g hf hg
  refine ⟨uv_pair_map hx.closed hy.closed hz hf hg,?_,?_,?_⟩
  · funext z
    apply uv_margin_ext hx
    intro p
    let i : GIdx X Y := (p,uv_unitPart hy.closed)
    exact (hL (h z) i).symm.trans (uv_pair_margins hf hg z i.1 i.2).1
  · funext z
    apply uv_margin_ext hy
    intro q
    let i : GIdx X Y := (uv_unitPart hx.closed,q)
    exact (hR (h z) i).symm.trans (uv_pair_margins hf hg z i.1 i.2).2
  · intro k hk he he'
    apply uv_pair_unique_margins hx.closed hy.closed hf hg hk
    intro z p q
    exact ⟨(hL (k z) (p,q)).trans (congrArg (uv_margin p) (congrFun he z)),
      (hR (k z) (p,q)).trans (congrArg (uv_margin q) (congrFun he' z))⟩

end GeneralGrid
end UVGrid
