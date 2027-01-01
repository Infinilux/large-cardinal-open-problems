module

public import Mathlib.Topology.Spectral.Hom
public import Mathlib.Topology.Compactness.Bases
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Setoid.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Choose

/-! # UV 空间的有限网格积与一般配对
有限原子集的幂集布尔代数，其真滤子由唯一的非空最小集合生成。点不是单个原子。
网格点是原子对的非空关系；两个投影取边缘，并非两个底集的笛卡尔积。

有限情形见 `uv_grid_product`。无限空间不再有最细划分；末节另证
配对的精确细化像、谱性与两个边缘，不在这里主张完整的一般范畴积。 -/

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

end GeneralGrid

end UVGrid
