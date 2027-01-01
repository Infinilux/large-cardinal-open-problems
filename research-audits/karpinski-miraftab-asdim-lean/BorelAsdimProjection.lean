module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Tactic.Group
public import Mathlib.Data.Set.Card.Arithmetic

/-! # Borel 渐近维数的两类正向投影定理
对应 Karpinski–Miraftab Q7.2 配套纸稿 §4；使用原稿的局部组件划分。
用任意等变可测投影表述，特别适用诱导作用到陪集空间的投影。 -/

@[expose] public section

namespace BorelAsdimProjection

open Set MeasureTheory SimpleGraph
open scoped ENat

/-- 离散群的整数值真对称长度；通常取有限生成集的字长。 -/
structure A_Len (G : Type*) [Group G] where
  len : G → ℕ
  one : len 1 = 0
  inv (g) : len g⁻¹ = len g
  mul (g h) : len (g*h) ≤ len g + len h
  finite (r : ℕ) : {g | len g ≤ r}.Finite

variable {G X Y : Type*} [Group G] [MulAction G X]

def A_ball (ℓ : A_Len G) (r : ℕ) (x : X) : Set X :=
  {y | ∃ g : G, ℓ.len g ≤ r ∧ g • x = y}

theorem A_ball_image (ℓ : A_Len G) (r : ℕ) (x : X) :
    A_ball ℓ r x = (fun g : G => g•x) '' {g | ℓ.len g≤r} := by
  ext y; rfl

theorem A_ball_symm {ℓ : A_Len G} {r : ℕ} {x y : X} (h : y ∈ A_ball ℓ r x) :
    x ∈ A_ball ℓ r y := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨g⁻¹,by simpa [ℓ.inv] using hg,inv_smul_smul g x⟩

theorem A_ball_add {ℓ : A_Len G} {r s : ℕ} {x y z : X}
    (h : y ∈ A_ball ℓ r x) (k : z ∈ A_ball ℓ s y) : z ∈ A_ball ℓ (r+s) x := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := k
  exact ⟨t*g,(ℓ.mul _ _).trans (by omega),mul_smul ..⟩

theorem A_ball_mono {ℓ : A_Len G} {r s : ℕ} {x : X} (h : r≤s) :
    A_ball ℓ r x ⊆ A_ball ℓ s x := fun _ ⟨g,hg,e⟩ => ⟨g,hg.trans h,e⟩

/-- 原稿的划分定义：Borel 等价关系、统一有界类直径及球相交重数。 -/
def A_dim [MeasurableSpace X] (ℓ : A_Len G) (k : ℕ) : Prop :=
  ∀ r : ℕ, ∃ E : Setoid X, MeasurableSet {p : X × X | E.r p.1 p.2} ∧
    (∃ R, ∀ x y, E.r x y → y ∈ A_ball ℓ R x) ∧
    ∀ x, ((Quotient.mk E) '' A_ball ℓ r x).encard ≤ ((k+1 : ℕ) : ℕ∞)

/-- 每个半径 2r 的步长局限于同一个基底等价类。 -/
def A_graph (ℓ : A_Len G) (r : ℕ) (p : X → Y) (E : Setoid Y) : SimpleGraph X where
  Adj x y := x ≠ y ∧ E.r (p x) (p y) ∧ y ∈ A_ball ℓ (2*r) x
  symm := ⟨fun _ _ ⟨h,e,hb⟩ => ⟨h.symm,E.symm e,A_ball_symm hb⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem A_reach_class {ℓ : A_Len G} {r : ℕ} {p : X → Y} {E : Setoid Y} {x y : X}
    (h : (A_graph ℓ r p E).Reachable x y) : E.r (p x) (p y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact E.refl _
  | cons h _ ih => exact E.trans h.2.1 ih

theorem A_walk_ball {ℓ : A_Len G} {r : ℕ} {p : X → Y} {E : Setoid Y} {x y : X}
    (w : (A_graph ℓ r p E).Walk x y) : y ∈ A_ball ℓ ((2*r)*w.length) x := by
  induction w with
  | nil => exact ⟨1,by simp [ℓ.one],one_smul ..⟩
  | cons h w ih =>
    have hb := A_ball_add h.2.2 ih
    simpa [Nat.mul_add,Nat.mul_one,Nat.add_comm] using hb

/-- 简单路径的长度严格小于有限组件大小。 -/
theorem A_reach_bound {ℓ : A_Len G} {r M : ℕ} {p : X → Y} {E : Setoid Y}
    {x y : X} (h : (A_graph ℓ r p E).Reachable x y)
    (hc : {z | (A_graph ℓ r p E).Reachable x z}.encard ≤ (M : ℕ∞)) :
    y ∈ A_ball ℓ ((2*r)*M) x := by
  classical
  obtain ⟨w,hw⟩ := h.exists_isPath
  have hs : (↑w.support.toFinset : Set X) ⊆ {z | (A_graph ℓ r p E).Reachable x z} :=
    fun z hz => w.reachable_of_mem_support w.start_mem_support (by simpa using hz)
  have he := (encard_le_encard hs).trans hc
  rw [encard_coe_eq_coe_finsetCard,List.toFinset_card_of_nodup hw.support_nodup,Walk.length_support] at he
  have hl : w.length ≤ M := by exact_mod_cast (le_trans (show (w.length : ℕ∞) ≤ ↑(w.length+1) by simp) he)
  exact A_ball_mono (Nat.mul_le_mul_left _ hl) (A_walk_ball w)

/-- 有限步路径可由可数的群乘子选择逐步生成，故组件关系 Borel。 -/
def A_steps (ℓ : A_Len G) (r : ℕ) (p : X → Y) (E : Setoid Y) : ℕ → X → X → Prop
  | 0,x,y => x=y
  | n+1,x,y => ∃ g : G, ℓ.len g≤2*r ∧ E.r (p x) (p (g•x)) ∧ A_steps ℓ r p E n (g•x) y

theorem A_reach_steps (ℓ : A_Len G) (r : ℕ) (p : X → Y) (E : Setoid Y) (x y : X) :
    (A_graph ℓ r p E).Reachable x y ↔ ∃ n, A_steps ℓ r p E n x y := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨0,rfl⟩
    | cons h w ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨g,hg,he⟩ := h.2.2
      exact ⟨n+1,g,hg,he.symm ▸ h.2.1,he.symm ▸ hn⟩
  · rintro ⟨n,hn⟩
    induction n generalizing x with
    | zero => cases hn; exact Reachable.rfl
    | succ n ih =>
      obtain ⟨g,hg,he,h⟩ := hn
      have hh : (A_graph ℓ r p E).Reachable x (g•x) := by
        by_cases e : x=g•x
        · rw [← e]
        · exact Adj.reachable ⟨e,he,g,hg,rfl⟩
      exact hh.trans (ih _ h)

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq X] [Countable G]

theorem A_reach_borel (ℓ : A_Len G) (r : ℕ) {p : X → Y} (hp : Measurable p)
    (E : Setoid Y) (hE : MeasurableSet {q : Y × Y | E.r q.1 q.2})
    (ha : ∀ g : G, Measurable (fun x : X => g•x)) :
    MeasurableSet {q : X × X | (A_graph ℓ r p E).Reachable q.1 q.2} := by
  have hm (n : ℕ) : MeasurableSet {q : X × X | A_steps ℓ r p E n q.1 q.2} := by
    induction n with
    | zero => exact measurableSet_eq_fun measurable_fst measurable_snd
    | succ n ih =>
      have e : {q : X × X | A_steps ℓ r p E (n+1) q.1 q.2} =
        ⋃ g : G, if ℓ.len g≤2*r then
          (fun q : X × X => (p q.1,p (g•q.1))) ⁻¹' {q : Y × Y | E.r q.1 q.2} ∩
          (fun q : X × X => (g•q.1,q.2)) ⁻¹' {q : X × X | A_steps ℓ r p E n q.1 q.2}
        else ∅ := by ext q; simp [A_steps]
      rw [e]
      refine MeasurableSet.iUnion fun g => ?_
      by_cases h : ℓ.len g≤2*r
      · rw [ite_eq_left h]
        exact (hE.preimage ((hp.comp measurable_fst).prodMk (hp.comp ((ha g).comp measurable_fst)))).inter
          (ih.preimage (((ha g).comp measurable_fst).prodMk measurable_snd))
      · simp [h]
  have e : {q : X × X | (A_graph ℓ r p E).Reachable q.1 q.2} =
      ⋃ n, {q : X × X | A_steps ℓ r p E n q.1 q.2} := by
    ext q; simpa only [mem_iUnion,mem_ofPred_eq] using (A_reach_steps ℓ r p E q.1 q.2)
  rw [e]
  exact .iUnion hm

variable [MulAction G Y]

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq X] [Countable G] in
/-- 球在每个基底类内至多遇见一个新组件。 -/
theorem A_multiplicity (ℓ : A_Len G) (r k : ℕ) (p : X → Y)
    (he : ∀ (g : G) (x : X), p (g•x)=g•p x) (E : Setoid Y)
    (hE : ∀ y, ((Quotient.mk E) '' A_ball ℓ r y).encard ≤ ((k+1 : ℕ) : ℕ∞)) (x : X) :
    ((Quotient.mk (A_graph ℓ r p E).reachableSetoid) '' A_ball ℓ r x).encard ≤ ((k+1 : ℕ) : ℕ∞) := by
  let T := (A_graph ℓ r p E).reachableSetoid
  let f : Quotient T → Quotient E := Quotient.lift (fun z => Quotient.mk E (p z))
    (fun _ _ h => Quotient.sound (A_reach_class h))
  have hm : Set.MapsTo f ((Quotient.mk T) '' A_ball ℓ r x) ((Quotient.mk E) '' A_ball ℓ r (p x)) := by
    rintro _ ⟨y,⟨g,hg,rfl⟩,rfl⟩
    exact ⟨p (g•x),⟨g,hg,(he g x).symm⟩,rfl⟩
  have hj : Set.InjOn f ((Quotient.mk T) '' A_ball ℓ r x) := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ eq
    have hbase : E.r (p y) (p z) := Quotient.exact eq
    have hb := A_ball_add (A_ball_symm hy) hz
    have hh : (A_graph ℓ r p E).Reachable y z := by
      by_cases e : y=z
      · rw [e]
      · exact Adj.reachable ⟨e,hbase,by simpa [two_mul] using hb⟩
    exact Quotient.sound hh
  exact (encard_le_encard_of_injOn hm hj).trans (hE (p x))


omit [MeasurableSpace Y] [Countable G] in
/-- 对一个基底类选择长度不超过 R 的重心化乘子。 -/
private theorem A_center (ℓ : A_Len G) (E : Setoid Y) (R : ℕ)
    (hd : ∀ a b, E.r a b → b∈A_ball ℓ R a) (c : Y) :
    ∃ u : Y → G, ∀ y, E.r c y → ℓ.len (u y)≤R ∧ u y • c = y := by
  classical
  have e (y : Y) : ∃ g : G, E.r c y → ℓ.len g≤R ∧ g•c=y := by
    by_cases h : E.r c y
    · obtain ⟨g,hl,hg⟩ := hd c y h
      exact ⟨g,fun _ => ⟨hl,hg⟩⟩
    · exact ⟨1,fun h' => (h h').elim⟩
  choose u hu using e
  exact ⟨u,hu⟩

noncomputable def A_size (ℓ : A_Len G) (R : ℕ) : ℕ := (ℓ.finite R).toFinset.card

omit [MeasurableSpace Y] [Countable G] in
private theorem A_class_size (ℓ : A_Len G) (E : Setoid Y) (R : ℕ)
    (hd : ∀ a b, E.r a b → b∈A_ball ℓ R a) (c : Y) :
    {y | E.r c y}.encard ≤ (A_size ℓ R : ℕ∞) := by
  have h := encard_le_encard (show {y | E.r c y} ⊆ A_ball ℓ R c from fun y hy => hd c y hy)
  rw [A_ball_image] at h
  exact h.trans ((encard_image_le _ _).trans_eq (ℓ.finite R).encard_eq_coe_toFinset_card)

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq X] [Countable G] [MulAction G Y] in
private theorem A_count_center (p : X → Y) (u : Y → G) (W : Set X) (C : Set Y) (T : Set X)
    (h : ∀ z∈W, p z∈C ∧ (u (p z))⁻¹ • z ∈ T) :
    W.encard ≤ C.encard*T.encard := by
  let f (z : X) := (p z,(u (p z))⁻¹ • z)
  have hm : MapsTo f W (C ×ˢ T) := h
  have hi : InjOn f W := by
    intro a ha b hb he
    have h₁ : p a=p b := congrArg Prod.fst he
    have h₂ : (u (p a))⁻¹ • a = (u (p a))⁻¹ • b := by
      simpa [h₁,f] using congrArg Prod.snd he
    exact (MulAction.injective _) h₂
  exact (encard_le_encard_of_injOn hm hi).trans_eq encard_prod

/-- 被同一个纤维稳定子连接的点。 -/
def A_stabOrbit (p : X → Y) (x : X) : Set X :=
  {z | ∃ g : G, g•p x = p x ∧ g•x=z}

/-- 每个稳定子是局部有限群：任意有限子集生成的子群有限。 -/
def A_stabLF (Y : Type*) [MulAction G Y] : Prop :=
  ∀ (c : Y) (S : Set G), S.Finite → (∀ g∈S, g•c=c) →
    (Subgroup.closure S : Set G).Finite

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq X] [Countable G] in
private theorem A_orbit_count (ℓ : A_Len G) (p : X → Y) (E : Setoid Y) (R r B : ℕ)
    (hd : ∀ a b, E.r a b → b∈A_ball ℓ R a) (he : ∀ (g : G) x, p (g•x)=g•p x)
    (hB : ∀ x, (A_stabOrbit (G := G) p x).encard ≤ (B : ℕ∞)) (x : X) :
    {z | (A_graph ℓ r p E).Reachable x z}.encard ≤ ((A_size ℓ R * B : ℕ) : ℕ∞) := by
  obtain ⟨u,hu⟩ := A_center ℓ E R hd (p x)
  let W := {z | (A_graph ℓ r p E).Reachable x z}
  have hmem (z) (hz : z∈W) : E.r (p x) (p z) ∧ (u (p z))⁻¹ • z ∈ A_stabOrbit (G := G) p x := by
    have hc := A_reach_class hz
    obtain ⟨w⟩ := hz
    obtain ⟨g,_,hg⟩ := A_walk_ball w
    refine ⟨hc, (u (p z))⁻¹*g,?_,?_⟩
    · rw [mul_smul,← he,hg,inv_smul_eq_iff]
      exact (hu _ hc).2.symm
    · rw [mul_smul,hg]
  have hb := A_count_center p u W {y | E.r (p x) y} (A_stabOrbit (G := G) p x) hmem
  apply hb.trans
  push_cast
  exact mul_le_mul' (A_class_size ℓ E R hd _) (hB x)

/-- 在有限环境球内，所有有限生成闭包的阶的统一上界。
无限闭包的 ncard 为零，它们不会作为下面的稳定子闭包使用。 -/
noncomputable def A_cap (ℓ : A_Len G) (d : ℕ) : ℕ :=
  ∑ T ∈ (ℓ.finite d).toFinset.powerset, (Subgroup.closure (T : Set G) : Set G).ncard

omit [Countable G] in
private theorem A_cap_bound (ℓ : A_Len G) (d : ℕ) {S : Set G}
    (hs : S ⊆ {g | ℓ.len g≤d}) (hfin : (Subgroup.closure S : Set G).Finite) :
    (Subgroup.closure S : Set G).encard ≤ (A_cap ℓ d : ℕ∞) := by
  classical
  let T := ((ℓ.finite d).subset hs).toFinset
  have hT : T ∈ (ℓ.finite d).toFinset.powerset := by
    apply Finset.mem_powerset.mpr
    intro g hg
    exact (ℓ.finite d).mem_toFinset.mpr (hs (by simpa [T] using hg))
  have he : (T : Set G)=S := by simp [T]
  have h := Finset.single_le_sum (f := fun t : Finset G => (Subgroup.closure (t : Set G) : Set G).ncard)
    (fun _ _ => Nat.zero_le _) hT
  rw [he] at h
  have hn : (Subgroup.closure S : Set G).encard = ((Subgroup.closure S : Set G).ncard : ℕ∞) := by
    exact hfin.cast_ncard_eq.symm
  rw [hn]
  exact_mod_cast h

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq X] [Countable G] in
/-- 重心化后每一步是同一个稳定子内的、长度至多 2R+2r 的元素。 -/
private theorem A_lf_count (ℓ : A_Len G) (p : X → Y) (E : Setoid Y) (R r : ℕ)
    (hd : ∀ a b, E.r a b → b∈A_ball ℓ R a) (he : ∀ (g : G) x, p (g•x)=g•p x)
    (hf : A_stabLF (G := G) Y) (x : X) :
    {z | (A_graph ℓ r p E).Reachable x z}.encard ≤
      ((A_size ℓ R * A_cap ℓ (2*R+2*r) : ℕ) : ℕ∞) := by
  obtain ⟨u,hu⟩ := A_center ℓ E R hd (p x)
  let S : Set G := {g | ℓ.len g≤2*R+2*r ∧ g•p x=p x}
  let H := Subgroup.closure S
  have hs : S ⊆ {g | ℓ.len g≤2*R+2*r} := fun _ h => h.1
  have hfin : (H : Set G).Finite := hf (p x) S ((ℓ.finite _).subset hs) fun _ h => h.2
  let a (z : X) := (u (p z))⁻¹ • z
  let T := (fun g : G => g•a x) '' (H : Set G)
  let W := {z | (A_graph ℓ r p E).Reachable x z}
  have hmem (z) (hz : z∈W) : E.r (p x) (p z) ∧ a z ∈ T := by
    have hr := (reachable_iff_reflTransGen x z).mp hz
    clear hz
    induction hr with
    | refl =>
      exact ⟨E.refl _,⟨1,H.one_mem,one_smul ..⟩⟩
    | @tail y z hy hstep ih =>
      obtain ⟨hyc,⟨k,hk,hek⟩⟩ := ih
      have hzc := E.trans hyc hstep.2.1
      obtain ⟨g,hg,hgz⟩ := hstep.2.2
      let t := (u (p z))⁻¹*g*u (p y)
      have ht : t∈S := by
        refine ⟨?_,?_⟩
        · have h₁ := ℓ.mul ((u (p z))⁻¹*g) (u (p y))
          have h₂ := ℓ.mul (u (p z))⁻¹ g
          rw [ℓ.inv] at h₂
          have hu₁ := (hu _ hzc).1
          have hu₂ := (hu _ hyc).1
          dsimp [t] at *
          omega
        ·
          rw [show t = (u (p z))⁻¹*g*u (p y) from rfl,mul_smul,mul_smul,(hu _ hyc).2,← he,hgz,
            inv_smul_eq_iff]
          exact (hu _ hzc).2.symm
      refine ⟨hzc,⟨t*k,H.mul_mem (Subgroup.subset_closure ht) hk,?_⟩⟩
      change (t*k)•a x = a z
      change k•a x = a y at hek
      rw [mul_smul,hek]
      change t • ((u (p y))⁻¹ • y) = (u (p z))⁻¹ • z
      simp only [t,mul_smul,smul_inv_smul,hgz]
  have hb := A_count_center p u W {y | E.r (p x) y} T hmem
  apply hb.trans
  push_cast
  exact mul_le_mul' (A_class_size ℓ E R hd _) ((encard_image_le _ _).trans (A_cap_bound ℓ _ hs hfin))

/-- 轨道基数一致有界时，诱导式投影不会提高 Borel 渐近维数。 -/
theorem A_dim_bounded_orbits (ℓ : A_Len G) (k : ℕ) (p : X → Y) (hp : Measurable p)
    (ha : ∀ g : G, Measurable (fun x : X => g•x))
    (he : ∀ (g : G) x, p (g•x)=g•p x) (hY : A_dim ℓ k (X := Y))
    (B : ℕ) (hB : ∀ x, (A_stabOrbit (G := G) p x).encard ≤ (B : ℕ∞)) : A_dim ℓ k (X := X) := by
  intro r
  obtain ⟨E,hE,⟨R,hd⟩,hballs⟩ := hY r
  refine ⟨(A_graph ℓ r p E).reachableSetoid,A_reach_borel ℓ r hp E hE ha,?_,?_⟩
  · exact ⟨2*r*(A_size ℓ R * B),fun x y h => A_reach_bound h (A_orbit_count ℓ p E R r B hd he hB x)⟩
  · exact A_multiplicity ℓ r k p he E hballs

/-- 基底稳定子局部有限时，诱导式投影同样不提高 Borel 渐近维数。 -/
theorem A_dim_locally_finite (ℓ : A_Len G) (k : ℕ) (p : X → Y) (hp : Measurable p)
    (ha : ∀ g : G, Measurable (fun x : X => g•x))
    (he : ∀ (g : G) x, p (g•x)=g•p x) (hY : A_dim ℓ k (X := Y))
    (hf : A_stabLF (G := G) Y) : A_dim ℓ k (X := X) := by
  intro r
  obtain ⟨E,hE,⟨R,hd⟩,hballs⟩ := hY r
  refine ⟨(A_graph ℓ r p E).reachableSetoid,A_reach_borel ℓ r hp E hE ha,?_,?_⟩
  · exact ⟨2*r*(A_size ℓ R * A_cap ℓ (2*R+2*r)),fun x y h => A_reach_bound h (A_lf_count ℓ p E R r hd he hf x)⟩
  · exact A_multiplicity ℓ r k p he E hballs


omit [Countable G] [MeasurableEq X] in
/-- 有限生成群的零维作用具有一致有界的轨道基数。 -/
theorem A_zero_uniform (ℓ : A_Len G)
    (hfg : ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤)
    (hdim : A_dim ℓ 0 (X := X)) :
    ∃ B : ℕ, ∀ x : X, (range (fun g : G => g•x)).encard ≤ (B : ℕ∞) := by
  classical
  obtain ⟨S,hS⟩ := hfg
  let r := S.sup ℓ.len
  obtain ⟨E,_,⟨R,hR⟩,hb⟩ := hdim r
  let H : Subgroup G :=
    {carrier := {g | ∀ x : X, E.r x (g•x)}
     one_mem' := fun x => by rw [one_smul]
     mul_mem' := fun ha hb x => by
       rw [mul_smul]
       exact E.trans (hb x) (ha _)
     inv_mem' := fun {g} ha x => by
       have he := ha (g⁻¹ • x)
       rw [smul_inv_smul] at he
       exact E.symm he}
  have hs : (S : Set G) ⊆ H := by
    intro g hg x
    have h := (encard_le_one_iff_subsingleton.mp (by simpa using hb x))
    have h₁ : Quotient.mk E x ∈ Quotient.mk E '' A_ball ℓ r x :=
      ⟨x,⟨1,by simp [ℓ.one],one_smul ..⟩,rfl⟩
    have h₂ : Quotient.mk E (g•x) ∈ Quotient.mk E '' A_ball ℓ r x :=
      ⟨g•x,⟨g,Finset.le_sup hg,rfl⟩,rfl⟩
    exact Quotient.exact (h h₁ h₂)
  have hall : (⊤ : Subgroup G) ≤ H := hS ▸ (Subgroup.closure_le _).mpr hs
  refine ⟨A_size ℓ R,fun x => ?_⟩
  have hsub : range (fun g : G => g•x) ⊆ A_ball ℓ R x := by
    rintro y ⟨g,rfl⟩
    exact hR _ _ (hall (show g∈(⊤ : Subgroup G) from trivial) x)
  rw [A_ball_image] at hsub
  exact (encard_le_encard hsub).trans ((encard_image_le _ _).trans_eq (ℓ.finite R).encard_eq_coe_toFinset_card)

section Induced

open QuotientGroup

variable {K Z : Type*} [Group K] [Countable K] (H : Subgroup K)
variable [MeasurableSpace Z] [MeasurableEq Z] [MulAction H Z]

/-- 陪集截面与诱导作用的显式 cocycle。截面是真实的右逆。 -/
structure A_Section where
  s : K ⧸ H → K
  right_inv (c : K ⧸ H) : QuotientGroup.mk (s c)=c

noncomputable def A_section : A_Section H := ⟨fun c => c.out,QuotientGroup.out_eq'⟩

def A_cocycle (s : A_Section H) (g : K) (c : K ⧸ H) : H :=
  ⟨(s.s (g•c))⁻¹*g*s.s c,by
    rw [mul_assoc]
    apply (QuotientGroup.eq (s := H)).mp
    rw [s.right_inv,← smul_eq_mul,← MulAction.Quotient.smul_mk,s.right_inv]⟩

omit [Countable K] in
theorem A_cocycle_mul (s : A_Section H) (g k : K) (c : K ⧸ H) :
    A_cocycle H s (g*k) c = A_cocycle H s g (k•c) * A_cocycle H s k c := by
  apply Subtype.ext
  simp only [A_cocycle,Subgroup.coe_mul,mul_smul]
  group

/-- 截面识别下的真实诱导空间 G/H × Z 的左作用。 -/
@[instance_reducible] def A_indAction (s : A_Section H) : MulAction K ((K ⧸ H) × Z) where
  smul g x := (g•x.1,A_cocycle H s g x.1 • x.2)
  one_smul x := by
    have e : A_cocycle H s 1 x.1 = 1 := by
      apply Subtype.ext
      simp [A_cocycle]
    apply Prod.ext
    · exact one_smul _ _
    · change A_cocycle H s 1 x.1 • x.2 = x.2
      rw [e,one_smul]
  mul_smul g k x := by
    apply Prod.ext
    · exact mul_smul ..
    · change A_cocycle H s (g*k) x.1 • x.2 = A_cocycle H s g (k•x.1) • (A_cocycle H s k x.1 • x.2)
      rw [A_cocycle_mul,mul_smul]

local instance : Countable (K ⧸ H) := QuotientGroup.mk_surjective.countable
local instance : MeasurableSpace (K ⧸ H) := ⊤
local instance : DiscreteMeasurableSpace (K ⧸ H) := ⟨fun _ => trivial⟩

local instance : MeasurableEq ((K ⧸ H) × Z) where
  measurableSet_diagonal := by
    let A := {p : ((K ⧸ H) × Z) × ((K ⧸ H) × Z) | p.1.1 = p.2.1}
    let B := {p : ((K ⧸ H) × Z) × ((K ⧸ H) × Z) | p.1.2 = p.2.2}
    have hA : MeasurableSet A := measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
    have hB : MeasurableSet B := measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
    have e : {p : ((K ⧸ H) × Z) × ((K ⧸ H) × Z) | p.1=p.2} = A ∩ B := by
      ext p; simp [A,B,Prod.ext_iff]
    change MeasurableSet {p : ((K ⧸ H) × Z) × ((K ⧸ H) × Z) | p.1=p.2}
    rw [e]
    exact hA.inter hB


omit [MeasurableEq Z] in
theorem A_ind_measurable (s : A_Section H) (ha : ∀ h : H, Measurable (fun z : Z => h•z)) (g : K) :
    letI := A_indAction (Z := Z) H s
    Measurable (fun x : (K ⧸ H) × Z => g•x) := by
  let := A_indAction (Z := Z) H s
  apply measurable_from_prod_countable_right
  intro c
  change Measurable (fun z : Z => (g•c,A_cocycle H s g c • z))
  exact measurable_const.prodMk (ha (A_cocycle H s g c))

/-- 原稿第一个正向条件的诱导作用版本。 -/
theorem A_ind_bounded (ℓ : A_Len K) (k B : ℕ) (s : A_Section H)
    (ha : ∀ h : H, Measurable (fun z : Z => h•z))
    (hY : A_dim ℓ k (X := K ⧸ H))
    (hb : ∀ z : Z, (range (fun h : H => h•z)).encard ≤ (B : ℕ∞)) :
    letI := A_indAction (Z := Z) H s
    A_dim ℓ k (X := (K ⧸ H) × Z) := by
  let := A_indAction (Z := Z) H s
  refine A_dim_bounded_orbits ℓ k Prod.fst measurable_fst (A_ind_measurable H s ha) (fun _ _ => rfl) hY B ?_
  intro x
  have hm : MapsTo Prod.snd (A_stabOrbit (G := K) Prod.fst x) (range fun h : H => h•x.2) := by
    rintro z ⟨g,hg,rfl⟩
    exact ⟨A_cocycle H s g x.1,rfl⟩
  have hi : InjOn Prod.snd (A_stabOrbit (G := K) Prod.fst x) := by
    rintro a ⟨g,hg,rfl⟩ b ⟨h,hh,rfl⟩ e
    exact Prod.ext (hg.trans hh.symm) e
  exact (encard_le_encard_of_injOn hm hi).trans (hb x.2)

/-- 群的局部有限性，直接采用有限集合生成的子群有限的定义。 -/
def A_groupLF (H : Subgroup K) : Prop :=
  ∀ S : Set H, S.Finite → (Subgroup.closure S : Set H).Finite

omit [Countable K] [MeasurableSpace Z] [MeasurableEq Z] [MulAction H Z] in
/-- 陪集稳定子是 H 的共轭；构造嵌入并证明有限生成闭包仍有限。 -/
theorem A_stab_of_LF (s : A_Section H) (hL : A_groupLF H) :
    A_stabLF (G := K) (K ⧸ H) := by
  intro c S hS hs
  let f : H →* K :=
    { toFun := fun h => s.s c * h * (s.s c)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp [Subgroup.coe_mul,mul_assoc] }
  have hinj : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    change s.s c * (a:K) * (s.s c)⁻¹ = s.s c * (b:K) * (s.s c)⁻¹ at he
    exact mul_left_cancel (mul_right_cancel he)
  let T : Set H := f ⁻¹' S
  have hTf : T.Finite := hS.preimage hinj.injOn
  have hfin := hL T hTf
  have hsub : S ⊆ (Subgroup.closure T).map f := by
    intro g hg
    let t := A_cocycle H s g c
    have ht : f t = g := by
      change s.s c * ((s.s (g•c))⁻¹*g*s.s c) * (s.s c)⁻¹ = g
      rw [hs g hg]
      group
    exact ⟨t,Subgroup.subset_closure (show f t ∈ S by rwa [ht]),ht⟩
  exact (hfin.image f).subset ((Subgroup.closure_le _).mpr hsub)

/-- 原稿第二个正向条件的诱导作用版本，不要求 H 正规。 -/
theorem A_ind_locally_finite (ℓ : A_Len K) (k : ℕ) (s : A_Section H)
    (ha : ∀ h : H, Measurable (fun z : Z => h•z))
    (hY : A_dim ℓ k (X := K ⧸ H)) (hL : A_groupLF H) :
    letI := A_indAction (Z := Z) H s
    A_dim ℓ k (X := (K ⧸ H) × Z) := by
  let := A_indAction (Z := Z) H s
  exact A_dim_locally_finite ℓ k Prod.fst measurable_fst (A_ind_measurable H s ha) (fun _ _ => rfl) hY
    (A_stab_of_LF H s hL)

/-- 原稿的直接推论：H 有限生成且作用零维时，诱导作用维数至多商作用维数。 -/
theorem A_ind_fg_zero (ℓ : A_Len K) (ℓH : A_Len H) (k : ℕ) (s : A_Section H)
    (ha : ∀ h : H, Measurable (fun z : Z => h•z))
    (hY : A_dim ℓ k (X := K ⧸ H)) (hfg : ∃ S : Finset H, Subgroup.closure (S : Set H) = ⊤)
    (hZ : A_dim ℓH 0 (X := Z)) :
    letI := A_indAction (Z := Z) H s
    A_dim ℓ k (X := (K ⧸ H) × Z) := by
  let := A_indAction (Z := Z) H s
  obtain ⟨B,hB⟩ := A_zero_uniform ℓH hfg hZ
  exact A_ind_bounded H ℓ k B s ha hY hB

end Induced

end BorelAsdimProjection
