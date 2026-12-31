import FoundationFree
import AbelianVariableRetractCheck

/-! 第 3 节的类型层证明。显式假设幂集判等；不编码一阶 ZF 模型或满足关系。 -/

namespace AbelianChoice
universe u w
set_option autoImplicit false
abbrev SetIndex (Y : Type u) := {p : Y → Prop // ∃ y, p y}
abbrev Elem {Y : Type u} (i : SetIndex Y) := {x : Y // i.val x}
def mem {Y : Type u} (i : SetIndex Y) (x : Y) := i.val x

def Size {Y : Type u} (i : SetIndex Y) (n : Nat) : Prop :=
  ∃ l : List (Elem i), l.Nodup ∧ (∀ x, x ∈ l) ∧ l.length = n

def HasSize {Y : Type u} (i : SetIndex Y) : Prop := ∃ n, Size i n

theorem size_unique {Y : Type u} {i : SetIndex Y} {n k : Nat}
    (hn : Size i n) (hk : Size i k) : n = k := by
  obtain ⟨l,hl,ha,rfl⟩ := hn
  obtain ⟨r,hr,hb,rfl⟩ := hk
  exact (perm_exact hl hr (fun x => ⟨fun _ => hb x, fun _ => ha x⟩)).length_eq

/-- 有限非单点块用基数，无限块用 2；单点上的约定不参与核的定义。 -/
def Prescribed {Y : Type u} (i : SetIndex Y) (m : Int) : Prop :=
  (∃ n, Size i n ∧ 2 ≤ n ∧ m = n) ∨
  ((∀ n, Size i n → n < 2) ∧ m = 2)

theorem prescribed_spec {Y : Type u} (i : SetIndex Y) [Decidable (HasSize i)] :
    (∃ m, Prescribed i m) ∧ (∀ m n, Prescribed i m → Prescribed i n → m = n) := by
  constructor
  · by_cases h : HasSize i
    · obtain ⟨n,hn⟩ := h
      by_cases h2 : 2 ≤ n
      · exact ⟨n,Or.inl ⟨n,hn,h2,rfl⟩⟩
      · exact ⟨2,Or.inr ⟨fun k hk => by rw [size_unique hk hn]; omega, rfl⟩⟩
    · exact ⟨2,Or.inr ⟨fun n hn => False.elim (h ⟨n,hn⟩),rfl⟩⟩
  · intro m n hm hn
    rcases hm with ⟨k,hk,hk2,rfl⟩ | ⟨hk,rfl⟩
    · rcases hn with ⟨l,hl,_,rfl⟩ | ⟨hl,_⟩
      · rw [size_unique hk hl]
      · have hh := hl k hk
        exfalso; omega
    · rcases hn with ⟨l,hl,hl2,_⟩ | ⟨_,rfl⟩
      · have hh := hk l hl
        exfalso; omega
      · rfl

private theorem size_singleton {Y : Type u} {i : SetIndex Y} {n : Nat}
    (hi : Size i n) (hn : n < 2) : ∃ x, Singleton mem i x := by
  obtain ⟨l,_,hl,hs⟩ := hi
  obtain ⟨x,hx⟩ := i.property
  refine ⟨x,hx,fun y hy => ?_⟩
  have h₁ := hl (⟨x,hx⟩ : Elem i)
  have h₂ := hl (⟨y,hy⟩ : Elem i)
  cases l with
  | nil => exact False.elim (List.not_mem_nil h₁)
  | cons a l =>
    cases l with
    | nil =>
      have e := (List.mem_singleton.mp h₂).trans (List.mem_singleton.mp h₁).symm
      exact congrArg Subtype.val e
    | cons b l =>
      change l.length + 1 + 1 = n at hs
      exfalso
      omega

private theorem singleton_size {Y : Type u} {i : SetIndex Y} {x : Y}
    (h : Singleton mem i x) : Size i 1 :=
  ⟨[⟨x,h.1⟩], by simp, fun y => List.mem_cons.mpr (Or.inl (Subtype.ext (h.2 _ y.property))),rfl⟩

private def subIndex {Y : Type u} (i : SetIndex Y) (p : Elem i → Prop)
    (hn : ∃ x, p x) : SetIndex Y := ⟨fun y => ∃ h : i.val y, p ⟨y,h⟩, by
      obtain ⟨x,hx⟩ := hn
      exact ⟨x.val,x.property,hx⟩⟩

private theorem build_subIndex {Y : Type u} (i : SetIndex Y) (p : Elem i → Prop)
    (r : List (Elem i)) (hr : r.Nodup) (hn : ∃ x, p x)
    (he : ∀ x, x ∈ r ↔ p x) : Size (subIndex i p hn) r.length := by
  let j := subIndex i p hn
  let f : ∀ x, x ∈ r → Elem j := fun x hx => ⟨x.val, x.property, (he _).mp hx⟩
  refine ⟨r.pmap f (fun _ h => h), ?_, ?_, by simp⟩
  · apply List.nodup_iff_pairwise_ne.mpr
    apply (List.pairwise_pmap (fun _ h => h)).mpr
    exact (List.nodup_iff_pairwise_ne.mp hr).imp (fun {_ _} h _ _ large =>
      h (Subtype.ext (congrArg (fun x : Elem j => x.val) large)))
  · intro x
    obtain ⟨hm,hp⟩ := x.property
    let a : Elem i := ⟨x.val,hm⟩
    exact List.mem_pmap.mpr ⟨a,(he a).mpr hp, Subtype.ext rfl⟩

private theorem elem_nonempty {Y : Type u} (i : SetIndex Y) : Nonempty (Elem i) := by
  obtain ⟨x,hx⟩ := i.property
  exact ⟨⟨x,hx⟩⟩

/-- 第 3 节只给非单点块配模数。索引直接取规定关系的图，
    不把从每个块挑出一次枚举、基数或起点的函数作为输入。 -/
abbrev NS_block (Y : Type u) :=
  {p : SetIndex Y × Int // Prescribed p.1 p.2 ∧ ¬ Size p.1 1}
abbrev NS_elem {Y : Type u} (b : NS_block Y) := Elem b.val.1
abbrev NS_mod {Y : Type u} (b : NS_block Y) := b.val.2

theorem ns_mod_ge {Y : Type u} (b : NS_block Y) : 2 ≤ NS_mod b := by
  unfold NS_mod
  rcases b.property.1 with ⟨n,_,hn,e⟩ | ⟨_,e⟩ <;> omega

section Assembly
variable {Y : Type u} [DecidableEq (Y → Prop)]

-- 这是显式的幂集判等条件；对非空 Y，比较常值谓词已经能判定任意命题。
-- 不从选择公理生成这一条件。单点集判等给出元素判等。
local instance ns_point_dec : DecidableEq Y := fun x y =>
  decidable_of_iff ((fun z : Y => z = x) = (fun z => z = y))
    ⟨fun h => Eq.mp (congrFun h x) rfl, fun h => h ▸ rfl⟩

local instance ns_size_dec (i : SetIndex Y) : Decidable (HasSize i) :=
  decidable_of_iff ((fun _ : Y => HasSize i) = (fun _ => True))
    ⟨fun h => i.property.elim (fun y _ => Eq.mpr (congrFun h y) trivial),
      fun h => funext (fun _ => propext ⟨fun _ => trivial, fun _ => h⟩)⟩

variable {B : Type w} (A : FreeCoordinates (X := @NS_elem Y) NS_mod B)

/-- 有限块取最小余数点集；无限块取非零支撑。同一块的模数由规定关系唯一确定。 -/
def ns_step (s t : SetIndex Y) : Prop :=
  ∃ (m : Int) (h : Prescribed s m ∧ ¬ Size s 1),
    ∀ y, mem t y ↔ ∃ hy : s.val y,
      let b : NS_block Y := ⟨(s,m),h⟩
      if HasSize s then A.FiniteStep b ⟨y,hy⟩ else A.Selected b ⟨y,hy⟩

private theorem ns_support (b : NS_block Y) :
    ∃ r : List (NS_elem b), r.Nodup ∧ (∃ x, A.Selected b x) ∧
      ∀ x, x ∈ r ↔ A.Selected b x := by
  have h2 := ns_mod_ge b
  obtain ⟨⟨l,hl⟩, hn⟩ := A.multiple_choice (fun c => elem_nonempty c.val.1) ns_mod_ge b
  obtain ⟨l',hn',hc⟩ := nodup_cover l
  obtain ⟨z,hz⟩ := A.lift_exists b (elem_nonempty b.val.1)
  let p := fun x : NS_elem b => decide (z.coeff ⟨b,x⟩ ≠ 0)
  refine ⟨l'.filter p, hn'.sublist List.filter_sublist, hn, fun x => ?_⟩
  simp only [List.mem_filter, p, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨z,hz,h.2⟩
  · rintro ⟨v,hv,hnz⟩
    have he := A.lift_unique (by omega) hv hz
    subst v
    exact ⟨hc x (hl x ⟨z,hz,hnz⟩), hnz⟩

include A in
/-- 一组同余核自由基给出 Y 的所有非空子集上的全域单值选择图。
    单点不需要基向量；在有限块上递降，只有无限块先走一步取有限支撑。 -/
theorem ns_kernel_choice :
    ∃ graph : SetIndex Y → Y → Prop,
      (∀ i x, graph i x → mem i x) ∧
      (∀ i, ∃ x, graph i x) ∧
      ∀ i x y, graph i x → graph i y → x = y := by
  refine ⟨Take mem (ns_step A), ?_, ?_, ?_⟩
  · intro i x hx
    apply take_mem mem (ns_step A) _ hx
    rintro s t ⟨m,h,e⟩ y hy
    exact ((e y).mp hy).elim (fun ht _ => ht)
  · apply take_total mem (ns_step A) Size
    · intro i n hi
      by_cases hsmall : n < 2
      · exact Or.inl (size_singleton hi hsmall)
      · have hbig : 2 ≤ n := by omega
        have hs : HasSize i := ⟨n,hi⟩
        let b : NS_block Y := ⟨(i,n),Or.inl ⟨n,hi,hbig,rfl⟩,
          fun h => hsmall (by rw [size_unique hi h]; decide)⟩
        obtain ⟨l,hl,ha,hn⟩ := hi
        obtain ⟨r,hr,hsz,hn',hp⟩ :=
          A.finite_step b l hl ha (by rw [hn]) (ns_mod_ge b)
        let p := A.FiniteStep b
        have hnon : ∃ x, p x := by
          obtain ⟨x,hx⟩ := hn'
          exact ⟨x,(hp _).mp hx⟩
        refine Or.inr ⟨subIndex i p hnon,r.length,⟨n,b.property,?_⟩,
          build_subIndex i p r hr hnon hp,by omega⟩
        intro y
        simp [mem,subIndex,hs,p,b]
    · intro i
      by_cases hs : HasSize i
      · exact Or.inl hs
      · let b : NS_block Y := ⟨(i,2),Or.inr ⟨fun n h => (hs ⟨n,h⟩).elim,rfl⟩,
          fun h => hs ⟨1,h⟩⟩
        obtain ⟨r,hr,hn,hp⟩ := ns_support A b
        let p := A.Selected b
        refine Or.inr ⟨subIndex i p hn,r.length,⟨2,b.property,?_⟩,
          build_subIndex i p r hr hn hp⟩
        intro y
        simp [mem,subIndex,hs,p,b]
  · intro i x y hx hy
    apply take_unique mem (ns_step A) _ _ hx hy
    · rintro s t u ⟨m,hm,h⟩ ⟨n,hn,g⟩
      have e := (prescribed_spec s).2 m n hm.1 hn.1
      subst n
      exact Subtype.ext (funext (fun y => propext ((h y).trans (g y).symm)))
    · rintro s t x hx ⟨_,hm,_⟩
      exact hm.2 (singleton_size hx)

/-- 第 6 节：用同一个实际回缩处理所有非空子集。无限块先取非零支撑，
有限非单点块按最小余数严格递降，直到只剩一个元素。 -/
theorem ns_retract_choice {J : Type w}
    (M : AbelianTaggedEpimorphism.PullbackRetract (X := @NS_elem Y) NS_mod J) :
    ∃ g : SetIndex Y → Y → Prop,
      (∀ i x, g i x → mem i x) ∧ (∀ i, ∃ x, g i x) ∧
      ∀ i x y, g i x → g i y → x = y := by
  letI : DecidableEq Y := ns_point_dec
  have hm (b : NS_block Y) : NS_mod b ≠ 0 := by have := ns_mod_ge b; omega
  let P (b : NS_block Y) (x : NS_elem b) :=
    ∃ z, AbelianVariableRetract.Lift M b z ∧
      if HasSize b.val.1 then
        ∀ y : NS_elem b, z.coeff ⟨b,x⟩ % NS_mod b ≤ z.coeff ⟨b,y⟩ % NS_mod b
      else z.coeff ⟨b,x⟩ ≠ 0
  let N (s t : SetIndex Y) :=
    ∃ (m : Int) (h : Prescribed s m ∧ ¬ Size s 1),
      ∀ y, mem t y ↔ ∃ hy : s.val y, P ⟨(s,m),h⟩ ⟨y,hy⟩
  refine ⟨Take mem N, ?_, ?_, ?_⟩
  · intro i x hx
    apply take_mem mem N _ hx
    rintro s t ⟨m,h,e⟩ y hy
    exact ((e y).mp hy).elim (fun ht _ => ht)
  · apply take_total mem N Size
    · intro i n hi
      by_cases hsmall : n < 2
      · exact Or.inl (size_singleton hi hsmall)
      · have hbig : 2 ≤ n := by omega
        have hs : HasSize i := ⟨n,hi⟩
        let b : NS_block Y := ⟨(i,n),Or.inl ⟨n,hi,hbig,rfl⟩,
          fun h => hsmall (by rw [size_unique hi h]; decide)⟩
        obtain ⟨l,hl,ha,hn⟩ := hi
        obtain ⟨z,hz,r,hr,he,hsz,hp⟩ :=
          AbelianVariableRetract.ns_min_residue_block M b l hl ha
            (by omega) (by simp [b,NS_mod,hn])
        have hP (x : NS_elem b) : x ∈ r ↔ P b x := by
          have hb : HasSize b.val.1 := hs
          simp only [P,ite_eq_left hb]
          exact ⟨fun h => ⟨z,hz,(hp x).mp h⟩,fun ⟨z',hz',h⟩ =>
            (hp x).mpr (AbelianVariableRetract.lift_unique_value M (hm b) hz' hz ▸ h)⟩
        have hnon : ∃ x, P b x := by
          cases r with
          | nil => exact (he rfl).elim
          | cons x xs => exact ⟨x,(hP _).mp List.mem_cons_self⟩
        refine Or.inr ⟨subIndex i (P b) hnon,r.length,⟨n,b.property,?_⟩,
          build_subIndex i (P b) r hr hnon hP,by omega⟩
        intro y
        rfl
    · intro i
      by_cases hs : HasSize i
      · exact Or.inl hs
      · let b : NS_block Y := ⟨(i,2),Or.inr ⟨fun n h => (hs ⟨n,h⟩).elim,rfl⟩,
          fun h => hs ⟨1,h⟩⟩
        obtain ⟨r,hr,he,hp⟩ := AbelianVariableRetract.ns_retract_support M b
          (by change (1 : Int) < 2; decide) (elem_nonempty i)
        have hP (x : NS_elem b) : x ∈ r ↔ P b x := by
          have hb : ¬ HasSize b.val.1 := hs
          simpa only [P,ite_eq_right hb] using hp x
        have hnon : ∃ x, P b x := by
          cases r with
          | nil => exact (he rfl).elim
          | cons x xs => exact ⟨x,(hP _).mp List.mem_cons_self⟩
        refine Or.inr ⟨subIndex i (P b) hnon,r.length,⟨2,b.property,?_⟩,
          build_subIndex i (P b) r hr hnon hP⟩
        intro y
        rfl
  · intro i x y hx hy
    apply take_unique mem N _ _ hx hy
    · rintro s t u ⟨m,hm,h⟩ ⟨n,hn,g⟩
      have e := (prescribed_spec s).2 m n hm.1 hn.1
      subst n
      exact Subtype.ext (funext (fun y => propext ((h y).trans (g y).symm)))
    · rintro s t x hx ⟨_,hm,_⟩
      exact hm.2 (singleton_size hx)

end Assembly

/-- 在标准自由阿贝尔群 ℤ⁽ˢ⁾ 上陈述原假设。非空且对差封闭即为子群；
    坐标映射只要求保差、单射、像为这个子群。 -/
def NS_free_subgroups (S : Type u) : Prop :=
  ∀ G : Vec S → Prop, (∃ f, G f) → (∀ f g, G f → G g → G (f.sub g)) →
    ∃ (B : Type u) (e : Vec B → Vec S), (∀ a b, e a = e b → a = b) ∧
      (∀ a b, e (a.sub b) = (e a).sub (e b)) ∧ (∀ f, G f ↔ ∃ a, e a = f)

-- 整数线性由群同态导出，不要求原假设另给线性结构。
private theorem ns_scale {B S : Type u} {e : Vec B → Vec S}
    (h : ∀ a b, e (a.sub b) = (e a).sub (e b)) (k : Int) (a : Vec B) :
    e (a.scale k) = (e a).scale k := by
  have neg (n : Nat) : e (a.scale (-(n : Int))) = (e a).scale (-(n : Int)) := by
    induction n with
    | zero =>
      have h₀ {X : Type u} (x : Vec X) : x.scale (-((0 : Nat) : Int)) = x.sub x := by
        ext; simp [Vec.scale,Vec.sub]
      rw [h₀,h₀,h]
    | succ n ih =>
      have hs {X : Type u} (x : Vec X) :
          x.scale (-(n.succ : Int)) = (x.scale (-(n : Int))).sub x := by
        ext; simp only [Vec.scale,Vec.sub,Int.natCast_succ,Int.neg_mul,Int.add_mul,Int.one_mul]
        omega
      rw [hs,hs,h,ih]
  cases k with
  | ofNat n =>
    have hp {X : Type u} (x : Vec X) :
        x.scale (Int.ofNat n) = (x.sub x).sub (x.scale (-(n : Int))) := by
      ext; simp [Vec.scale,Vec.sub,Int.neg_mul]
    rw [hp,hp,h,h,neg]
  | negSucc n => exact neg n.succ

/-- 给定任意一族非空子集，只对公共载集 Y 上第 3 节构造的一个自由群使用 NS。
    在所有非空子集上得到同一张选择图后沿族的下标拉回。 -/
theorem ns_family_choice {Y : Type u} [DecidableEq (Y → Prop)]
    (hNS : NS_free_subgroups (Sigma (@NS_elem Y)))
    {I : Type w} (X : I → Y → Prop) (hne : ∀ i, ∃ y, X i y) :
    ∃ g : I → Y → Prop, (∀ i y, g i y → X i y) ∧
      (∀ i, ∃ y, g i y) ∧ ∀ i x y, g i x → g i y → x = y := by
  letI : DecidableEq Y := ns_point_dec
  let K := Kernel (X := @NS_elem Y) NS_mod
  have h₀ : ∃ f, K f := by
    let z : Vec (Sigma (@NS_elem Y)) := ⟨fun _ => 0,[],fun _ h => (h rfl).elim⟩
    refine ⟨z,fun i a ha => ?_⟩
    have hz : BlockSum i z 0 := ⟨[],List.nodup_nil,
      fun x h => (h (by simp [restriction,z])).elim,rfl⟩
    rw [sum_unique ha hz,Int.zero_emod]
  obtain ⟨B,e,he,hd,hr⟩ := hNS K h₀ (fun _ _ => kernel_sub)
  let A : FreeCoordinates (X := @NS_elem Y) NS_mod B := ⟨e,he,hd,ns_scale hd,hr⟩
  obtain ⟨g,hm,ht,hu⟩ := ns_kernel_choice A
  let s : I → SetIndex Y := fun i => ⟨X i,hne i⟩
  exact ⟨fun i => g (s i), fun i => hm (s i), fun i => ht (s i), fun i => hu (s i)⟩

/-- 第 2 节的较弱假设：只对包含 m 倍全部向量的子群要求自由。 -/
def NS_free_exponent (m : Int) (S : Type u) : Prop :=
  ∀ G : Vec S → Prop, (∀ f : Vec S, G (f.scale m)) →
    (∀ f g, G f → G g → G (f.sub g)) →
    ∃ (B : Type u) (e : Vec B → Vec S), (∀ a b, e a = e b → a = b) ∧
      (∀ a b, e (a.sub b) = (e a).sub (e b)) ∧ (∀ f, G f ↔ ∃ a, e a = f)

/-- 常模同余核确实包含全部 m 倍向量，由它的一组基得到原族的多重选择。
    多重选择推出 AC 是纸稿另行引用的经典定理，不在此处假定或重证。 -/
theorem ns_exponent_multiple_choice {I : Type u} {X : I → Type w}
    [DecidableEq I] [DecidableEq (Sigma X)] {m : Int} (hm : 2 ≤ m)
    (H : ∀ i, Nonempty (X i)) (hNS : NS_free_exponent m (Sigma X)) :
    ∃ C : ∀ i, X i → Prop, ∀ i,
      (∃ l : List (X i), ∀ x, C i x → x ∈ l) ∧ ∃ x, C i x := by
  let K := Kernel (X := X) (fun _ => m)
  have hmul (f : Vec (Sigma X)) : K (f.scale m) := by
    intro i z hz
    obtain ⟨a,ha⟩ := block_exists i f
    rw [sum_unique hz (block_scale m ha)]
    simp
  obtain ⟨B,e,he,hd,hr⟩ := hNS K hmul (fun _ _ => kernel_sub)
  let A : FreeCoordinates (X := X) (fun _ => m) B := ⟨e,he,hd,ns_scale hd,hr⟩
  exact ⟨A.Selected, A.multiple_choice H (fun _ => hm)⟩

end AbelianChoice

#print axioms AbelianChoice.ns_kernel_choice
#print axioms AbelianChoice.ns_family_choice
