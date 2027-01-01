module
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Topology.DerivedSet
@[expose] public section

/-! # 秩一布尔图式与穿孔邻域芽商的精确等价
使用真实导集模态语义；芽商由实际穿孔邻域滤子上的逐点布尔运算给出。 -/
namespace RankOneDiagram
open Filter Set Topology
variable {X B : Type}

-- Mathlib 已提供芽的有界分配格；补运算直接由逐点补下降至商。
instance (l : Filter X) : BooleanAlgebra (Germ l Prop) where
  __ := (inferInstance : DistribLattice (Germ l Prop))
  __ := (inferInstance : BoundedOrder (Germ l Prop))
  compl := Germ.map Not
  inf_compl_le_bot f := Germ.inductionOn f fun _ => Eventually.of_forall fun _ h => h.2 h.1
  top_le_sup_compl f := Germ.inductionOn f fun f => Eventually.of_forall fun x _ => Classical.em (f x)

def germ (l : Filter X) (s : Set X) : Germ l Prop := (fun x : X => x∈s)

theorem germ_top (l : Filter X) (s : Set X) : germ l s=⊤ ↔ s∈l := by
  change (↑(fun x : X => x∈s) : Germ l Prop) = ↑(fun _ : X => True) ↔ _
  rw [Germ.coe_eq]
  simp [EventuallyEq]

theorem germ_bot (l : Filter X) (s : Set X) : germ l s=⊥ ↔ sᶜ∈l := by
  change (↑(fun x : X => x∈s) : Germ l Prop) = ↑(fun _ : X => False) ↔ _
  rw [Germ.coe_eq]
  simp [EventuallyEq]
  rfl

theorem germ_eq (l : Filter X) (s t : Set X) :
    germ l s=germ l t ↔ {x | x∈s ↔ x∈t}∈l := by
  change (↑(fun x : X => x∈s) : Germ l Prop)=↑(fun x : X => x∈t) ↔ _
  rw [Germ.coe_eq]
  simp [EventuallyEq]
  rfl

inductive F (B : Type)
  | var : B→F B
  | top | bot
  | neg : F B→F B
  | conj : F B→F B→F B
  | iff : F B→F B→F B
  | box : F B→F B
  | dia : F B→F B

variable [TopologicalSpace X]

-- ↔ 仅为通常布尔双条件，两个模态算子是导集及其对偶。
def ev (V : B→Set X) : F B→Set X
  | .var b => V b
  | .top => univ
  | .bot => ∅
  | .neg p => (ev V p)ᶜ
  | .conj p q => ev V p∩ev V q
  | .iff p q => {x | x∈ev V p ↔ x∈ev V q}
  | .box p => (derivedSet (ev V p)ᶜ)ᶜ
  | .dia p => derivedSet (ev V p)

def R : F B := .conj (.dia .top) (.box (.box .bot))

def rank_one (x : X) := x∈derivedSet univ ∧ x∉derivedSet (derivedSet univ)

theorem rank_ev (V : B→Set X) (x : X) : x∈ev V R ↔ rank_one x := by
  simp [R,ev,rank_one]

theorem box_germ (V : B→Set X) (p : F B) (x : X) :
    x∈ev V (.box p) ↔ germ (𝓝[≠] x) (ev V p)=⊤ := by
  rw [germ_top]
  change ¬NeBot (𝓝[≠] x⊓𝓟 (ev V p)ᶜ) ↔ _
  rw [not_neBot,inf_principal_eq_bot,compl_compl]

theorem dia_germ (V : B→Set X) (p : F B) (x : X) :
    x∈ev V (.dia p) ↔ germ (𝓝[≠] x) (ev V p)≠⊥ := by
  rw [ne_eq,germ_bot]
  change NeBot (𝓝[≠] x⊓𝓟 (ev V p)) ↔ _
  rw [neBot_iff]
  exact not_congr inf_principal_eq_bot

theorem box_iff_germ (V : B→Set X) (p q : F B) (x : X) :
    x∈ev V (.box (.iff p q)) ↔ germ (𝓝[≠] x) (ev V p)=germ (𝓝[≠] x) (ev V q) := by
  rw [box_germ,germ_top,germ_eq]
  rfl

variable [BooleanAlgebra B]

-- 原稿(1)的每一条实际公式，全部在同一点解释。
def diagram (V : B→Set X) (x : X) : Prop :=
  x∈ev V R ∧ x∈ev V (.box (.var ⊤)) ∧
    (∀ b,x∈ev V (.box (.iff (.var bᶜ) (.neg (.var b))))) ∧
    (∀ b c,x∈ev V (.box (.iff (.var (b⊓c)) (.conj (.var b) (.var c))))) ∧
    ∀ b,b≠⊥ → x∈ev V (.dia (.var b))

omit [TopologicalSpace X] in
theorem germ_iff_top (l : Filter X) (s t : Set X) :
    germ l {x | x∈s ↔ x∈t}=⊤ ↔ germ l s=germ l t := by rw [germ_top,germ_eq]

theorem diagram_germ (V : B→Set X) (x : X) :
    diagram V x ↔
      rank_one x ∧ germ (𝓝[≠] x) (V ⊤)=⊤ ∧
      (∀ b,germ (𝓝[≠] x) (V bᶜ)=(germ (𝓝[≠] x) (V b))ᶜ) ∧
      (∀ b c,germ (𝓝[≠] x) (V (b⊓c))=germ (𝓝[≠] x) (V b)⊓germ (𝓝[≠] x) (V c)) ∧
      ∀ b,b≠⊥ → germ (𝓝[≠] x) (V b)≠⊥ := by
  unfold diagram
  simp only [rank_ev,box_germ,dia_germ]
  simp only [ev,germ_iff_top]
  rfl

/-- 原稿§1 式(1)：在指定秩一点满足整个布尔图式，恰等于真实布尔代数
嵌入该点穿孔邻域的芽商。零核与嵌入均由实际公式约束推出。 -/
theorem diagram_iff_embedding (x : X) :
    (∃ V : B→Set X,diagram V x) ↔
      rank_one x ∧ ∃ e : BoundedLatticeHom B (Germ (𝓝[≠] x) Prop),Function.Injective e := by
  classical
  constructor
  · rintro ⟨V,h⟩
    obtain ⟨hr,ht,hc,hi,hn⟩ := (diagram_germ V x).mp h
    let f (b : B) := germ (𝓝[≠] x) (V b)
    change f ⊤=⊤ at ht
    change ∀ b,f bᶜ=(f b)ᶜ at hc
    change ∀ a b,f (a⊓b)=f a⊓f b at hi
    change ∀ b,b≠⊥ → f b≠⊥ at hn
    have hbot : f ⊥=⊥ := by
      rw [← compl_top,hc,ht,compl_top]
    have hsup (a b : B) : f (a⊔b)=f a⊔f b := by
      rw [← compl_compl (a⊔b),compl_sup,hc,hi,hc a,hc b,compl_inf,compl_compl,compl_compl]
    let e : BoundedLatticeHom B (Germ (𝓝[≠] x) Prop) :=
      {toFun := f, map_sup' := hsup,map_inf' := hi,map_top' := ht,map_bot' := hbot}
    have le_of_eq (a b : B) (h : f a=f b) : a≤b := by
      apply (sdiff_eq_bot_iff).mp
      rw [_root_.sdiff_eq]
      by_contra k
      exact hn _ k (by rw [hi,hc,h,inf_compl_eq_bot])
    refine ⟨hr,e,fun a b h => ?_⟩
    change f a=f b at h
    exact le_antisymm (le_of_eq a b h) (le_of_eq b a h.symm)
  · rintro ⟨hr,e,he⟩
    have rep (b : B) : ∃ s : Set X,germ (𝓝[≠] x) s=e b := by
      induction e b using Germ.inductionOn with
      | h f => exact ⟨{x | f x},rfl⟩
    choose V hV using rep
    refine ⟨V,(diagram_germ V x).mpr ⟨hr,?_,?_,?_,?_⟩⟩
    · rw [hV]; exact TopHomClass.map_top e
    · intro b; rw [hV,hV,map_compl']
    · intro b c; simp only [hV]; exact InfHomClass.map_inf e b c
    · intro b hb hz
      apply hb
      apply he
      rw [hV] at hz
      rw [hz]; exact (BotHomClass.map_bot e).symm


-- 等价关系正是差异集合避开某个穿孔邻域；可限制到任意选定的局部邻域。
omit [BooleanAlgebra B] in
theorem germ_neighborhood_eq (x : X) (s t : Set X) :
    germ (𝓝[≠] x) s=germ (𝓝[≠] x) t ↔
      ∃ U∈𝓝 x,∀ y∈U,y≠x → (y∈s ↔ y∈t) := by
  rw [germ_eq,mem_nhdsWithin_iff_exists_mem_nhds_inter]
  constructor
  · rintro ⟨U,h,k⟩
    exact ⟨U,h,fun y hy hn => k ⟨hy,by simpa using hn⟩⟩
  · rintro ⟨U,h,k⟩
    exact ⟨U,h,fun _ hy => k _ hy.1 (by simpa using hy.2)⟩

omit [BooleanAlgebra B] in
theorem germ_restrict (x : X) (U s : Set X) (h : U∈𝓝 x) :
    germ (𝓝[≠] x) (s∩(U\{x}))=germ (𝓝[≠] x) s := by
  apply (germ_neighborhood_eq x _ _).mpr
  exact ⟨U,h,fun y hy hn => by simp [hy,hn]⟩

omit [BooleanAlgebra B] in
theorem rank_one_neighborhood (x : X) (h : rank_one x) :
    ∃ U∈𝓝 x,∀ y∈U,y≠x → y∉derivedSet univ := by
  have e : (derivedSet (univ : Set X))ᶜ∈𝓝[≠] x := by
    have k := h.2
    change ¬NeBot (𝓝[≠] x⊓𝓟 (derivedSet (univ : Set X))) at k
    rwa [not_neBot,inf_principal_eq_bot] at k
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at e
  obtain ⟨U,h,k⟩ := e
  exact ⟨U,h,fun y hy hn => k ⟨hy,by simpa using hn⟩⟩

end RankOneDiagram
