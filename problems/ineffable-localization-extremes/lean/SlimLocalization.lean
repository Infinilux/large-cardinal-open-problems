module

public import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.Choose

@[expose] public section
open Set Function Cardinal Ordinal Order
open scoped Cardinal Ordinal
namespace BenhamouSwitzer
universe u
variable {κ : Cardinal.{u}}
abbrev lc_I (κ : Cardinal.{u}) := κ.ord.ToType
abbrev lc_Pref {κ : Cardinal.{u}} (X : Set (lc_I κ)) (a : lc_I κ) : Set (Iio a) := Subtype.val ⁻¹' X

/-- 一般有高度标记的树：各节点在每个较低层有唯一祖先，祖先映射相容。
    若层宽最终不超过 |α|，无 slim Kurepa 树正是其共尾分支至多 κ 条
    （分支数大于 κ 自动保证每层非空）。 -/
def lc_NoSlim (κ : Cardinal.{u}) : Prop :=
  ∀ (T : lc_I κ → Type u) (p : ∀ a b, a ≤ b → T b → T a),
    (∀ a x, p a a le_rfl x = x) →
    (∀ a b c (h : a ≤ b) (k : b ≤ c) x, p a b h (p b c k x) = p a c (h.trans k) x) →
    (∀ a, #(T a) < κ) →
    (∃ b, ∀ a ≥ b, #(T a) ≤ #(Iio a)) →
    #{x : (a : lc_I κ) → T a | ∀ a b (h : a ≤ b), p a b h (x b) = x a} ≤ κ

abbrev lc_Slalom (κ : Cardinal.{u}) := {S : lc_I κ → Set (lc_I κ) // ∀ a, #(S a) = #(Iio a)}
def lc_Cap (S : lc_Slalom κ) (f : lc_I κ → lc_I κ) : Prop :=
  ∃ b, ∀ a ≥ b, f a ∈ S.val a
def lc_BRel (R : lc_Slalom κ → (lc_I κ → lc_I κ) → Prop) : Set Cardinal.{u} :=
  {c | ∃ F : Set (lc_I κ → lc_I κ), #F = c ∧ ¬ ∃ S : lc_Slalom κ, ∀ f ∈ F, R S f}
def lc_DRel (R : lc_Slalom κ → (lc_I κ → lc_I κ) → Prop) : Set Cardinal.{u} :=
  {c | ∃ F : Set (lc_Slalom κ), #F = c ∧ ∀ f, ∃ S ∈ F, R S f}
abbrev lc_B (κ : Cardinal.{u}) := lc_BRel (κ := κ) lc_Cap
abbrev lc_D (κ : Cardinal.{u}) := lc_DRel (κ := κ) lc_Cap

theorem lc_width (a : lc_I κ) : #(Iio a) < κ := by
  simpa using mk_Iio_lt a (by rw [mk_ord_toType,type_toType])

/-- 任一小族用对角枚举捕获；在无限宽处补齐到恰好 |α|。 -/
theorem lc_small (hκ : ℵ₀ < κ) (F : Set (lc_I κ → lc_I κ)) (hF : #F ≤ κ) :
    ∃ S : lc_Slalom κ, ∀ f ∈ F, lc_Cap S f := by
  classical
  let _ := Cardinal.noMaxOrder hκ.le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (hF.trans_eq (mk_ord_toType κ).symm)
  let R (a : lc_I κ) := {x | ∃ f : F, e f < a ∧ f.val a = x}
  have hR (a : lc_I κ) : #(R a) ≤ #(Iio a) := by
    let U := {f : F // e f < a}
    have hr : #(R a) ≤ #U := mk_le_of_surjective (f := fun f : U => (⟨f.val.val a, f.val, f.property,rfl⟩ : R a))
      (by rintro ⟨_,f,h,rfl⟩; exact ⟨⟨f,h⟩,rfl⟩)
    exact hr.trans (mk_le_of_injective (f := fun f : U => (⟨e f.val,f.property⟩ : Iio a))
      (fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h))))
  let S (a : lc_I κ) := if ℵ₀ ≤ #(Iio a) then R a ∪ Iio a else Iio a
  have hS (a : lc_I κ) : #(S a) = #(Iio a) := by
    dsimp [S]; split_ifs with h
    · exact le_antisymm ((mk_union_le _ _).trans ((add_le_add_left (hR a) _).trans_eq (add_eq_self h)))
        (mk_le_mk_of_subset subset_union_right)
    · rfl
  obtain ⟨a,ha⟩ := typein_surj (α := lc_I κ) (· < ·) (by rw [type_toType,omega0_lt_ord]; exact hκ)
  have ha' : #(Iio a) = ℵ₀ := by
    change #({y : κ.ord.ToType // y < a}) = ℵ₀
    simpa only [ha,card_omega0] using (card_typein (α := κ.ord.ToType) (r := (· < ·)) a).symm
  refine ⟨⟨S,hS⟩, fun f hf => ?_⟩
  obtain ⟨b,hb⟩ := exists_gt (max a (e ⟨f,hf⟩))
  refine ⟨b,fun z hz => ?_⟩
  have hw : ℵ₀ ≤ #(Iio z) := by rw [← ha']; exact mk_le_mk_of_subset (Iio_subset_Iio (le_max_left .. |>.trans (hb.le.trans hz)))
  change f z ∈ S z
  change f z ∈ (if ℵ₀ ≤ #(Iio z) then R z ∪ Iio z else Iio z)
  rw [ite_eq_left hw]
  exact mem_union_left _ ⟨⟨f,hf⟩,(le_max_right ..).trans_lt (hb.trans_le hz),rfl⟩

/-- 原定义允许余有界定义域；补齐初始空位不改变任一函数的捕获。 -/
theorem lc_partial_total (D : Set (lc_I κ)) (hd : ∃ b, ∀ a ≥ b, a ∈ D)
    (S : D → Set (lc_I κ)) (hS : ∀ a, #(S a) = #(Iio a.val)) :
    ∃ T : lc_Slalom κ, ∀ f,
      (∃ b, ∀ a : D, b ≤ a.val → f a.val ∈ S a) ↔ lc_Cap T f := by
  classical
  obtain ⟨d,hd⟩ := hd
  let T (a : lc_I κ) := if h : a ∈ D then S ⟨a,h⟩ else Iio a
  refine ⟨⟨T,fun a => by dsimp [T]; split_ifs with h; exact hS _; rfl⟩, fun f => ?_⟩
  constructor
  · rintro ⟨b,hb⟩; refine ⟨max b d,fun a ha => ?_⟩
    have h := hd a ((le_max_right ..).trans ha)
    change f a ∈ T a
    simpa only [T,dite_eq_left h] using hb ⟨a,h⟩ ((le_max_left ..).trans ha)
  · rintro ⟨b,hb⟩; exact ⟨b,fun a ha => by simpa only [T,dite_eq_left a.property] using hb a.val ha⟩

/-- 计数论证共用于尾部与俱乐部捕获：大特殊族、单条斜线至多捕获 κ 个成员。 -/
theorem lc_extreme_of_count (hκ : ℵ₀ < κ)
    (R : lc_Slalom κ → (lc_I κ → lc_I κ) → Prop)
    (he : ∀ {S g}, lc_Cap S g → R S g)
    (f : Set (lc_I κ) → (lc_I κ → lc_I κ)) (hf : Injective f)
    (hcount : ∀ S, #{X : Set (lc_I κ) | R S (f X)} ≤ κ) :
    IsLeast (lc_BRel R) (succ κ) ∧ IsLeast (lc_DRel R) (2 ^ κ) := by
  classical
  let I := lc_I κ
  have hI : #I = κ := mk_ord_toType κ
  have hP : #(Set I) = 2 ^ κ := by rw [mk_set,hI]
  have hF : #(range f) = 2 ^ κ := (mk_range_eq _ hf).trans hP
  have hun (S : lc_Slalom κ) : #{g ∈ range f | R S g} ≤ κ := by
    refine (mk_le_mk_of_subset (t := f '' {X | R S (f X)}) ?_).trans (mk_image_le.trans (hcount S))
    rintro g ⟨⟨X,rfl⟩,h⟩; exact ⟨X,h,rfl⟩
  have hd (A : Set (lc_Slalom κ)) (hA : ∀ g, ∃ S ∈ A, R S g) : 2 ^ κ ≤ #A := by
    have hcov : range f ⊆ ⋃ S : A, {g ∈ range f | R S.val g} := by
      intro g hg; obtain ⟨S,hS,hgS⟩ := hA g; exact mem_iUnion.mpr ⟨⟨S,hS⟩,hg,hgS⟩
    have hb := (mk_le_mk_of_subset hcov).trans (mk_iUnion_le fun S : A => {g ∈ range f | R S.val g})
    rw [hF] at hb
    have hm := hb.trans (mul_le_mul' le_rfl (ciSup_le' fun S : A => hun S.val))
    by_contra! ht
    have : #A * κ < 2 ^ κ := by
      by_cases h0 : #A = 0
      · rw [h0,zero_mul]; exact (cantor κ).pos
      · rw [mul_eq_max_of_aleph0_le_right h0 hκ.le]; exact max_lt ht (cantor κ)
    exact (not_lt_of_ge hm) this
  constructor
  · obtain ⟨A,hA,hAs⟩ := le_mk_iff_exists_subset.mp (show Order.succ κ ≤ #(range f) by rw [hF]; exact succ_le_of_lt (cantor κ))
    refine ⟨⟨A,hAs,?_⟩, ?_⟩
    · rintro ⟨S,hS⟩
      have hc : #A ≤ κ := (mk_le_mk_of_subset (t := {g ∈ range f | R S g}) (fun g hg => ⟨hA hg,hS g hg⟩)).trans (hun S)
      rw [hAs] at hc
      exact (not_le_of_gt (lt_succ κ)) hc
    · rintro c ⟨A,rfl,hA⟩
      exact succ_le_of_lt (lt_of_not_ge fun h => hA (by obtain ⟨S,hS⟩ := lc_small hκ A h; exact ⟨S,fun g hg => he (hS g hg)⟩))
  · have hh (g : I → I) : ∃ S : lc_Slalom κ, R S g := by
      obtain ⟨S,hS⟩ := lc_small hκ {g} (by rw [mk_singleton]; exact one_le_aleph0.trans hκ.le)
      exact ⟨S,he (hS g (mem_singleton _))⟩
    choose S hS using hh
    have hA : ∀ g, ∃ s ∈ range S, R s g := fun g => ⟨S g,⟨g,rfl⟩,hS g⟩
    have hc : #(I → I) = 2 ^ κ := by rw [mk_arrow]; simpa only [Cardinal.lift_id,hI] using power_self_eq hκ.le
    refine ⟨⟨range S,le_antisymm (mk_range_le.trans_eq hc) (hd _ hA),hA⟩, ?_⟩
    rintro c ⟨A,rfl,hA⟩; exact hd A hA


/-- 纸稿的特殊函数族：强极限提供每一层的单射编码。 -/
theorem lc_extremes (hκ : IsInaccessible κ) (hN : lc_NoSlim κ) :
    IsLeast (lc_B κ) (Order.succ κ) ∧ IsLeast (lc_D κ) (2 ^ κ) := by
  classical
  let I := lc_I κ
  let _ := Cardinal.noMaxOrder hκ.aleph0_lt.le
  have hI : #I = κ := mk_ord_toType κ
  have hpow (a : I) : #(Set (Iio a)) < κ := by
    rw [mk_set]; exact hκ.isStrongLimit.isStrongPrelimit (lc_width a)
  let e (a : I) := Classical.choice ((Cardinal.le_def _ _).mp ((hpow a).le.trans_eq hI.symm))
  let f (X : Set I) (a : I) := e a (lc_Pref X a)
  have hf : Injective f := by
    intro X Y h
    ext z
    obtain ⟨a,ha⟩ := exists_gt z
    have h' := (e a).injective (congrFun h a)
    exact Set.ext_iff.mp h' ⟨z,ha⟩
  have hcount (S : lc_Slalom κ) : #{X : Set I | lc_Cap S (f X)} ≤ κ := by
    let C (b : I) := {X : Set I | ∀ a ≥ b, f X a ∈ S.val a}
    have hc (b : I) : #(C b) ≤ κ := by
      let T (a : I) := (fun X => lc_Pref X a) '' C b
      have ht (a : I) : #(T a) ≤ #(Set (Iio a)) := mk_subtype_le _
      have hs (a : I) (ha : b ≤ a) : #(T a) ≤ #(Iio a) := by
        rw [← S.property a,← mk_image_eq (e a).injective]
        exact mk_le_mk_of_subset (by rintro _ ⟨_,⟨X,hX,rfl⟩,rfl⟩; exact hX a ha)
      -- 实际初始段树的祖先函数，不预设该树的分支数界。
      let p (a c : I) (h : a ≤ c) (t : T c) : T a :=
        ⟨(fun y : Iio a => (⟨y.val,y.property.trans_le h⟩ : Iio c)) ⁻¹' t.val,
          by obtain ⟨X,hX,he⟩ := t.property; rw [← he]; exact ⟨X,hX,rfl⟩⟩
      let B (X : C b) : {x : (a : I) → T a | ∀ a c (h : a ≤ c),p a c h (x c) = x a} :=
        ⟨fun a => ⟨lc_Pref X.val a,⟨X.val,X.property,rfl⟩⟩,fun _ _ _ => Subtype.ext rfl⟩
      have hB : Injective B := by
        intro X Y h
        apply Subtype.ext
        ext z
        obtain ⟨a,ha⟩ := exists_gt z
        have h' := congrArg Subtype.val (congrFun (congrArg Subtype.val h) a)
        exact Set.ext_iff.mp h' ⟨z,ha⟩
      exact (mk_le_of_injective hB).trans (hN (fun a => T a) p
        (fun _ _ => Subtype.ext rfl) (fun _ _ _ _ _ _ => Subtype.ext rfl)
        (fun a => (ht a).trans_lt (hpow a)) ⟨b,hs⟩)
    have he : {X : Set I | lc_Cap S (f X)} = ⋃ b, C b := by
      ext X
      change (∃ b, ∀ a ≥ b, f X a ∈ S.val a) ↔ X ∈ ⋃ b, C b
      constructor
      · rintro ⟨b,hb⟩; exact mem_iUnion.mpr ⟨b,hb⟩
      · intro h; obtain ⟨b,hb⟩ := mem_iUnion.mp h; exact ⟨b,hb⟩
    rw [he]
    exact (mk_iUnion_le C).trans (by rw [hI]; exact (mul_le_mul' le_rfl (ciSup_le' hc)).trans_eq (mul_eq_self hκ.aleph0_lt.le))
  exact lc_extreme_of_count hκ.aleph0_lt lc_Cap (fun h => h) f hf hcount

end BenhamouSwitzer
