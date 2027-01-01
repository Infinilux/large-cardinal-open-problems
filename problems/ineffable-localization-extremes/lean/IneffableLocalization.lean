module

public import SlimLocalization
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.Tactic.Choose

@[expose] public section
open Set Function Cardinal Ordinal Order
open scoped Cardinal Ordinal
namespace BenhamouSwitzer
universe u
variable {κ : Cardinal.{u}}

/-- 不可言说基数：正则强不可达，并且任意 κ 列表有驻集上的一致子集。 -/
structure lc_Ineffable (κ : Cardinal.{u}) : Prop where
  inaccessible : IsInaccessible κ
  coherent : ∀ A : (a : lc_I κ) → Set (Iio a),
    ∃ D : Set (lc_I κ), IsStationary {a | A a = lc_Pref D a}

/-- 俱乐部捕获，等价于失败坐标不构成驻集。 -/
def lc_ClubCap (S : lc_Slalom κ) (f : lc_I κ → lc_I κ) : Prop :=
  ∃ C : Set (lc_I κ), IsClub C ∧ ∀ a ∈ C, f a ∈ S.val a

theorem lc_club_iff (S : lc_Slalom κ) (f : lc_I κ → lc_I κ) :
    lc_ClubCap S f ↔ ¬ IsStationary {a | f a ∉ S.val a} := by
  rw [not_isStationary_iff]
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC, disjoint_left.mpr fun a ha hc => ha (h a hc)⟩
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,fun a ha => by by_contra hn; exact disjoint_left.mp h hn ha⟩

theorem lc_cap_club {S : lc_Slalom κ} {f : lc_I κ → lc_I κ} :
    lc_Cap S f → lc_ClubCap S f := by
  rintro ⟨b,h⟩
  exact ⟨Ici b,isClub_Ici b,h⟩

abbrev lc_BClub (κ : Cardinal.{u}) := lc_BRel (κ := κ) lc_ClubCap
abbrev lc_DClub (κ : Cardinal.{u}) := lc_DRel (κ := κ) lc_ClubCap

theorem lc_regular_cof (hκ : IsInaccessible κ) : Order.cof (lc_I κ) = κ := by
  rw [Ordinal.cof_toType, hκ.isRegular.cof_ord]

/-- 正规基数上，任一函数的严格闭点形成 club；直接用对角交。 -/
theorem lc_club_map (hκ : IsInaccessible κ) (d : lc_I κ → lc_I κ) :
    IsClub {a | ∀ i < a, d i < a} := by
  let _ := Cardinal.noMaxOrder hκ.aleph0_lt.le
  let _ : IsRegularCardinalOrder (lc_I κ) :=
    ⟨by rw [type_toType,lc_regular_cof hκ]⟩
  exact IsClub.diag (by rw [lc_regular_cof hκ]; exact hκ.aleph0_lt.ne') (fun i => isClub_Ioi (d i))

/-- 两变量编码的共同闭点，仍是俱乐部。 -/
theorem lc_club_pair (hκ : IsInaccessible κ) (p : lc_I κ × lc_I κ → lc_I κ) :
    IsClub {a | ∀ i < a, ∀ j < a, p (i,j) < a} := by
  let _ : IsRegularCardinalOrder (lc_I κ) :=
    ⟨by rw [type_toType,lc_regular_cof hκ]⟩
  exact IsClub.diag (by rw [lc_regular_cof hκ]; exact hκ.aleph0_lt.ne')
    (fun i => lc_club_map hκ (fun j => p (i,j)))

/-- 原定义的部分定义域包含 club；补全不改变任何函数的俱乐部捕获。 -/
theorem lc_partial_club (hκ : IsInaccessible κ) (D : Set (lc_I κ))
    (hD : ∃ C, IsClub C ∧ C ⊆ D)
    (S : D → Set (lc_I κ)) (hS : ∀ a, #(S a) = #(Iio a.val)) :
    ∃ T : lc_Slalom κ, ∀ f,
      (¬ IsStationary {a | ∃ h : a ∈ D, f a ∉ S ⟨a,h⟩}) ↔ lc_ClubCap T f := by
  classical
  obtain ⟨C,hC,hCD⟩ := hD
  have hn : Order.cof (lc_I κ) ≠ ℵ₀ := by rw [lc_regular_cof hκ]; exact hκ.aleph0_lt.ne'
  let T (a : lc_I κ) := if h : a ∈ D then S ⟨a,h⟩ else Iio a
  refine ⟨⟨T,fun a => by dsimp [T]; split_ifs with h; exact hS _; rfl⟩,fun f => ?_⟩
  rw [not_isStationary_iff]
  constructor
  · rintro ⟨E,hE,h⟩
    refine ⟨E ∩ C,hE.inter hn hC,fun a ha => ?_⟩
    have hd := hCD ha.2
    have ht : f a ∈ S ⟨a,hd⟩ := by
      by_contra hn; exact disjoint_left.mp h ⟨hd,hn⟩ ha.1
    simpa only [T,dite_eq_left hd] using ht
  · rintro ⟨E,hE,h⟩
    refine ⟨E,hE,disjoint_left.mpr ?_⟩
    rintro a ⟨ha,hn⟩ he
    apply hn
    simpa only [T,dite_eq_left ha] using h a he

/-- Jensen–Kunen 矩阵方法：同一大小 2^κ 的函数族，对任意斜线至多 κ 个被 club 捕获。 -/
theorem lc_ineffable_count (h : lc_Ineffable κ) :
    ∃ f : Set (lc_I κ) → (lc_I κ → lc_I κ), Injective f ∧
      ∀ S : lc_Slalom κ, #{X : Set (lc_I κ) | lc_ClubCap S (f X)} ≤ κ := by
  classical
  let I := lc_I κ
  have hκ := h.inaccessible
  let _ := Cardinal.noMaxOrder hκ.aleph0_lt.le
  have hI : #I = κ := mk_ord_toType κ
  have hn : Order.cof I ≠ ℵ₀ := by rw [lc_regular_cof hκ]; exact hκ.aleph0_lt.ne'
  have hpow (a : I) : #(Set (Iio a)) < κ := by
    rw [mk_set]; exact hκ.isStrongLimit.isStrongPrelimit (lc_width a)
  let e (a : I) := Classical.choice ((Cardinal.le_def _ _).mp ((hpow a).le.trans_eq hI.symm))
  let f (X : Set I) (a : I) := e a (lc_Pref X a)
  refine ⟨f, ?_, ?_⟩
  · intro X Y he
    ext z
    obtain ⟨a,ha⟩ := exists_gt z
    exact Set.ext_iff.mp ((e a).injective (congrFun he a)) ⟨z,ha⟩
  · intro S
    -- 每一层只有 |α| 个被斜线允许的初始段，枚举进长度 α 的局部行。
    let A (a : I) := {x : Set (Iio a) | e a x ∈ S.val a}
    have hA (a : I) : #(A a) ≤ #(Iio a) := by
      rw [← S.property a, ← mk_image_eq (e a).injective]
      exact mk_le_mk_of_subset (by rintro _ ⟨_,hx,rfl⟩; exact hx)
    let g (a : I) := Classical.choice ((Cardinal.le_def _ _).mp (hA a))
    let r (a : I) (i : Iio a) : Set (Iio a) :=
      if hi : i ∈ range (g a) then (Classical.choose hi).val else ∅
    have hr (a : I) (x : A a) : r a (g a x) = x.val := by
      have hi : g a x ∈ range (g a) := ⟨x,rfl⟩
      change (if hi : g a x ∈ range (g a) then (Classical.choose hi).val else ∅) = x.val
      rw [dite_eq_left hi]
      exact congrArg Subtype.val ((g a).injective (Classical.choose_spec hi))
    have hp : #(I × I) = #I := by
      rw [mk_prod]; simpa only [Cardinal.lift_id,hI] using mul_eq_self hκ.aleph0_lt.le
    let π : I × I ↪ I := (Classical.choice (Cardinal.eq.mp hp)).toEmbedding
    let E := {a : I | ∀ i < a, ∀ j < a, π (i,j) < a}
    have hE : IsClub E := lc_club_pair hκ π
    let d (a : I) : Set (Iio a) :=
      {z | ∃ i j : Iio a, j ∈ r a i ∧ z.val = π (i.val,j.val)}
    obtain ⟨D,hD⟩ := h.coherent d
    let R (i : I) := {j | π (i,j) ∈ D}
    -- 在驻集上局部矩阵是全局矩阵的限制。
    have hrow (a : I) (ha : a ∈ E) (hd : d a = lc_Pref D a) (i : Iio a) :
        r a i = lc_Pref (R i.val) a := by
      ext j
      let z : Iio a := ⟨π (i.val,j.val),ha _ i.property _ j.property⟩
      constructor
      · intro hj
        have hz : z ∈ d a := ⟨i,j,hj,rfl⟩
        rw [hd] at hz
        exact hz
      · intro hj
        have hz : z ∈ d a := by rw [hd]; exact hj
        obtain ⟨i',j',hj',he⟩ := hz
        have hpair := π.injective he
        have hi : i = i' := Subtype.ext (congrArg Prod.fst hpair)
        have hjj : j = j' := Subtype.ext (congrArg Prod.snd hpair)
        simpa only [hi,hjj] using hj'
    refine (mk_le_mk_of_subset (t := range R) ?_).trans (mk_range_le.trans_eq hI)
    intro X hX
    by_contra hx
    have hdiff (i : I) : ∃ j, ¬ (j ∈ X ↔ j ∈ R i) := by
      by_contra! hh
      exact hx ⟨i,Set.ext (fun j => (hh j).symm)⟩
    choose z hz using hdiff
    let C := {a : I | ∀ i < a, z i < a}
    have hC : IsClub C := lc_club_map hκ z
    obtain ⟨U,hU,hX⟩ := hX
    obtain ⟨a,haD,haE,haC,haU⟩ := hD ((hE.inter hn (hC.inter hn hU)))
    let x : A a := ⟨lc_Pref X a,hX a haU⟩
    let i : Iio a := g a x
    have heq : lc_Pref X a = lc_Pref (R i.val) a :=
      (hr a x).symm.trans (hrow a haE haD i)
    exact hz i.val (Set.ext_iff.mp heq ⟨z i.val,haC i.val i.property⟩)

/-- 原论文的不可言说基数部分，以及加强的俱乐部捕获两项极值，均由矩阵计数得到。 -/
theorem lc_ineffable_extremes (h : lc_Ineffable κ) :
    (IsLeast (lc_B κ) (succ κ) ∧ IsLeast (lc_D κ) (2 ^ κ)) ∧
      IsLeast (lc_BClub κ) (succ κ) ∧ IsLeast (lc_DClub κ) (2 ^ κ) := by
  obtain ⟨f,hf,hc⟩ := lc_ineffable_count h
  refine ⟨lc_extreme_of_count h.inaccessible.aleph0_lt lc_Cap (fun h => h) f hf ?_,
    lc_extreme_of_count h.inaccessible.aleph0_lt lc_ClubCap lc_cap_club f hf hc⟩
  intro S
  exact (mk_le_mk_of_subset (t := {X | lc_ClubCap S (f X)}) (fun _ h => lc_cap_club h)).trans (hc S)

end BenhamouSwitzer
