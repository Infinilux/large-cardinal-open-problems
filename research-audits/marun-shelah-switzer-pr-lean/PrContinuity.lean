module

public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Tactic.Choose

@[expose] public section
universe u
open Set Function Cardinal Ordinal
open scoped Cardinal Ordinal
namespace MarunShelahSwitzer

variable {X Y J : Type u} {σ θ μ : Cardinal.{u}}

/-- 原定义的 σ 大小测试集。 -/
abbrev pr_Test (X : Type u) (σ : Cardinal.{u}) := {c : Set X // #c = σ}

/-- 用同一迹表覆盖一个集合。覆盖指标恰为 μ，而非任意大族。 -/
def pr_Cover (F : pr_Test X σ → Set (Set X)) (μ : Cardinal.{u}) (A : Set X) : Prop :=
  ∃ B : μ.out → Set X, (⋃ i, B i) = A ∧ ∀ i c, B i ∩ c.val ∈ F c

/-- 迹族由测试集的子集组成，且大小至多 θ。 -/
def pr_Bounded (F : pr_Test X σ → Set (Set X)) (θ : Cardinal.{u}) : Prop :=
  ∀ c, #(F c) ≤ θ ∧ F c ⊆ 𝒫 c.val

def pr_Pr (σ θ μ : Cardinal.{u}) (X : Type u) : Prop :=
  ∃ F : pr_Test X σ → Set (Set X), pr_Bounded F θ ∧
    ∀ A : Set X, #A = #X → pr_Cover F μ A

def pr_All (σ θ μ : Cardinal.{u}) (X : Type u) : Prop :=
  ∃ F : pr_Test X σ → Set (Set X), pr_Bounded F θ ∧
    ∀ A : Set X, pr_Cover F μ A

def pr_Test.image (e : X ↪ Y) (c : pr_Test X σ) : pr_Test Y σ :=
  ⟨e '' c.val, (mk_image_eq e.injective).trans c.property⟩

/-- 迹表沿嵌入拉回，基数不会增大。 -/
def pr_pull (e : X ↪ Y) (F : pr_Test Y σ → Set (Set Y)) :
    pr_Test X σ → Set (Set X) :=
  fun c => (fun s => e ⁻¹' s) '' F (c.image e)

theorem pr_pull_bounded (e : X ↪ Y) {F : pr_Test Y σ → Set (Set Y)}
    (h : pr_Bounded F θ) : pr_Bounded (pr_pull e F) θ := by
  intro c
  refine ⟨mk_image_le.trans (h _).1, ?_⟩
  rintro s ⟨t,ht,rfl⟩
  intro x hx
  have hxt : e x ∈ (c.image e).val := (h _).2 ht hx
  obtain ⟨y,hy,he⟩ := hxt
  exact e.injective he ▸ hy

theorem pr_pull_cover (e : X ↪ Y) {F : pr_Test Y σ → Set (Set Y)}
    {A : Set Y} (h : pr_Cover F μ A) : pr_Cover (pr_pull e F) μ (e ⁻¹' A) := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨fun i => e ⁻¹' B i, ?_, ?_⟩
  · rw [← hB, preimage_iUnion]
  · intro i c
    refine ⟨B i ∩ e '' c.val, h i (c.image e), ?_⟩
    change e ⁻¹' (B i ∩ e '' c.val) = e ⁻¹' B i ∩ c.val
    rw [preimage_inter, preimage_image_eq _ e.injective]

theorem pr_all_down (e : X ↪ Y) (h : pr_All σ θ μ Y) : pr_All σ θ μ X := by
  obtain ⟨F,hF,h⟩ := h
  refine ⟨pr_pull e F, pr_pull_bounded e hF, fun A => ?_⟩
  simpa only [preimage_image_eq _ e.injective] using pr_pull_cover e (h (e '' A))

/-- 在无限基数上，原来只覆盖全尺寸集合，等价于覆盖任意子集。 -/
theorem pr_all_iff (hX : ℵ₀ ≤ #X) : pr_Pr σ θ μ X ↔ pr_All σ θ μ X := by
  constructor
  · rintro ⟨F,hF,h⟩
    have he : #(X ⊕ X) = #X := by simpa only [mk_sum, Cardinal.lift_id] using add_eq_self hX
    obtain ⟨e⟩ := Cardinal.eq.1 he
    let l : X ↪ X := ⟨fun x => e (Sum.inl x), e.injective.comp Sum.inl_injective⟩
    let r : X ↪ X := ⟨fun x => e (Sum.inr x), e.injective.comp Sum.inr_injective⟩
    refine ⟨pr_pull l F, pr_pull_bounded l hF, fun A => ?_⟩
    let D : Set X := l '' A ∪ range r
    have hD : #D = #X := le_antisymm (mk_subtype_le _) (by
      rw [← mk_range_eq _ r.injective]
      exact mk_le_mk_of_subset subset_union_right)
    have hA : l ⁻¹' D = A := by
      ext x
      change l x ∈ l '' A ∪ range r ↔ x ∈ A
      simp only [mem_union, mem_image, mem_range]
      constructor
      · rintro (⟨y,hy,he⟩ | ⟨y,hy⟩)
        · exact l.injective he ▸ hy
        · exact False.elim (Sum.inr_ne_inl (e.injective hy))
      · exact fun hx => Or.inl ⟨x,hx,rfl⟩
    rw [← hA]
    exact pr_pull_cover l (h D hD)
  · rintro ⟨F,hF,h⟩
    exact ⟨F,hF,fun A _ => h A⟩

/-- 第四参数的下降单调性，从一个统一迹表拉回。 -/
theorem pr_down (hY : ℵ₀ ≤ #Y) (hXY : #X ≤ #Y) (h : pr_Pr σ θ μ Y) :
    pr_Pr σ θ μ X := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hXY
  obtain ⟨F,hF,hA⟩ := pr_all_down e ((pr_all_iff hY).mp h)
  exact ⟨F,hF,fun A _ => hA A⟩

/-- 容量不超过 σ 的局部迹延拓到原定义要求的精确尺寸 σ。 -/
theorem pr_test_extend (hσ : ℵ₀ ≤ σ) (hX : σ ≤ #X) (S : Set X) (hS : #S ≤ σ) :
    ∃ c : pr_Test X σ, S ⊆ c.val := by
  obtain ⟨T,hT⟩ := le_mk_iff_exists_set.mp hX
  refine ⟨⟨S ∪ T, le_antisymm ?_ ?_⟩, subset_union_left⟩
  · exact (mk_union_le S T).trans (by rw [hT]; exact (add_le_add_left hS _).trans_eq (add_eq_self hσ))
  · rw [← hT]
    exact mk_le_mk_of_subset subset_union_right

/-- 纸稿的分块证明：每个测试集至多访问 σ 个块。 -/
theorem pr_sigma {X : J → Type u}
    (hσ : ℵ₀ ≤ σ) (hσθ : σ ≤ θ) (hθμ : θ ≤ μ)
    (hJ : #J ≤ μ) (hX : ∀ j, σ ≤ #(X j))
    (h : ∀ j, pr_All σ θ μ (X j)) : pr_All σ θ μ (Σ j, X j) := by
  classical
  choose F hF h using h
  let f (j : J) : X j ↪ Σ j, X j := ⟨Sigma.mk j, fun a b e => Sigma.mk.inj_iff.mp e |>.2 |> eq_of_heq⟩
  have hd (c : pr_Test (Σ j, X j) σ) (j : J) :
      ∃ d : pr_Test (X j) σ, f j ⁻¹' c.val ⊆ d.val := by
    apply pr_test_extend hσ (hX j)
    refine le_trans ?_ c.property.le
    exact mk_le_of_injective (f := fun x : f j ⁻¹' c.val => (⟨f j x.val,x.property⟩ : c.val))
      (fun a b hab => Subtype.ext ((f j).injective (congrArg Subtype.val hab)))
  choose d hd using hd
  let I (c : pr_Test (Σ j, X j) σ) : Set J := range fun x : c.val => x.val.1
  let T (c : pr_Test (Σ j, X j) σ) (j : J) : Set (Set (Σ j, X j)) :=
    (fun s => f j '' s ∩ c.val) '' F j (d c j)
  let G (c : pr_Test (Σ j, X j) σ) := insert ∅ (⋃ j : I c, T c j.val)
  refine ⟨G, ?_, ?_⟩
  · intro c
    have hI : #(I c) ≤ σ := by
      change #(range fun x : c.val => x.val.1) ≤ σ
      exact mk_range_le.trans c.property.le
    have hT (j : I c) : #(T c j.val) ≤ θ := mk_image_le.trans (hF _ _).1
    have hU := mk_iUnion_le (fun j : I c => T c j.val)
    have hU' : #(⋃ j : I c, T c j.val) ≤ θ := hU.trans (calc
      #(I c) * (⨆ j : I c, #(T c j.val)) ≤ θ * θ :=
        mul_le_mul' (hI.trans hσθ) (ciSup_le' hT)
      _ = θ := mul_eq_self (hσ.trans hσθ))
    refine ⟨mk_insert_le.trans ((add_le_add_left hU' _).trans_eq
      (add_eq_left (hσ.trans hσθ) (one_le_aleph0.trans (hσ.trans hσθ)))), ?_⟩
    intro s hs
    rcases hs with rfl | hs
    · exact empty_subset _
    · obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hs
      exact inter_subset_right
  · intro A
    choose B hB ht using fun j => h j (f j ⁻¹' A)
    let C : J × μ.out → Set (Σ j, X j) := fun p => f p.1 '' B p.1 p.2
    have hC : (⋃ p, C p) = A := by
      ext x
      constructor
      · intro hx
        obtain ⟨⟨j,i⟩,y,hy,rfl⟩ := mem_iUnion.mp hx
        have : y ∈ ⋃ i, B j i := mem_iUnion.mpr ⟨i,hy⟩
        rwa [hB j] at this
      · intro hx
        have hy : x.2 ∈ ⋃ i, B x.1 i := by rw [hB]; exact hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨(x.1,i), x.2,hi,by cases x; rfl⟩
    have hCt (p : J × μ.out) (c : pr_Test (Σ j, X j) σ) :
        C p ∩ c.val ∈ G c := by
      by_cases hp : p.1 ∈ I c
      · apply mem_insert_of_mem
        apply mem_iUnion.mpr
        refine ⟨⟨p.1,hp⟩, B p.1 p.2 ∩ (d c p.1).val, ht _ _ _, ?_⟩
        ext x
        simp only [mem_inter_iff, mem_image]
        constructor
        · rintro ⟨⟨y,⟨hy,_⟩,rfl⟩,hx⟩
          exact ⟨⟨y,hy,rfl⟩,hx⟩
        · rintro ⟨⟨y,hy,rfl⟩,hx⟩
          exact ⟨⟨y,⟨hy,hd _ _ hx⟩,rfl⟩,hx⟩
      · have hz : C p ∩ c.val = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          rintro x ⟨⟨y,_,rfl⟩,hx⟩
          exact hp ⟨⟨f p.1 y,hx⟩,rfl⟩
        rw [hz]; exact mem_insert _ _
    have hc : #(J × μ.out) ≤ μ := by
      rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_out]
      exact (mul_le_mul' hJ le_rfl).trans_eq (mul_eq_self (hσ.trans (hσθ.trans hθμ)))
    obtain ⟨e⟩ := Cardinal.le_def _ _ |>.mp (hc.trans_eq (mk_out μ).symm)
    let D (i : μ.out) : Set (Σ j, X j) := if hi : i ∈ range e then C (Classical.choose hi) else ∅
    refine ⟨D, ?_, ?_⟩
    · rw [← hC]
      ext x
      simp only [D, mem_iUnion]
      constructor
      · rintro ⟨i,hi⟩
        split_ifs at hi with h
        · exact ⟨_,hi⟩
        · exact False.elim hi
      · rintro ⟨p,hp⟩
        refine ⟨e p, ?_⟩
        have he : e p ∈ range e := ⟨p,rfl⟩
        rw [dite_eq_left he, show Classical.choose he = p from e.injective (Classical.choose_spec he)]
        exact hp
    · intro i c
      dsimp only [D]
      split_ifs with hi
      · exact hCt _ _
      · rw [empty_inter]; exact mem_insert _ _

/-- 对第四参数的通常基数定义。 -/
abbrev pr_card (σ θ μ Λ : Cardinal.{u}) := pr_Pr σ θ μ Λ.out

/-- 任意共尾族可以缩至 cf(Λ) 个块；不要求 Λ 正则。 -/
theorem pr_continuity {Λ : Cardinal.{u}}
    (hσ : ℵ₀ ≤ σ) (hσθ : σ ≤ θ) (hθμ : θ ≤ μ)
    (hc : Λ.ord.cof ≤ μ)
    (h : ∀ κ < Λ, ∃ ν, κ < ν ∧ ν < Λ ∧ σ ≤ ν ∧ pr_card σ θ μ ν) :
    pr_card σ θ μ Λ := by
  classical
  obtain ⟨s,hs,hs'⟩ := Order.exists_cof_eq Λ.ord.ToType
  have hsμ : #s ≤ μ := by rw [hs',cof_toType]; exact hc
  let k (j : s) := (typein (α := Λ.ord.ToType) (· < ·) j.val).card
  have hk (j : s) : k j < Λ := lt_ord.mp (typein_lt_self j.val)
  choose ν hν _ hX hPr using fun j => h (k j) (hk j)
  have hL (j : s) : pr_All σ θ μ (ν j).out :=
    (pr_all_iff (by rw [mk_out]; exact hσ.trans (hX j))).mp (hPr j)
  have hsum : #Λ.out ≤ #(Σ j : s, (ν j).out) := by
    rw [mk_out]
    apply le_of_forall_lt
    intro κ hκ
    have ho : κ.ord < typeLT Λ.ord.ToType := by rw [type_toType]; exact ord_lt_ord.mpr hκ
    obtain ⟨a,ha⟩ := typein_surj (α := Λ.ord.ToType) (· < ·) ho
    obtain ⟨b,hb,hab⟩ := hs a
    let j : s := ⟨b,hb⟩
    have hkj : κ ≤ k j := by
      apply ord_le.mp
      rw [← ha]
      exact (typein_le_typein' Λ.ord).mpr hab
    have hι : #(ν j).out ≤ #(Σ j : s, (ν j).out) :=
      mk_le_of_injective (f := fun x : (ν j).out => (⟨j,x⟩ : Σ i : s, (ν i).out))
        (fun _ _ e => eq_of_heq (Sigma.mk.inj_iff.mp e).2)
    exact (hkj.trans_lt (hν j)).trans_le (by simpa only [mk_out] using hι)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hsum
  obtain ⟨F,hF,hA⟩ := pr_all_down e (pr_sigma hσ hσθ hθμ hsμ
    (fun j => by rw [mk_out]; exact hX j) hL)
  exact ⟨F,hF,fun A _ => hA A⟩

/-- 原问题 4.10：有限各层的 Pr 蕴含 ℵω 层，不存在所问的不紧性。 -/
theorem pr_q410
    (h : ∀ n : ℕ, 2 < n → pr_card ℵ₀ ℵ₁ (ℵ_ 2) (ℵ_ (n : Ordinal.{u}))) :
    pr_card ℵ₀ ℵ₁ (ℵ_ 2) (ℵ_ (ω : Ordinal.{u})) := by
  apply pr_continuity le_rfl (aleph0_le_aleph 1) (aleph_le_aleph.mpr (by exact_mod_cast (show (1 : ℕ) ≤ 2 by decide)))
  · rw [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0]
    exact aleph0_le_aleph 2
  · intro κ hκ
    obtain ⟨o,ho,hko⟩ := (isNormal_aleph.lt_iff_exists_lt isSuccLimit_omega0).mp hκ
    obtain ⟨n,rfl⟩ := lt_omega0.mp ho
    let m : ℕ := n + 3
    refine ⟨ℵ_ (m : Ordinal.{u}), hko.trans_le ?_, aleph_lt_aleph.mpr (natCast_lt_omega0 m),
      aleph0_le_aleph _, h m (by dsimp [m]; omega)⟩
    exact aleph_le_aleph.mpr (by exact_mod_cast (show n ≤ m by dsimp [m]; omega))

end MarunShelahSwitzer
