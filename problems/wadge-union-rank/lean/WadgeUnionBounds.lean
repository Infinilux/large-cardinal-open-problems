module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Logic.Equiv.Nat

/-!
# 固定粗 Wadge 度的并：可达的精确上界

对应纸稿 §5 的最后两项结论。全部集合都在同一个 Baire 空间内；
用显式坐标编码实现乘积，不假设有 Wadge 秩或决定性。
二元结论写成上界的等价刻画，可数结论直接给出最大元及其实现。
这里不证明纸稿 §4 的序数下界。
-/

@[expose] public section

namespace WadgeUnion

open Set

abbrev X := ℕ → ℕ

/-- 普通归约、允许对目标取补的粗归约，以及同粗度。 -/
def W_red (A B : Set X) : Prop :=
  ∃ f : X → X, Continuous f ∧ ∀ x, x ∈ A ↔ f x ∈ B

def W_co (A B : Set X) : Prop := W_red A B ∨ W_red A Bᶜ

def W_eq (A B : Set X) : Prop := W_co A B ∧ W_co B A

def W_sign (b : Bool) (P : Set X) : Set X := if b then Pᶜ else P

private theorem W_comp {A B C : Set X} (h : W_red A B) (k : W_co B C) : W_co A C := by
  obtain ⟨f, hf, ef⟩ := h
  rcases k with ⟨g, hg, eg⟩ | ⟨g, hg, eg⟩
  · exact Or.inl ⟨g ∘ f, hg.comp hf, fun x => (ef x).trans (eg _)⟩
  · exact Or.inr ⟨g ∘ f, hg.comp hf, fun x => (ef x).trans (eg _)⟩

/-- 连续投影有连续截面，故有符号圆柱与底集同粗度。 -/
theorem W_cylinder (b : Bool) (P : Set X) (f g : X → X)
    (hf : Continuous f) (hg : Continuous g) (e : Function.LeftInverse f g) :
    W_eq (f ⁻¹' W_sign b P) P := by
  cases b
  · exact ⟨Or.inl ⟨f, hf, fun _ => Iff.rfl⟩,
      Or.inl ⟨g, hg, fun x => by change x ∈ P ↔ f (g x) ∈ P; rw [e]⟩⟩
  · refine ⟨Or.inr ⟨f, hf, fun _ => Iff.rfl⟩, Or.inr ⟨g, hg, fun x => ?_⟩⟩
    change x ∈ P ↔ ¬ f (g x) ∉ P
    simp [e x]

/-- 偶数、奇数坐标分别给出乘积的两轴。 -/
def W_axes : X ≃ₜ X × X :=
  (Homeomorph.piCongrLeft (Y := fun _ : ℕ => ℕ) Equiv.natSumNatEquivNat).symm.trans
    (Homeomorph.sumPiEquivProdPi ℕ ℕ (fun _ => ℕ))

def W_bin (b c : Bool) (P : Set X) : Set X :=
  {x | (W_axes x).1 ∈ W_sign b P ∨ (W_axes x).2 ∈ W_sign c P}

private theorem W_bin_red {A B P : Set X} {b c : Bool}
    (h : W_red A (W_sign b P)) (k : W_red B (W_sign c P)) :
    W_red (A ∪ B) (W_bin b c P) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  refine ⟨fun x => W_axes.symm (f x, g x), W_axes.symm.continuous.comp (hf.prodMk hg), ?_⟩
  intro x
  simpa only [W_bin, mem_ofPred_eq, W_axes.apply_symm_apply, mem_union] using
    (or_congr (ef x) (eg x))

/-- 二元并族的上界，恰是三个实际可达的有符号圆柱并的共同上界。 -/
theorem W_binary_bounds (P Q : Set X) :
    (∀ A B, W_eq A P → W_eq B P → W_co (A ∪ B) Q) ↔
      W_co (W_bin false false P) Q ∧ W_co (W_bin false true P) Q ∧
        W_co (W_bin true true P) Q := by
  constructor
  · intro h
    let d : X → X := fun x => W_axes.symm (x, x)
    have hd : Continuous d := W_axes.symm.continuous.comp (continuous_id.prodMk continuous_id)
    have hu (b c : Bool) : W_co (W_bin b c P) Q :=
      h _ _ (W_cylinder b P _ d (continuous_fst.comp W_axes.continuous) hd
        (fun x => congrArg Prod.fst (W_axes.apply_symm_apply (x, x))))
        (W_cylinder c P _ d (continuous_snd.comp W_axes.continuous) hd
        (fun x => congrArg Prod.snd (W_axes.apply_symm_apply (x, x))))
    exact ⟨hu _ _, hu _ _, hu _ _⟩
  · rintro ⟨hpp, hpn, hnn⟩ A B ⟨ha, _⟩ ⟨hb, _⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact W_comp (W_bin_red (b := false) (c := false) ha hb) hpp
    · exact W_comp (W_bin_red (b := false) (c := true) ha hb) hpn
    · rw [union_comm]
      exact W_comp (W_bin_red (b := false) (c := true) hb ha) hpn
    · exact W_comp (W_bin_red (b := true) (c := true) ha hb) hnn

/-- 自然数配对把 Baire 空间分成可数行，第 2n 行取正号，第 2n+1 行取负号。 -/
def W_rows : X ≃ₜ ((Bool × ℕ) → X) :=
  ((Homeomorph.piCongrLeft (Y := fun _ : ℕ => ℕ) Nat.pairEquiv).symm.trans
    Homeomorph.piCurry).trans
    (Homeomorph.piCongrLeft (Y := fun _ : ℕ => X) Equiv.boolProdNatEquivNat).symm

def W_omega (P : Set X) : Set X :=
  {x | ∃ i : Bool × ℕ, W_rows x i ∈ W_sign i.1 P}

/-- 显式给出同粗度的可数个操作数，而非只证明存在某个上界。 -/
theorem W_countable_attain (P : Set X) :
    ∃ A : ℕ → Set X, (∀ n, W_eq (A n) P) ∧ (⋃ n, A n) = W_omega P := by
  let E := Equiv.boolProdNatEquivNat
  let C (i : Bool × ℕ) := (fun x => W_rows x i) ⁻¹' W_sign i.1 P
  refine ⟨fun n => C (E.symm n), fun n => ?_, ?_⟩
  · exact W_cylinder _ P _ (fun x => W_rows.symm (fun _ => x))
      ((continuous_apply _).comp W_rows.continuous)
      (W_rows.symm.continuous.comp (continuous_pi fun _ => continuous_id))
      (fun x => congrFun (W_rows.apply_symm_apply (fun _ => x)) _)
  · ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨E.symm n, hn⟩
    · rintro ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨E i, by rw [E.symm_apply_apply]; exact hi⟩

/-- 非平凡时甚至得到普通归约：将第 n 个归约放入符号匹配的行，
另一行填入使该行不命中的常值。操作数仅需粗归约到底集。 -/
theorem W_countable_red {P : Set X} (hp : P.Nonempty) (hq : Pᶜ.Nonempty)
    (A : ℕ → Set X) (h : ∀ n, W_co (A n) P) :
    W_red (⋃ n, A n) (W_omega P) := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  have hs (n : ℕ) : ∃ b : Bool, W_red (A n) (W_sign b P) := by
    rcases h n with hn | hn
    · exact ⟨false, hn⟩
    · exact ⟨true, hn⟩
  choose b f hf ef using hs
  let z (i : Bool × ℕ) : X := if i.1 then p else q
  have hz (i : Bool × ℕ) : z i ∉ W_sign i.1 P := by
    rcases i with ⟨_ | _, n⟩
    · exact hq
    · exact fun hn => hn hp
  let F (x : X) (i : Bool × ℕ) := if i.1 = b i.2 then f i.2 x else z i
  have hF : Continuous F := continuous_pi fun i => by
    by_cases hi : i.1 = b i.2
    · simpa only [F, ite_eq_left hi] using hf i.2
    · simpa only [F, ite_eq_right hi] using (continuous_const (y := z i) : Continuous (fun _ : X => z i))
  refine ⟨fun x => W_rows.symm (F x), W_rows.symm.continuous.comp hF, fun x => ?_⟩
  change x ∈ ⋃ n, A n ↔ ∃ i, W_rows (W_rows.symm (F x)) i ∈ W_sign i.1 P
  rw [W_rows.apply_symm_apply, mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨(b n, n), by simpa only [F, ite_eq_left rfl] using (ef n x).mp hn⟩
  · rintro ⟨i, hi⟩
    by_cases e : i.1 = b i.2
    · exact ⟨i.2, (ef i.2 x).mpr (by simpa only [F, ite_eq_left e, e] using hi)⟩
    · exact (hz i (by simpa only [F, ite_eq_right e] using hi)).elim

private theorem W_trivial (A : Set X) : W_co A univ ↔ A = univ ∨ A = ∅ := by
  constructor
  · rintro (⟨f, _, h⟩ | ⟨f, _, h⟩)
    · exact Or.inl (eq_univ_of_forall fun x => (h x).mpr trivial)
    · exact Or.inr (eq_empty_iff_forall_notMem.mpr fun x hx => (h x).mp hx trivial)
  · rintro (rfl | rfl)
    · exact Or.inl ⟨id, continuous_id, fun _ => Iff.rfl⟩
    · exact Or.inr ⟨id, continuous_id, fun _ => by simp⟩

/-- 任意粗度（包括平凡度）的可数并都有可达最大度。 -/
theorem W_countable_max (P : Set X) :
    (∃ A : ℕ → Set X, (∀ n, W_eq (A n) P) ∧ (⋃ n, A n) = W_omega P) ∧
      ∀ A : ℕ → Set X, (∀ n, W_co (A n) P) → W_co (⋃ n, A n) (W_omega P) := by
  refine ⟨W_countable_attain P, fun A h => ?_⟩
  by_cases ht : P.Nonempty ∧ Pᶜ.Nonempty
  · exact Or.inl (W_countable_red ht.1 ht.2 A h)
  have ht' : P = ∅ ∨ P = univ := by
    by_cases hp : P.Nonempty
    · exact Or.inr (eq_univ_of_forall fun x => by_contra fun hx => ht ⟨hp, x, hx⟩)
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hp)
  have hu : W_omega P = univ := eq_univ_of_forall fun x => by
    rcases ht' with rfl | rfl
    · exact ⟨(true, 0), fun hx => hx⟩
    · exact ⟨(false, 0), trivial⟩
  rw [hu, W_trivial]
  have ha (n : ℕ) : A n = univ ∨ A n = ∅ := by
    apply (W_trivial _).mp
    rcases ht' with rfl | rfl
    · simpa only [W_co, compl_empty, compl_univ, or_comm] using h n
    · exact h n
  by_cases e : ∃ n, A n = univ
  · obtain ⟨n, hn⟩ := e
    exact Or.inl (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨n, hn ▸ trivial⟩)
  · exact Or.inr (by simp [fun n => (ha n).resolve_left (fun hn => e ⟨n, hn⟩)])

end WadgeUnion
