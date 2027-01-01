module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.CountableCover
public import Mathlib.Order.Ideal
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Lattice

@[expose] public section
open Set Cardinal Order Filter
open scoped Cardinal
namespace Ditor
universe u
variable {P : Type u}

/-- PID 的原量词：对含有限集的可数集合 P-理想作二分。 -/
def dt_PIdeal (I : Set (Set P)) : Prop :=
  (∀ a : Set P, a.Finite → a ∈ I) ∧
  (∀ a ∈ I, a.Countable ∧ ∀ b ⊆ a, b ∈ I) ∧
  (∀ a ∈ I, ∀ b ∈ I, a ∪ b ∈ I) ∧
  (∀ a : ℕ → Set P, (∀ n, a n ∈ I) → ∃ b ∈ I, ∀ n, (a n \ b).Finite)

def dt_PID (P : Type u) : Prop :=
  ∀ I : Set (Set P), dt_PIdeal I →
    (∃ X : Set P, ¬ X.Countable ∧ ∀ a ⊆ X, a.Countable → a ∈ I) ∨
    (∃ A : ℕ → Set P, (⋃ n, A n) = Set.univ ∧ ∀ n a, a ∈ I → (A n ∩ a).Finite)

/-- 任意两个元素已经足以决定三元并。 -/
def dt_breadth2 [SemilatticeSup P] : Prop :=
  ∀ a b c : P, a ⊔ b ⊔ c = a ⊔ b ∨ a ⊔ b ⊔ c = a ⊔ c ∨ a ⊔ b ⊔ c = b ⊔ c

variable [SemilatticeSup P] {κ : Cardinal.{u}}

omit [SemilatticeSup P] in
private theorem dt_union_bound {ι : Type u} {ν : Cardinal.{u}}
    (hν : ℵ₀ ≤ ν) (hι : #ι ≤ ν) (f : ι → Set P) (hf : ∀ i, #(f i) ≤ ν) :
    #(⋃ i, f i) ≤ ν :=
  (mk_iUnion_le f).trans ((mul_le_mul' hι (ciSup_le' hf)).trans_eq (mul_eq_self hν))

/-- 包含给定小集的 κ 大小理想，以有限并及向下闭包实际构造。 -/
private theorem dt_large_ideal (hκ : ℵ₀ ≤ κ) (hp : κ < #P)
    (hs : ∀ p : P, #(Iic p) < κ) {S : Set P} (hS : #S ≤ κ) :
    ∃ J : Set P, S ⊆ J ∧ #J = κ ∧ IsLowerSet J ∧ ∀ a ∈ J, ∀ b ∈ J, a ⊔ b ∈ J := by
  classical
  obtain ⟨B, hB⟩ := le_mk_iff_exists_set.mp hp.le
  let B' := S ∪ B
  have hb : #B' = κ := le_antisymm
    ((mk_union_le S B).trans ((add_le_add hS hB.le).trans_eq (add_eq_self hκ)))
    (hB.symm.le.trans (mk_le_mk_of_subset subset_union_right))
  have hInf : Infinite B' := aleph0_le_mk_iff.mp (hb ▸ hκ)
  obtain ⟨z⟩ := Infinite.nonempty (α := B')
  let f (s : Finset B') : P := (insert z s).sup' (Finset.insert_nonempty _ _) Subtype.val
  have hmono : Monotone f := fun a b hab =>
    Finset.sup'_mono Subtype.val (Finset.insert_subset_insert _ hab) (Finset.insert_nonempty _ _)
  let J := ⋃ s, Iic (f s)
  have hbJ : B' ⊆ J := fun a ha => mem_iUnion.mpr ⟨{⟨a,ha⟩}, by
    change a ≤ f {⟨a,ha⟩}
    exact Finset.le_sup' Subtype.val (Finset.mem_insert_of_mem (Finset.mem_singleton_self ⟨a,ha⟩))⟩
  refine ⟨J, subset_union_left.trans hbJ, le_antisymm
    (dt_union_bound hκ (by rw [mk_finset_of_infinite, hb]) _ fun s => (hs _).le)
    (hb.symm.le.trans (mk_le_mk_of_subset hbJ)), ?_, ?_⟩
  · intro a b hab hb
    obtain ⟨s,hs⟩ := mem_iUnion.mp hb
    exact mem_iUnion.mpr ⟨s,hab.trans hs⟩
  · intro a ha b hb
    obtain ⟨s,ha⟩ := mem_iUnion.mp ha
    obtain ⟨t,hb⟩ := mem_iUnion.mp hb
    exact mem_iUnion.mpr ⟨s ∪ t, sup_le (ha.trans (hmono Finset.subset_union_left))
      (hb.trans (hmono Finset.subset_union_right))⟩

/-- κ 大小理想具有一个递增的可数截段列，吸收每个主理想的交。 -/
private theorem dt_chart (hκ : κ.IsSingular) (hcof : κ.ord.cof = ℵ₀) (hp : κ < #P)
    (hb : dt_breadth2 (P := P)) (hs : ∀ p : P, #(Iic p) < κ)
    {J : Set P} (hJ : #J = κ) (hl : IsLowerSet J) (hj : ∀ a ∈ J, ∀ b ∈ J, a ⊔ b ∈ J) :
    ∃ w : ℕ → P, Monotone w ∧ ∀ p, ∃ n, J ∩ Iic p ⊆ Iic (w n) := by
  classical
  obtain ⟨x,hx⟩ : Jᶜ.Nonempty := by
    by_contra! h; have hh : J = Set.univ := by rw [← compl_compl J, h, compl_empty]
    rw [hh, mk_univ] at hJ; exact hp.not_ge hJ.le
  let g (a : J) := x ⊔ a.val
  have hchain (a b : J) : g a ≤ g b ∨ g b ≤ g a := by
    rcases hb x a b with h | h | h
    · exact Or.inr (by dsimp [g]; rw [← h]; exact sup_le (le_sup_left.trans le_sup_left) le_sup_right)
    · exact Or.inl (by dsimp [g]; rw [← h]; exact le_sup_left)
    · have hx' : x ≤ a.val ⊔ b.val := by rw [← h]; exact le_sup_left.trans le_sup_left
      exact (hx (hl hx' (hj _ a.property _ b.property))).elim
  -- 若初段大小都不超过 μ，则取大小 ν>μ 的子集强制矛盾。
  have hbig (μ : Cardinal.{u}) (hμ : μ < κ) : ∃ a : J, μ < #(J ∩ Iic (g a) : Set P) := by
    by_contra! h
    let ν := succ (max μ ℵ₀)
    have hν : ν < κ := hκ.isSuccLimit.succ_lt (max_lt hμ (hcof ▸ hκ.cof_ord_lt))
    have hμν : μ < ν := (le_max_left _ _).trans_lt (lt_succ _)
    obtain ⟨B,hB⟩ := le_mk_iff_exists_set.mp (hν.le.trans hJ.symm.le)
    have hcov (a : J) : ∃ b : B, g a ≤ g b.val := by
      by_contra! hh
      have hB' : #B ≤ #(J ∩ Iic (g a) : Set P) := mk_le_of_injective
        (f := fun b : B => (⟨b.val.val,b.val.property,le_sup_right.trans ((hchain a b.val).resolve_left (hh b))⟩ : ↑(J ∩ Iic (g a))))
        (fun b c he => Subtype.ext (Subtype.ext (congrArg (fun z : ↑(J ∩ Iic (g a)) => z.val) he)))
      exact hμν.not_ge (hB.symm.le.trans (hB'.trans (h a)))
    have hU : J ⊆ ⋃ b : B, J ∩ Iic (g b.val) := fun a ha =>
      let ⟨b,hb⟩ := hcov ⟨a,ha⟩
      mem_iUnion.mpr ⟨b,ha,le_sup_right.trans hb⟩
    exact hν.not_ge (hJ.symm.le.trans ((mk_le_mk_of_subset hU).trans
      (dt_union_bound ((le_max_right _ _).trans (le_succ _)) hB.le _ fun b => (h b.val).trans hμν.le)))
  obtain ⟨A,hA,hAc⟩ := Order.exists_cof_eq (Iio κ.ord)
  have hAc' : A.Countable := by
    apply mk_le_aleph0_iff.mp
    rw [hAc, Ordinal.cof_Iio, ← Ordinal.lift_cof, hcof]
    simp
  have hAne : A.Nonempty := by
    obtain ⟨o,ho, _⟩ := hA ⟨0, by simpa using hκ.pos⟩
    exact ⟨o,ho⟩
  obtain ⟨e,rfl⟩ := hAc'.exists_eq_range hAne
  have hn (n : ℕ) : (e n).val.card < κ := Cardinal.lt_ord.mp (e n).property
  choose a ha using fun n => hbig (e n).val.card (hn n)
  let v : ℕ → J := fun n => Nat.rec (a 0)
    (fun n b => if g b ≤ g (a (n+1)) then a (n+1) else b) n
  let w n := g (v n)
  have hW : Monotone w := monotone_nat_of_le_succ fun n => by
    change g (v n) ≤ g (if g (v n) ≤ g (a (n+1)) then a (n+1) else v n)
    split_ifs <;> simp_all
  have hV (n) : g (a n) ≤ w n := by
    cases n with
    | zero => exact le_rfl
    | succ n =>
      change g (a (n+1)) ≤ g (if g (v n) ≤ g (a (n+1)) then a (n+1) else v n)
      split_ifs with h
      · exact le_rfl
      · exact (hchain _ _).resolve_left h
  have hco (b : J) : ∃ n, g b ≤ w n := by
    by_contra! h
    have hcut : #(J ∩ Iic (g b) : Set P) < κ := (mk_le_mk_of_subset inter_subset_right).trans_lt (hs (g b))
    obtain ⟨_,⟨n,rfl⟩,ho⟩ := hA ⟨(#(J ∩ Iic (g b) : Set P)).ord, Cardinal.ord_lt_ord.mpr hcut⟩
    have hc : #(J ∩ Iic (g b) : Set P) ≤ (e n).val.card := by
      simpa using Ordinal.card_le_card ho
    exact (ha n).not_ge ((mk_le_mk_of_subset (inter_subset_inter_right _ (Iic_subset_Iic.mpr
      ((hV n).trans ((hchain b (v n)).resolve_left (h n)))))).trans hc)
  refine ⟨w,hW,fun p => ?_⟩
  by_contra! h
  have hbound (b : J) : g b ≤ x ⊔ p := by
    obtain ⟨n,hn⟩ := hco b
    obtain ⟨z,⟨hz,hzp⟩,hz'⟩ := Set.not_subset.mp (h n)
    have hle : w n ≤ g ⟨z,hz⟩ := (hchain (v n) ⟨z,hz⟩).resolve_right
      (fun hh => hz' (le_sup_right.trans hh))
    exact hn.trans (hle.trans (sup_le_sup_left hzp _))
  have : κ ≤ #(Iic (x ⊔ p)) := hJ.symm.le.trans
    (mk_le_mk_of_subset fun b hb => le_sup_right.trans (hbound ⟨b,hb⟩))
  exact (hs _).not_ge this

/-- Ditor 第二问的 PID 否定结论，适用于任意奇异可数共尾基数。 -/
theorem dt_q2 (hpid : dt_PID P) (hκ : κ.IsSingular) (hcof : κ.ord.cof = ℵ₀)
    (hp : κ < #P) (hb : dt_breadth2 (P := P)) (hs : ∀ p : P, #(Iic p) < κ) : False := by
  classical
  let I : Set (Set P) := {a | a.Countable ∧ ∀ p : P, (a ∩ Iic p).Finite}
  have hsmall {S : Set P} (hS : #S ≤ κ) : ∃ w : ℕ → P, Monotone w ∧ ∀ p,
      ∃ n, S ∩ Iic p ⊆ Iic (w n) := by
    obtain ⟨J,hSJ,hJ,hl,hj⟩ := dt_large_ideal hκ.aleph0_le hp hs hS
    obtain ⟨w,hw,hc⟩ := dt_chart hκ hcof hp hb hs hJ hl hj
    exact ⟨w,hw,fun p => let ⟨n,hn⟩ := hc p; ⟨n,(inter_subset_inter_left _ hSJ).trans hn⟩⟩
  -- 沿递增截点削去各可数集的有限初段，即得 P-理想的伪上界。
  have hI : dt_PIdeal I := by
    refine ⟨fun a ha => ⟨ha.countable,fun p => ha.inter_of_left _⟩,
      fun a ha => ⟨ha.1,fun b hba => ⟨ha.1.mono hba,fun p => (ha.2 p).subset (inter_subset_inter_left _ hba)⟩⟩,
      fun a ha b hb => ⟨ha.1.union hb.1,fun p => by rw [union_inter_distrib_right]; exact (ha.2 p).union (hb.2 p)⟩, ?_⟩
    intro a ha
    let S := ⋃ n, a n
    have hc : S.Countable := countable_iUnion fun n => (ha n).1
    obtain ⟨w,hw,hc'⟩ := hsmall ((mk_le_aleph0_iff.mpr hc).trans hκ.aleph0_le)
    let b := ⋃ n, a n \ Iic (w n)
    refine ⟨b,⟨countable_iUnion fun n => ((ha n).1).mono sdiff_subset, ?_⟩,fun n =>
      ((ha n).2 (w n)).subset fun x hx => ⟨hx.1,by by_contra hh; exact hx.2 (mem_iUnion.mpr ⟨n,hx.1,hh⟩)⟩⟩
    intro p
    obtain ⟨n,hn⟩ := hc' p
    refine (Set.Finite.biUnion (finite_lt_nat n) fun m _ => (ha m).2 p).subset ?_
    rintro x ⟨hx,hxp⟩
    obtain ⟨m,hxm,hxw⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨by exact lt_of_not_ge fun hm => hxw ((hn ⟨mem_iUnion.mpr ⟨m,hxm⟩,hxp⟩).trans (hw hm)),hxm,hxp⟩⟩
  rcases hpid I hI with ⟨X,hX,hXI⟩ | ⟨A,hA,horth⟩
  · have hκ₁ : ℵ₁ ≤ κ := by rw [← succ_aleph0]; exact succ_le_iff.mpr (hcof ▸ hκ.cof_ord_lt)
    obtain ⟨B,hB⟩ := le_mk_iff_exists_set.mp (show ℵ₁ ≤ #X from (succ_aleph0 ▸ succ_le_iff.mpr (lt_of_not_ge fun h => hX (mk_le_aleph0_iff.mp h))))
    let Y : Set P := Subtype.val '' B
    have hY : #Y = ℵ₁ := (mk_image_eq_of_injOn Subtype.val B Subtype.val_injective.injOn).trans hB
    obtain ⟨w,hw,hc⟩ := hsmall (hY ▸ hκ₁)
    have hfin (n : ℕ) : (Y ∩ Iic (w n)).Finite := by
      by_contra hh
      obtain ⟨Z,hZ,hZc,hZi⟩ := (Set.not_finite.mp hh).exists_subset_countable_infinite
      have hZI := hXI Z (hZ.trans (inter_subset_left.trans (by rintro _ ⟨x,_,rfl⟩; exact x.property))) hZc
      exact hZi ((hZI.2 (w n)).subset fun z hz => ⟨hz,(hZ hz).2⟩)
    have hYe : Y ⊆ ⋃ n, Y ∩ Iic (w n) := fun y hy =>
      let ⟨n,hn⟩ := hc y
      mem_iUnion.mpr ⟨n,hy,hn ⟨hy,le_rfl⟩⟩
    have hcY := (countable_iUnion fun n => (hfin n).countable).mono hYe
    exact (aleph0_lt_aleph_one.not_ge (hY.symm.le.trans (mk_le_aleph0_iff.mpr hcY)))
  · have hAκ : ∃ n, κ ≤ #(A n) := by
      by_contra! h
      have hu : #P ≤ ℵ₀ * ⨆ i, #(A i) := by simpa [hA] using mk_iUnion_le_lift A
      have hh : #P ≤ κ := hu.trans ((mul_le_mul' le_rfl (ciSup_le' fun n => (h n).le)).trans_eq
        (aleph0_mul_eq hκ.aleph0_le))
      exact hp.not_ge hh
    obtain ⟨n,hn⟩ := hAκ
    obtain ⟨B,hB⟩ := le_mk_iff_exists_set.mp hn
    let Y : Set P := Subtype.val '' B
    have hY : #Y = κ := (mk_image_eq_of_injOn Subtype.val B Subtype.val_injective.injOn).trans hB
    obtain ⟨w,hw,hc⟩ := hsmall hY.le
    have hpick (m : ℕ) : ∃ y ∈ Y, y ∉ Iic (w m) := by
      by_contra! h
      exact (hs _).not_ge (hY.symm.le.trans (mk_le_mk_of_subset h))
    choose y hy hyw using hpick
    have hYi : range y ∈ I := ⟨countable_range _,fun p => by
      obtain ⟨m,hm⟩ := hc p
      refine ((finite_lt_nat m).image y).subset ?_
      rintro z ⟨⟨j,rfl⟩,hz⟩
      exact ⟨j,by exact lt_of_not_ge fun h => hyw j ((hm ⟨hy j,hz⟩).trans (hw h)),rfl⟩⟩
    have hf := horth n (range y) hYi
    have hfin : (range y).Finite := hf.subset fun z hz => ⟨by
      obtain ⟨j,rfl⟩ := hz; obtain ⟨b,_,he⟩ := hy j; rw [← he]; exact b.property,hz⟩
    have hchart : ∀ z ∈ range y, ∃ m, z ≤ w m := by
      rintro z ⟨j,rfl⟩
      exact let ⟨m,hm⟩ := hc (y j); ⟨m,hm ⟨hy j,le_rfl⟩⟩
    choose m hm using hchart
    obtain ⟨k,hk⟩ := (hfin.image (fun z : P => if hz : z ∈ range y then m z hz else 0)).bddAbove
    have hk' : m (y k) (mem_range_self k) ≤ k := hk ⟨y k,mem_range_self k,by simp⟩
    exact hyw k ((hm _ (mem_range_self k)).trans (hw hk'))

end Ditor
