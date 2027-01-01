module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Tactic.Group

/-! # Banakh–Protasov 6.10：ℵ₁ 群的 2n−1 薄集分割上界 -/
@[expose] public section
namespace ThinGroup
open Set SimpleGraph Cardinal
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]

def T_ball (A : Set G) (F : Finset G) (a : A) : Set A :=
  {b | b.1*a.1⁻¹ ∈ F}

def T_thin (n : ℕ) (A : Set G) : Prop :=
  ∀ F : Finset G, {a : A | (n : ℕ∞) < (T_ball A F a).encard}.Finite

omit [DecidableEq G] in
/-- 比值球与原定义的左平移球 Fa∩A 等势。 -/
theorem T_ball_card (A : Set G) (F : Finset G) (a : A) :
    (T_ball A F a).encard = (((fun g : G => g*a.1) '' (↑F : Set G)) ∩ A).encard := by
  have he : Subtype.val '' T_ball A F a = ((fun g : G => g*a.1) '' (↑F : Set G)) ∩ A := by
    ext y
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨⟨b.1*a.1⁻¹,hb,by group⟩,b.2⟩
    · rintro ⟨⟨g,hg,rfl⟩,hy⟩
      exact ⟨⟨g*a.1,hy⟩,by simpa [T_ball] using hg,rfl⟩
  rw [← he,Subtype.val_injective.encard_image]

/-- 有限平移集可要求含单位元；任意有限集加入单位元即可。 -/
theorem T_thin_unit {A : Set G} {n : ℕ} :
    T_thin n A ↔ ∀ F : Finset G, 1∈F → {a : A | (n : ℕ∞) < (T_ball A F a).encard}.Finite :=
  ⟨fun h F _ => h F,fun h F => (h (insert 1 F) (Finset.mem_insert_self _ _)).subset
    fun a ha => ha.trans_le (encard_le_encard (show T_ball A F a ⊆ T_ball A (insert 1 F) a from
      fun _ hb => Finset.mem_insert_of_mem hb))⟩

def T_graph (A : Set G) (F : Finset G) : SimpleGraph A where
  Adj a b := a ≠ b ∧ b.1*a.1⁻¹ ∈ F ∧ a.1*b.1⁻¹ ∈ F
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def T_comp (A : Set G) (F : Finset G) (a : A) : Set A :=
  {b | (T_graph A F).Reachable a b}

private theorem T_walk {A : Set G} {F : Finset G} {a b : A}
    (w : (T_graph A F).Walk a b) : b.1*a.1⁻¹ ∈ F^w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rename_i u v t
    rw [Walk.length_cons,pow_succ]
    exact Finset.mem_mul.mpr ⟨t.1*v.1⁻¹,ih,v.1*u.1⁻¹,h.2.1,by group⟩

/-- 若组件超过 n，必有 n+1 个顶点在 n 步平移球内。 -/
private theorem T_bad_le {A : Set G} {F : Finset G} (h₁ : 1∈F) (n : ℕ) (a : A) :
    (n : ℕ∞) < (T_comp A F a).encard → (n : ℕ∞) < (T_ball A (F^n) a).encard := by
  intro h
  by_cases hs : T_comp A F a ⊆ T_ball A (F^n) a
  · exact h.trans_le (encard_le_encard hs)
  · obtain ⟨b,hb,hb'⟩ := not_subset.mp hs
    obtain ⟨w,hw⟩ := hb.exists_isPath
    have hl : n < w.length := by
      by_contra! hle
      exact hb' (Finset.pow_subset_pow_right h₁ hle (T_walk w))
    let f : Fin (n+1) → A := fun i => w.getVert i
    have hf : Function.Injective f := fun i j hij =>
      Fin.ext (hw.getVert_injOn (show (i:ℕ) ≤ w.length from by omega)
        (show (j:ℕ) ≤ w.length from by omega) hij)
    have hm : range f ⊆ T_ball A (F^n) a := by
      rintro _ ⟨i,rfl⟩
      have hi := T_walk (w.take i)
      apply Finset.pow_subset_pow_right h₁ _ hi
      simp; omega
    have hc := encard_le_encard hm
    rw [← image_univ,hf.encard_image,encard_univ] at hc
    exact ENat.natCast_add_one_le_iff.mp (by simpa using hc)

private theorem T_comp_finite {A : Set G} {F : Finset G} (h₁ : 1∈F) {n : ℕ}
    (h : T_thin n A) (a : A) : (T_comp A F a).Finite := by
  by_cases hf : (n : ℕ∞) < (T_comp A F a).encard
  · apply (h (F^n)).subset
    intro b hb
    apply T_bad_le h₁
    have he : T_comp A F b = T_comp A F a := by
      ext c; exact ⟨fun h => hb.trans h,fun h => hb.symm.trans h⟩
    rwa [he]
  · exact finite_of_encard_le_coe (not_lt.mp hf)

omit [DecidableEq G] in
private theorem T_comp_mono {A : Set G} {F H : Finset G} (h : F ⊆ H) (a : A) :
    T_comp A F a ⊆ T_comp A H a := by
  intro b hb
  have hm : T_graph A F ≤ T_graph A H := fun _ _ he => ⟨he.1,h he.2.1,h he.2.2⟩
  exact Reachable.mono hm hb

/-- 有限集的组件饱和仍有限。 -/
private theorem T_sat_finite {A : Set G} {F : Finset G} (h₁ : 1∈F) {n : ℕ}
    (h : T_thin n A) {S : Set A} (hs : S.Finite) :
    (⋃ a∈S, T_comp A F a).Finite :=
  hs.biUnion fun a _ => T_comp_finite h₁ h a

/-- 可数伴随分划：每个等价类大小至多 n，且几乎每个固定平移对都被捕获。 -/
theorem T_companion {A : Set G} {n : ℕ} (hA : A.Countable) (hn : 0<n) (h : T_thin n A) :
    ∃ E : Setoid A, (∀ a, {b | E.r a b}.encard ≤ (n : ℕ∞)) ∧
      ∀ g : G, {a : A | ∃ b : A, b.1=g*a.1 ∧ ¬ E.r a b}.Finite := by
  classical
  let C := A ∪ Set.image2 (fun a b : G => a*b⁻¹) A A ∪ {1}
  have hC : C.Countable := (hA.union (hA.image2 hA _)).union (countable_singleton _)
  let : Countable C := hC.to_subtype
  let : Nonempty C := ⟨⟨1,Or.inr rfl⟩⟩
  obtain ⟨e',he'⟩ := exists_surjective_nat C
  let e (n : ℕ) := (e' n).1
  have he (x : G) (hx : x∈C) : ∃ k, e k=x := ⟨(he' ⟨x,hx⟩).choose,
    congrArg Subtype.val (he' ⟨x,hx⟩).choose_spec⟩
  let F (k : ℕ) := insert 1 (((Finset.range (k+1)).image e) ∪
    (Finset.range (k+1)).image (fun i => (e i)⁻¹))
  have hF (k) : 1∈F k := by simp [F]
  have hFm : Monotone F := by
    intro i j hij
    apply Finset.insert_subset_insert
    exact Finset.union_subset_union (Finset.image_mono e (Finset.range_mono (by omega)))
      (Finset.image_mono (fun i => (e i)⁻¹) (Finset.range_mono (by omega)))
  let S (k : ℕ) := {a : A | a.1 ∈ F k ∨ (n : ℕ∞) < (T_comp A (F k) a).encard}
  have hS (k) : (S k).Finite := by
    change (Subtype.val ⁻¹' (↑(F k) : Set G) ∪ {a : A | (n : ℕ∞) < (T_comp A (F k) a).encard}).Finite
    exact ((F k).finite_toSet.preimage Subtype.val_injective.injOn).union
      ((h (F k^n)).subset fun a ha => T_bad_le (hF k) n a ha)
  let D (k : ℕ) : Set A := Nat.rec ∅ (fun k d => ⋃ a∈d ∪ S k, T_comp A (F k) a) k
  have hD0 : D 0 = ∅ := rfl
  have hDs (k) : D k ∪ S k ⊆ D (k+1) := fun a ha =>
    mem_iUnion₂.mpr ⟨a,ha,Reachable.rfl⟩
  have hDm : Monotone D := monotone_nat_of_le_succ fun k => subset_union_left.trans (hDs k)
  have hDf (k) : (D k).Finite := by
    induction k with
    | zero => exact finite_empty
    | succ k ih => exact T_sat_finite (hF k) h (ih.union (hS k))
  have hsat (k) {a b : A} (ha : a ∈ D (k+1)) (hab : b ∈ T_comp A (F k) a) :
      b ∈ D (k+1) := by
    obtain ⟨c,hc,hca⟩ := mem_iUnion₂.mp ha
    exact mem_iUnion₂.mpr ⟨c,hc,hca.trans hab⟩
  have hcov (a : A) : ∃ k, a ∈ D (k+1) := by
    obtain ⟨k,hk⟩ := he a.1 (Or.inl (Or.inl a.2))
    exact ⟨k,hDs k (Or.inr (Or.inl (by simp [F,← hk]; exact Or.inr (Or.inl ⟨k,le_rfl,rfl⟩))))⟩
  let r (a : A) := Nat.find (hcov a)
  have hr (a : A) (k : ℕ) : r a ≤ k ↔ a∈D (k+1) := by
    exact ⟨fun hk => hDm (Nat.succ_le_succ hk) (Nat.find_spec (hcov a)),Nat.find_min' (hcov a)⟩
  have hsame {a b : A} {k : ℕ} (ha : r a=k+1) (hab : b∈T_comp A (F k) a) :
      r b = k+1 := by
    have h₁ : a ∈ D (k+2) := (hr a (k+1)).mp ha.le
    have h₂ : b ∈ D (k+2) := hsat (k+1) h₁ (T_comp_mono (hFm (Nat.le_succ k)) a hab)
    have h₃ : ¬b∈D (k+1) := fun hb => by
      have h' := (hr a k).mpr (hsat k hb hab.symm)
      omega
    have h₄ := (hr b (k+1)).mpr h₂
    have h₅ := mt (hr b k).mp h₃
    omega
  let E : Setoid A := ⟨fun a b => a=b ∨ ∃ k, r a=k+1 ∧ r b=k+1 ∧ b∈T_comp A (F k) a,
    ⟨fun _ => Or.inl rfl,by
      intro a b h
      rcases h with h | ⟨k,ha,hb,h⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨k,hb,ha,h.symm⟩,by
      intro a b c h₁ h₂
      rcases h₁ with rfl | ⟨k,ha,hb,h₁⟩
      · exact h₂
      rcases h₂ with rfl | ⟨j,hb',hc,h₂⟩
      · exact Or.inr ⟨k,ha,hb,h₁⟩
      have he : k=j := by omega
      subst j
      exact Or.inr ⟨k,ha,hc,h₁.trans h₂⟩⟩⟩
  refine ⟨E,fun a => ?_,fun g => ?_⟩
  · cases hk : r a with
    | zero =>
      have hsub : {b | E.r a b} ⊆ {a} := by
        intro b hb
        rcases hb with h | ⟨k,ha,_,_⟩
        · exact h.symm
        · omega
      exact (encard_le_encard hsub).trans (by simpa using (Nat.one_le_iff_ne_zero.mpr hn.ne'))
    | succ k =>
      have hsub : {b | E.r a b} ⊆ T_comp A (F k) a := by
        intro b hb
        rcases hb with rfl | ⟨j,ha,_,hab⟩
        · exact Reachable.rfl
        · have he : j=k := by omega
          simpa [he] using hab
      refine (encard_le_encard hsub).trans (not_lt.mp fun hgt => ?_)
      have ha : a∈S k := Or.inr hgt
      have hm := (hr a k).mpr (hDs k (Or.inr ha))
      omega
  · by_cases gp : g∉C
    · have hsub : {a : A | ∃ b : A, b.1=g*a.1 ∧ ¬ E.r a b} ⊆ ∅ := by
        rintro a ⟨b,hb,_⟩
        apply (gp (Or.inl (Or.inr ⟨b.1,b.2,a.1,a.2,by simp [hb]⟩))).elim
      exact finite_empty.subset hsub
    · have gp' : g∈C := not_not.mp gp
      obtain ⟨m,hm⟩ := he g gp'
      have hg : g∈F m := by simp [F,← hm]; exact Or.inr (Or.inl ⟨m,le_rfl,rfl⟩)
      have hgi : g⁻¹∈F m := by simp [F,← hm]; exact Or.inr (Or.inr ⟨m,le_rfl,rfl⟩)
      apply (hDf (m+1)).subset
      rintro a ⟨b,hb,hnr⟩
      by_contra ha
      have hm' : m < r a := not_le.mp (mt (hr a m).mp ha)
      obtain ⟨k,hk⟩ : ∃ k, r a=k+1 := ⟨r a-1,by omega⟩
      have hmk : m≤k := by omega
      by_cases hab : a=b
      · exact hnr (Or.inl hab)
      have hreach : b∈T_comp A (F k) a := Adj.reachable
        ⟨hab,hFm hmk (by simpa [hb] using hg),
          hFm hmk (by simpa [hb,mul_inv_rev] using hgi)⟩
      exact hnr (Or.inr ⟨k,hk,hsame hk hreach,hreach⟩)

/-- 有限约束在递增链的并中出现，就已出现于某一层。 -/
private theorem T_fin_bound {I V : Type*} [LinearOrder I] [Nonempty I]
    {D : I → Set V} (hd : Monotone D) (F : Finset V) (h : (↑F : Set V) ⊆ ⋃ i, D i) :
    ∃ i, (↑F : Set V) ⊆ D i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary I,by simp⟩
  | @insert a F ha ih =>
    obtain ⟨i,hi⟩ := ih (subset_trans (Finset.coe_subset.mpr (Finset.subset_insert _ _)) h)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h (show a∈(↑(insert a F) : Set V) by simp))
    refine ⟨max i j,?_⟩
    simpa only [Finset.coe_insert,insert_subset_iff] using
      ⟨hd (le_max_right i j) hj,hi.trans (hd (le_max_left i j))⟩

def T_bad (A : Set G) (n : ℕ) (F : Finset G) : Set G :=
  Subtype.val '' {a : A | (n : ℕ∞) < (T_ball A F a).encard}

structure T_closed (A : Set G) (n : ℕ) (S : Set G) : Prop where
  one_mem : 1∈S
  mul_mem : ∀ {a b}, a∈S → b∈S → a*b∈S
  inv_mem : ∀ {a}, a∈S → a⁻¹∈S
  bad_mem : ∀ F : Finset G, (↑F : Set G) ⊆ S → T_bad A n F ⊆ S

def T_step (A : Set G) (n : ℕ) (S : Set G) : Set G :=
  S ∪ {1} ∪ (Inv.inv '' S) ∪ Set.image2 (· * ·) S S ∪
    ⋃ F : Finset G, ⋃ (_ : (↑F : Set G) ⊆ S), T_bad A n F

omit [DecidableEq G] in
private theorem T_step_count {A : Set G} {n : ℕ} (h : T_thin n A) {S : Set G}
    (hs : S.Countable) : (T_step A n S).Countable := by
  have hF : {F : Finset G | (↑F : Set G) ⊆ S}.Countable := by
    apply ((countable_ofPred_finite_subset hs).preimage
      (f := fun F : Finset G => (↑F : Set G)) Finset.coe_injective).mono
    intro F hF
    exact ⟨F.finite_toSet,hF⟩
  exact (((hs.union (countable_singleton 1)).union (hs.image _)).union (hs.image2 hs _)).union
    (hF.biUnion fun F _ => ((h F).image Subtype.val).countable)

def T_level (A : Set G) (n : ℕ) (S : Set G) : ℕ → Set G
  | 0 => S
  | k+1 => T_step A n (T_level A n S k)

def T_hull (A : Set G) (n : ℕ) (S : Set G) : Set G := ⋃ k, T_level A n S k

omit [DecidableEq G] in
private theorem T_hull_sub (A : Set G) (n : ℕ) (S : Set G) : S ⊆ T_hull A n S :=
  subset_iUnion (T_level A n S) 0

omit [DecidableEq G] in
private theorem T_hull_closed (A : Set G) (n : ℕ) (S : Set G) : T_closed A n (T_hull A n S) := by
  have hm : Monotone (T_level A n S) := monotone_nat_of_le_succ fun k a ha =>
    Or.inl (Or.inl (Or.inl (Or.inl ha)))
  refine ⟨mem_iUnion.mpr ⟨1,by simp [T_level,T_step]⟩,?_,?_,?_⟩
  · intro a b ha hb
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    exact mem_iUnion.mpr ⟨max i j+1,Or.inl (Or.inr ⟨a,hm (le_max_left i j) hi,b,hm (le_max_right i j) hj,rfl⟩)⟩
  · intro a ha
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨i+1,Or.inl (Or.inl (Or.inr ⟨a,hi,rfl⟩))⟩
  · intro F hF x hx
    obtain ⟨k,hk⟩ := T_fin_bound hm F hF
    exact mem_iUnion.mpr ⟨k+1,Or.inr (mem_iUnion₂.mpr ⟨F,hk,hx⟩)⟩

omit [DecidableEq G] in
private theorem T_hull_min {A : Set G} {n : ℕ} {S K : Set G} (hK : T_closed A n K) (h : S ⊆ K) :
    T_hull A n S ⊆ K := by
  apply iUnion_subset
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    intro x hx
    simp only [T_level,T_step,mem_union,mem_singleton_iff,mem_image,mem_image2,mem_iUnion] at hx
    rcases hx with (((ha | rfl) | ⟨a,ha,rfl⟩) | ⟨a,ha,b,hb,rfl⟩) | ⟨F,hF,hx⟩
    · exact ih ha
    · exact hK.one_mem
    · exact hK.inv_mem (ih ha)
    · exact hK.mul_mem (ih ha) (ih hb)
    · exact hK.bad_mem F (hF.trans ih) hx

omit [DecidableEq G] in
private theorem T_hull_count {A : Set G} {n : ℕ} (h : T_thin n A) {S : Set G}
    (hs : S.Countable) : (T_hull A n S).Countable :=
  countable_iUnion fun k => by
    induction k with
    | zero => exact hs
    | succ k ih => exact T_step_count h ih

/-- 例外封闭子群的外部陪集至多有 n 个 A 点。 -/
private theorem T_orbit_bound {A : Set G} {n : ℕ} {K : Set G}
    (hK : T_closed A n K) (a : A) (ha : a.1 ∉ K) :
    {b : A | b.1*a.1⁻¹∈K}.encard ≤ (n : ℕ∞) := by
  classical
  by_contra! h
  obtain ⟨B,hB,hc⟩ := exists_subset_encard_eq (ENat.natCast_add_one_le_iff.mpr h)
  have hfin : B.Finite := finite_of_encard_le_coe (k := n+1) (by rw [hc]; simp)
  let F := hfin.toFinset.image (fun b : A => b.1*a.1⁻¹)
  have hF : (↑F : Set G) ⊆ K := by
    rintro x hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    exact hB (hfin.mem_toFinset.mp hb)
  apply ha (hK.bad_mem F hF ?_)
  refine ⟨a,?_,rfl⟩
  apply ENat.natCast_add_one_le_iff.mp
  rw [← hc]
  apply encard_le_encard
  intro b hb
  exact Finset.mem_image.mpr ⟨b,hfin.mem_toFinset.mpr hb,rfl⟩

omit [DecidableEq G] in
private theorem T_thin_mono {A B : Set G} {n : ℕ} (h : T_thin n A) (hBA : B⊆A) :
    T_thin n B := by
  intro F
  let f (b : B) : A := ⟨b.1,hBA b.2⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun x : A => x.1) h)
  apply (Finite.preimage hf.injOn (h F)).subset
  intro b hb
  exact hb.trans_le (encard_le_encard_of_injOn (f := f) (fun x hx => hx) hf.injOn)

private theorem T_greedy {V : Type*} {q : ℕ} {R : V → V → Prop} (hw : WellFounded R)
    (B : V → Set V) (hB : ∀ x, (B x).encard < (q : ℕ∞)) :
    ∃ c : V → Fin q, ∀ a b, R b a → b∈B a → c a≠c b := by
  classical
  have pick (a : V) (f : ∀ b, R b a → Fin q) :
      ∃ k : Fin q, ∀ b (hb : R b a), b∈B a → k≠f b hb := by
    let S : Set {b // R b a} := Subtype.val ⁻¹' B a
    let C := (fun b : {b // R b a} => f b.1 b.2) '' S
    have hC : C.encard < (q : ℕ∞) :=
      (encard_image_le _ _).trans_lt ((encard_preimage_val_le_encard_right {b | R b a} (B a)).trans_lt (hB a))
    have hn : C ≠ Set.univ := fun e => by simp [e] at hC
    obtain ⟨k,hk⟩ := nonempty_compl.mpr hn
    exact ⟨k,fun b hb hc he => hk ⟨⟨b,hb⟩,hc,he.symm⟩⟩
  let c := hw.fix fun a f => (pick a f).choose
  refine ⟨c,fun a b h hb => ?_⟩
  rw [show c a = (pick a (fun b _ => c b)).choose from hw.fix_eq _ _]
  exact (pick a (fun b _ => c b)).choose_spec b h hb

omit [DecidableEq G] in
/-- 对任意有可数初段的良序指标，实现例外封闭过滤和贪心染色。 -/
theorem T_partition_index {I : Type*} [LinearOrder I] [WellFoundedLT I]
    (hI : ∀ i : I, (Iic i).Countable) (e : G ↪ I)
    {A : Set G} {n : ℕ} (hn : 0<n) (h : T_thin n A) :
    ∃ c : A → Fin (2*n-1), ∀ g : G, g≠1 →
      {a : A | ∃ b : A, b.1=g*a.1 ∧ c a=c b}.Finite := by
  classical
  let K (i : I) := T_hull A n (e ⁻¹' Iic i)
  have hK (i) : T_closed A n (K i) := T_hull_closed _ _ _
  have hKm : Monotone K := fun i j hij => T_hull_min (hK j)
    (fun x hx => T_hull_sub _ _ _ (hx.trans hij))
  have hKc (i) : (K i).Countable := T_hull_count h ((hI i).preimage e.injective)
  have hcov (x : G) : {i | x∈K i}.Nonempty := ⟨e x,T_hull_sub _ _ _ (show x∈e ⁻¹' Iic (e x) from le_rfl)⟩
  let r (x : G) := WellFoundedLT.min {i | x∈K i} (hcov x)
  have hrmem (x : G) : x∈K (r x) := (wellFounded_lt (α:=I)).min_mem {i : I | x∈K i} (hcov x)
  have hr (x : G) (i : I) : r x ≤ i ↔ x∈K i :=
    ⟨fun hx => hKm hx (hrmem x),fun hx => WellFoundedLT.min_le (s := {j : I | x∈K j}) hx⟩
  let A' (i : I) := A ∩ K i
  choose E hE hEg using fun i => T_companion ((hKc i).mono inter_subset_right) hn
    (T_thin_mono h (inter_subset_left : A' i ⊆ A))
  let C (a : A) : Set A :=
    (fun b : A' (r a.1) => (⟨b.1,b.2.1⟩ : A)) ''
    {b | (E (r a.1)).r ⟨a.1,a.2,(hr _ _).mp le_rfl⟩ b}
  have hCa (a : A) : a∈C a := ⟨⟨a.1,a.2,(hr _ _).mp le_rfl⟩,(E _).refl _,rfl⟩
  have hCc (a : A) : (C a).encard ≤ (n : ℕ∞) := (encard_image_le _ _).trans (hE _ _)
  let O (a : A) : Set A := {b | b=a ∨ ∃ i<r a.1, b.1*a.1⁻¹∈K i}
  have hOa (a : A) : a∈O a := Or.inl rfl
  have hOc (a : A) : (O a).encard ≤ (n : ℕ∞) := by
    by_cases hi : Nonempty (Iio (r a.1))
    · let J := Iio (r a.1)
      have hO : ∀ b∈O a, b.1*a.1⁻¹ ∈ ⋃ j : J, K j.1 := by
        intro b hb
        rcases hb with rfl | ⟨i,hi,hb⟩
        · exact mem_iUnion.mpr ⟨Classical.choice hi,by simpa using (hK (Classical.choice hi).1).one_mem⟩
        · exact mem_iUnion.mpr ⟨⟨i,hi⟩,hb⟩
      by_contra! hgt
      obtain ⟨B,hBA,hBc⟩ := exists_subset_encard_eq (ENat.natCast_add_one_le_iff.mpr hgt)
      have hf : B.Finite := finite_of_encard_le_coe (k := n+1) (by rw [hBc]; simp)
      let F := hf.toFinset.image fun b : A => b.1*a.1⁻¹
      have hF : (↑F : Set G) ⊆ ⋃ j : J, K j.1 := by
        intro x hx
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
        exact hO b (hBA (hf.mem_toFinset.mp hb))
      obtain ⟨j,hj⟩ := @T_fin_bound J G _ hi _ (fun i j hij => hKm hij) F hF
      have hsub : B ⊆ {b : A | b.1*a.1⁻¹ ∈ K j.1} :=
        fun b hb => hj (Finset.mem_image.mpr ⟨b,hf.mem_toFinset.mpr hb,rfl⟩)
      have hh := (encard_le_encard hsub).trans (T_orbit_bound (hK j.1) a (mt (hr _ _).mpr (not_le.mpr j.2)))
      rw [hBc] at hh
      exact (not_lt_of_ge hh) (ENat.natCast_add_one_le_iff.mp le_rfl)
    · have hsub : O a ⊆ {a} := by
        intro b hb
        rcases hb with hb | ⟨i,h,_⟩
        · exact hb
        · exact (hi ⟨⟨i,h⟩⟩).elim
      exact (encard_le_encard hsub).trans (by simpa using Nat.one_le_iff_ne_zero.mpr hn.ne')
  let B (a : A) := (C a \ {a}) ∪ (O a \ {a})
  have hB (a : A) : (B a).encard < ((2*n-1 : ℕ) : ℕ∞) := by
    have hc := encard_sdiff_singleton_add_one (hCa a)
    have ho := encard_sdiff_singleton_add_one (hOa a)
    have hc' : (C a \ {a}).encard ≤ ((n-1:ℕ):ℕ∞) := by
      rw [ENat.natCast_sub]
      exact ENat.le_sub_of_add_le_right (by simp) ((hc.le).trans (hCc a))
    have ho' : (O a \ {a}).encard ≤ ((n-1:ℕ):ℕ∞) := by
      rw [ENat.natCast_sub]
      exact ENat.le_sub_of_add_le_right (by simp) ((ho.le).trans (hOc a))
    exact (encard_union_le _ _).trans_lt ((add_le_add hc' ho').trans_lt (by exact_mod_cast (by omega : (n-1)+(n-1) < 2*n-1)))
  let R (a b : A) := Prod.Lex (· < ·) (· < ·) (r a.1,e a.1) (r b.1,e b.1)
  have hw : WellFounded R := InvImage.wf _ (wellFounded_lt.prod_lex wellFounded_lt)
  obtain ⟨c,hc⟩ := T_greedy hw B hB
  have hcolor {a b : A} (hab : a ≠ b) (hrab : r a.1 ≤ r b.1) (hmem : a∈B b)
      (hsym : r a.1 = r b.1 → b∈B a) : c a≠c b := by
    rcases lt_or_eq_of_le hrab with hl | he
    · exact (hc b a (Prod.Lex.left _ _ hl) hmem).symm
    have hne : e a.1 ≠ e b.1 := fun h => hab (Subtype.ext (e.injective h))
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hc b a (by simp [R,he]; exact Prod.Lex.right _ h) hmem).symm
    · exact hc a b (by simp [R,he]; exact Prod.Lex.right _ h) (hsym he)
  refine ⟨c,fun g hg => ?_⟩
  let i := r g
  have hgi : g∈K i := (hr _ _).mp le_rfl
  have hexc := (hEg i g).image (fun a : A' i => (⟨a.1,a.2.1⟩ : A))
  apply hexc.subset
  rintro a ⟨b,hb,hcol⟩
  have hab : a≠b := fun e => hg (by have he := congrArg Subtype.val e; rw [hb] at he; exact (mul_right_cancel (show g*a.1=1*a.1 by simpa using he.symm)))
  have hl (j : I) (hj : i ≤ j) : (r a.1 ≤ j ↔ r b.1 ≤ j) := by
    rw [hr,hr]
    constructor
    · intro ha; rw [hb]; exact (hK j).mul_mem (hKm hj hgi) ha
    · intro hb'
      have he : a.1=g⁻¹*b.1 := by rw [hb]; group
      rw [he]
      exact (hK j).mul_mem ((hK j).inv_mem (hKm hj hgi)) hb'
  by_cases hia : i < r a.1
  · have hbr : r b.1 = r a.1 := by
      have h₁ := (hl _ hia.le).mp (le_refl _)
      have h₂ : ¬r b.1 ≤ i := mt (hl _ le_rfl).mpr (not_le.mpr hia)
      exact le_antisymm h₁ ((hl _ (le_of_lt (not_le.mp h₂))).mpr le_rfl)
    have hOab : a∈O b := Or.inr ⟨i,by simpa [hbr] using hia,by
      rw [hb]; simpa [mul_inv_rev] using (hK i).inv_mem hgi⟩
    have hOba : b∈O a := Or.inr ⟨i,hia,by simpa [hb] using hgi⟩
    exact False.elim ((hcolor hab hbr.ge (Or.inr ⟨hOab,hab⟩) (fun _ => Or.inr ⟨hOba,hab.symm⟩)) hcol)
  · have ha : a.1∈K i := (hr _ _).mp (not_lt.mp hia)
    have hb' : b.1∈K i := (hr _ _).mp ((hl _ le_rfl).mp (not_lt.mp hia))
    let a' : A' i := ⟨a.1,a.2,ha⟩
    let b' : A' i := ⟨b.1,b.2,hb'⟩
    refine ⟨a',⟨b',hb,?_⟩,rfl⟩
    intro hrel
    have hi' : max (r a.1) (r b.1) = i := by
      have h₁ := (hr _ _).mpr ha
      have h₂ := (hr _ _).mpr hb'
      apply le_antisymm (max_le h₁ h₂)
      apply (hr g _).mpr
      have h₃ := (hK (max (r a.1) (r b.1))).mul_mem ((hr b.1 _).mp (le_max_right _ _))
        ((hK _).inv_mem ((hr a.1 _).mp (le_max_left _ _)))
      simpa [hb] using h₃
    have aux {j : I} {x y : A} (hx : x.1∈K j) (hy : y.1∈K j) (hry : r y.1=j)
        (hh : (E j).r ⟨y.1,y.2,hy⟩ ⟨x.1,x.2,hx⟩) : x∈C y := by
      subst j
      exact ⟨⟨x.1,x.2,hx⟩,hh,rfl⟩
    rcases le_total (r a.1) (r b.1) with hle | hle
    · have hry : r b.1=i := by rwa [max_eq_right hle] at hi'
      exact (hcolor hab hle (Or.inl ⟨aux ha hb' hry ((E i).symm hrel),hab⟩)
        (fun h => Or.inl ⟨aux hb' ha (h.trans hry) hrel,hab.symm⟩)) hcol
    · have hry : r a.1=i := by rwa [max_eq_left hle] at hi'
      exact (hcolor hab.symm hle (Or.inl ⟨aux hb' ha hry hrel,hab.symm⟩)
        (fun h => Or.inl ⟨aux ha hb' (h.trans hry) ((E i).symm hrel),hab⟩)) hcol.symm

omit [DecidableEq G] in
theorem T_color_thin {A : Set G} {q : ℕ} (c : A → Fin q)
    (hc : ∀ g : G, g≠1 → {a : A | ∃ b : A, b.1=g*a.1 ∧ c a=c b}.Finite) (k : Fin q) :
    T_thin 1 {x : G | ∃ h : x∈A, c ⟨x,h⟩=k} := by
  classical
  let B := {x : G | ∃ h : x∈A, c ⟨x,h⟩=k}
  let f (x : B) : A := ⟨x.1,x.2.choose⟩
  have hf : Function.Injective f := fun x y h => Subtype.ext (congrArg (fun z : A => z.1) h)
  have hfk (x : B) : c (f x)=k := x.2.choose_spec
  intro F
  let U (g : G) : Set B := f ⁻¹' {a : A | ∃ b : A, b.1=g*a.1 ∧ c a=c b}
  apply ((F.erase 1).finite_toSet.biUnion (fun g hg => (hc g (Finset.mem_erase.mp hg).1).preimage hf.injOn)).subset
  intro a ha
  have hb : ∃ b∈T_ball B F a, b≠a := by
    by_contra! h
    exact (not_lt_of_ge ((encard_le_encard (show T_ball B F a ⊆ {a} from h)).trans_eq (encard_singleton a))) ha
  obtain ⟨b,hb,hne⟩ := hb
  let g := b.1*a.1⁻¹
  have hg : g≠1 := fun e => hne (Subtype.ext (by simpa using (mul_inv_eq_one.mp e)))
  exact mem_iUnion₂.mpr ⟨g,Finset.mem_erase.mpr ⟨hg,hb⟩,f b,by dsimp [f,g]; group,(hfk a).trans (hfk b).symm⟩

omit [DecidableEq G] in
/-- 原稿的 ZFC 上界：基数不超过 ℵ₁ 的群中，每个 n-薄集分成至多 2n−1 个薄集。 -/
theorem T_aleph_one (hG : #G ≤ ℵ₁) {A : Set G} {n : ℕ} (hn : 0<n) (h : T_thin n A) :
    ∃ P : Fin (2*n-1) → Set G, (∀ k, T_thin 1 (P k)) ∧
      (∀ k l, k≠l → Disjoint (P k) (P l)) ∧ ⋃ k, P k = A := by
  classical
  let I := (Cardinal.ord ℵ₁).ToType
  have hcard : #I = ℵ₁ := Cardinal.mk_ord_toType _
  obtain ⟨e⟩ := (Cardinal.le_def G I).mp (hG.trans hcard.ge)
  have hI (i : I) : (Iic i).Countable := by
    have ht : #(Iio i) < #I := Cardinal.mk_Iio_lt i (by rw [hcard,Ordinal.type_toType])
    have hc : (Iio i).Countable :=
      (Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp (ht.trans_eq hcard))).to_set
    exact (hc.union (countable_singleton i)).mono fun x hx => by
      have hx' : x ≤ i := hx
      rcases lt_or_eq_of_le hx' with h | h
      · exact Or.inl h
      · exact Or.inr h
  obtain ⟨c,hc⟩ := T_partition_index hI e hn h
  let P (k : Fin (2*n-1)) := {x : G | ∃ hx : x∈A, c ⟨x,hx⟩=k}
  refine ⟨P,T_color_thin c hc,fun k l hne => ?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro x ⟨hx,hk⟩ ⟨_,hl⟩
    exact hne (hk.symm.trans hl)
  · ext x
    simp only [P,mem_iUnion,mem_ofPred_eq]
    exact ⟨fun ⟨_,hx,_⟩ => hx,fun hx => ⟨c ⟨x,hx⟩,hx,rfl⟩⟩

end ThinGroup
