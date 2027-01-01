import KiharaNgCompose

/-!
整题补齐（原文 PaperProof.md §1 与 Problem 7）：ED 理想的定义与两询问归约、
正限制上的 Problem 7、二询问最优性（tallness ⇒ 一询问 Katětov 不可能，
ℛ 用无限 Ramsey、ED 用行选择子），以及任意游戏归约到 ED 的两询问模拟
（用于 ED < 𝒮 的严格性）。已有文件只做了 ℛ ≤° 𝒮 与 𝒮 ≰° Fin。
-/
namespace KiharaNg
open Set
open Classical
universe u v

/-- ED：竖直截面大小在有限多行之外被固定有限数界住。
以「某行含 k+1 个点」表述界 k，避免基数簿记。 -/
def EDSmall (A : Set (ℕ × ℕ)) : Prop :=
  ∃ k, {i | ∃ F : Finset ℕ, F.card = k + 1 ∧ ∀ j ∈ F, (i, j) ∈ A}.Finite

theorem edSmall_mono {A B : Set (ℕ × ℕ)} (h : A ⊆ B) (hB : EDSmall B) :
    EDSmall A := by
  obtain ⟨k, hk⟩ := hB
  exact ⟨k, hk.subset fun _ ⟨F, hF, hFA⟩ => ⟨F, hF, fun j hj => h (hFA j hj)⟩⟩

theorem edSmall_union {A B : Set (ℕ × ℕ)} (hA : EDSmall A) (hB : EDSmall B) :
    EDSmall (A ∪ B) := by
  obtain ⟨k, hk⟩ := hA
  obtain ⟨l, hl⟩ := hB
  refine ⟨k + l, (hk.union hl).subset ?_⟩
  rintro i ⟨F, hF, hFAB⟩
  by_contra hi
  simp only [mem_union, not_or] at hi
  -- F 分成 A 部分与 B 部分，两边都 ≤ 界则 |F| ≤ k+l，矛盾
  have hcard : F.card ≤ k + l := by
    have hsplit : F ⊆ F.filter (fun j => (i, j) ∈ A) ∪ F.filter (fun j => (i, j) ∈ B) := by
      intro j hj
      rcases hFAB j hj with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h⟩)
    refine (Finset.card_le_card hsplit).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (F.filter (fun j => (i, j) ∈ A)).card ≤ k := by
      by_contra hc
      push_neg at hc
      obtain ⟨F', hF', hcard'⟩ :=
        Finset.exists_subset_card_eq (s := F.filter (fun j => (i, j) ∈ A)) (n := k + 1) (by omega)
      exact hi.1 ⟨F', hcard', fun j hj => (Finset.mem_filter.mp (hF' hj)).2⟩
    have h2 : (F.filter (fun j => (i, j) ∈ B)).card ≤ l := by
      by_contra hc
      push_neg at hc
      obtain ⟨F', hF', hcard'⟩ :=
        Finset.exists_subset_card_eq (s := F.filter (fun j => (i, j) ∈ B)) (n := l + 1) (by omega)
      exact hi.2 ⟨F', hcard', fun j hj => (Finset.mem_filter.mp (hF' hj)).2⟩
    omega
  omega

noncomputable def edIdeal : IdealOn (ℕ × ℕ) where
  small := EDSmall
  finite := by
    intro A hA
    refine ⟨0, ?_⟩
    apply (hA.image Prod.fst).subset
    rintro i ⟨F, hF, hFA⟩
    obtain ⟨j, hj⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨(i, j), hFA j hj, rfl⟩
  mono := edSmall_mono
  union := edSmall_union
  proper := by
    rintro ⟨k, hk⟩
    have : {i | ∃ F : Finset ℕ, F.card = k + 1 ∧ ∀ j ∈ F, (i, j) ∈ (univ : Set (ℕ × ℕ))}
        = univ := by
      ext i
      exact ⟨fun _ => mem_univ i, fun _ =>
        ⟨Finset.range (k + 1), by simp, fun j _ => mem_univ _⟩⟩
    rw [this] at hk
    exact Set.infinite_univ hk

/-- ED-small 集只有有限多行截面无限（原文 §1 的关键观察）。 -/
theorem ed_rowSmall {A : Set (ℕ × ℕ)} (hA : EDSmall A) : RowSmall A := by
  obtain ⟨k, hk⟩ := hA
  apply hk.subset
  intro i hi
  have hinf : (RowSection A i).Infinite := hi
  obtain ⟨F, hF, hcard⟩ := hinf.exists_subset_card_eq (k + 1)
  exact ⟨F, hcard, fun j hj => hF (by exact hj)⟩

/-- 两询问：ED 归约到任意可数无穷基上含 Fin 的真理想 I
（I 的理想公理已含 Fin ⊆ I）。h(i,j) = (i,j)，第一问给截面有限的行，
第二问在行内避开 A 的有限截面。 -/
theorem ed_below_countable_ideal {β : Type v} (J : IdealOn β) (e : β ≃ ℕ) :
    GameReduce edIdeal J := by
  classical
  let code : PrefixCode β (ℕ × ℕ) := {
    stop := {s | s.length = 2}
    out := fun s => match s with | [a, b] => (e a, e b) | _ => (0, 0)
    antichain := by
      intro s hs t ht hp
      exact hp.eq_of_length (hs.trans ht.symm) }
  refine ⟨code, ?_⟩
  intro A hA
  have hs := ed_rowSmall hA
  let Good : Set β := {a | (RowSection Aᶜ (e a)).Finite}
  have goodBig : Big J Good := J.finite (by
    have hh : Goodᶜ = e ⁻¹' {i | ¬ (RowSection Aᶜ i).Finite} := rfl
    rw [hh]
    exact hs.preimage e.injective.injOn)
  let Next : β → Set β := fun a => {b | (e a, e b) ∈ A}
  have nextBig (a : β) (ha : a ∈ Good) : Big J (Next a) := J.finite (by
    have hh : (Next a)ᶜ = e ⁻¹' RowSection Aᶜ (e a) := rfl
    rw [hh]
    exact ha.preimage e.injective.injOn)
  let p : List β → Set β := fun s => match s with
    | [] => Good
    | [a] => if a ∈ Good then Next a else univ
    | _ => univ
  have hp : ∀ s, Big J (p s) := by
    intro s
    obtain _ | ⟨a, _ | ⟨b, s⟩⟩ := s
    · exact goodBig
    · by_cases ha : a ∈ Good
      · simpa [p, ha] using nextBig a ha
      · simpa [p, ha] using big_univ J
    · exact big_univ J
  refine ⟨policyTree J p hp, ?_⟩
  intro x hx
  have h0 := branch_policy hx 0
  have hxgood : x 0 ∈ Good := by simpa [p] using h0
  have h1 := branch_policy hx 1
  have hxnext : x 1 ∈ Next (x 0) := by
    rw [show pref x 1 = [x 0] by simp [prefix_succ]] at h1
    simpa [p, hxgood] using h1
  refine ⟨2, by simp [code], ?_⟩
  have hp2 : pref x 2 = [x 0, x 1] := by
    rw [show 2 = 1 + 1 by decide, prefix_succ, prefix_succ]; simp
  simpa [code, hp2, Next] using hxnext

theorem ed_below_finite : GameReduce edIdeal finiteIdeal :=
  ed_below_countable_ideal finiteIdeal (Equiv.refl ℕ)

theorem finite_below_ed : GameReduce finiteIdeal edIdeal :=
  katetov_game ⟨Prod.fst, by
    intro A hA
    refine ⟨0, ?_⟩
    apply hA.subset
    rintro i ⟨F, hF, hFA⟩
    obtain ⟨j, hj⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
    exact hFA j hj⟩

theorem ed_below_solecki : GameReduce edIdeal soleckiIdeal :=
  ed_below_countable_ideal soleckiIdeal omegaCode

/-- 理想在正集上的限制 I ↾ X。 -/
def restrictIdeal {β : Type v} (I : IdealOn β) (X : Set β) (hX : ¬ I.small X) :
    IdealOn X where
  small := fun A => I.small (Subtype.val '' A)
  finite := fun h => I.finite (h.image _)
  mono := fun h hB => I.mono (Set.image_mono h) hB
  union := by
    intro A B hA hB
    rw [image_union]
    exact I.union hA hB
  proper := by
    intro h
    apply hX
    have : Subtype.val '' (univ : Set X) = X := by
      ext b
      constructor
      · rintro ⟨⟨b, hb⟩, -, rfl⟩; exact hb
      · intro hb; exact ⟨⟨b, hb⟩, mem_univ _, rfl⟩
    rwa [this] at h

/-- Problem 7（ED 版）：任意正限制上 ED 仍两询问归约。
正集 X 无穷，故 X ≃ ℕ，套用 ed_below_countable_ideal。 -/
theorem ed_below_restrict {β : Type v} (I : IdealOn β) (e : β ≃ ℕ)
    (X : Set β) (hX : ¬ I.small X) :
    GameReduce edIdeal (restrictIdeal I X hX) := by
  classical
  have hinf : X.Infinite := by
    intro hfin
    exact hX (I.finite hfin)
  let emb1 : X ↪ ℕ := ⟨fun x => e x.1, fun a b h => Subtype.ext (e.injective h)⟩
  let emb2 : ℕ ↪ X := hinf.natEmbedding X
  let eX : X ≃ ℕ := Classical.choice (Function.Embedding.antisymm emb1 emb2)
  exact ed_below_countable_ideal (restrictIdeal I X hX) eX

/-- 同样 ℛ 在任意正限制上两询问归约。 -/
theorem random_below_restrict {β : Type v} (I : IdealOn β) (e : β ≃ ℕ)
    (X : Set β) (hX : ¬ I.small X) (G : SimpleGraph ℕ) (hG : Rado G) :
    GameReduce (randomIdeal G hG) (restrictIdeal I X hX) := by
  classical
  have hinf : X.Infinite := fun hfin => hX (I.finite hfin)
  let emb1 : X ↪ ℕ := ⟨fun x => e x.1, fun a b h => Subtype.ext (e.injective h)⟩
  let emb2 : ℕ ↪ X := hinf.natEmbedding X
  let eX : X ≃ ℕ := Classical.choice (Function.Embedding.antisymm emb1 emb2)
  exact random_below_countable_ideal (restrictIdeal I X hX) eX G hG

/-! ## Tallness 与一询问最优性 -/

/-- ED 是 tall 的：无穷集或有无穷截面（单行），或有跨行选择子（截面 ≤ 1）。 -/
theorem ed_tall {S : Set (ℕ × ℕ)} (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ EDSmall T := by
  classical
  by_cases hrow : ∃ i, (RowSection S i).Infinite
  · obtain ⟨i, hi⟩ := hrow
    refine ⟨{p ∈ S | p.1 = i}, fun p hp => hp.1, ?_, ?_⟩
    · apply Set.Infinite.mono (s := Prod.mk i '' RowSection S i)
      · rintro _ ⟨j, hj, rfl⟩
        exact ⟨hj, rfl⟩
      · exact hi.image (fun a _ b _ h => by simpa using congrArg Prod.snd h)
    · refine ⟨0, ?_⟩
      apply (Set.finite_singleton i).subset
      rintro k ⟨F, hF, hFA⟩
      obtain ⟨j, hj⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
      exact (hFA j hj).2
  · push_neg at hrow
    -- 每行截面有限；投影必无穷，否则 S 是有限并
    have hproj : (Prod.fst '' S).Infinite := by
      intro hfin
      apply hS
      have hsub : S ⊆ ⋃ i ∈ Prod.fst '' S, {i} ×ˢ RowSection S i := by
        rintro ⟨i, j⟩ hij
        exact mem_biUnion ⟨⟨i, j⟩, hij, rfl⟩ ⟨rfl, hij⟩
      apply Set.Finite.subset _ hsub
      apply hfin.biUnion
      intro i _
      exact (Set.finite_singleton i).prod (hrow i)
    -- 选择子：每行取最小元
    let T : Set (ℕ × ℕ) :=
      {p ∈ S | ∀ j, (p.1, j) ∈ S → p.2 ≤ j}
    refine ⟨T, fun p hp => hp.1, ?_, ?_⟩
    · -- 投影 T = 投影 S（每行最小元存在），故 T 无穷
      have hprojT : Prod.fst '' T = Prod.fst '' S := by
        apply Subset.antisymm (Set.image_mono (s := T) (t := S) (fun p hp => hp.1))
        rintro i ⟨⟨i', j⟩, hij, rfl⟩
        have hne : (RowSection S i').Nonempty := ⟨j, hij⟩
        refine ⟨(i', Nat.find hne), ⟨Nat.find_spec hne, fun j hj => Nat.find_min' hne hj⟩, rfl⟩
      intro hfin
      exact hproj (hprojT ▸ hfin.image _)
    · refine ⟨1, ?_⟩
      have : {i | ∃ F : Finset ℕ, F.card = 1 + 1 ∧ ∀ j ∈ F, (i, j) ∈ T} = ∅ := by
        ext i
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨F, hF, hFA⟩
        obtain ⟨a, ha, b, hb, hab⟩ := (Finset.one_lt_card (s := F)).mp (by omega)
        have h1 := hFA a ha
        have h2 := hFA b hb
        exact hab (le_antisymm (h1.2 b h2.1) (h2.2 a h1.1))
      rw [this]
      exact Set.finite_empty

/- 无限 Ramsey（二元染色）：无穷集含无穷齐性子集。
递减无穷集列 + 最小元 + 颜色鸽笼，按原文路线。 -/
section Ramsey
variable (G : SimpleGraph ℕ) {S : Set ℕ} (hS : S.Infinite)

private noncomputable def ramNext (st : {T : Set ℕ // T.Infinite ∧ T ⊆ S}) :
    {T : Set ℕ // T.Infinite ∧ T ⊆ S} :=
  let a := Nat.find st.2.1.nonempty
  if h : (st.1 ∩ {y | G.Adj a y}).Infinite then
    ⟨(st.1 ∩ {y | G.Adj a y}) \ {a}, h.sdiff (Set.finite_singleton a),
      (diff_subset.trans inter_subset_left).trans st.2.2⟩
  else
    ⟨(st.1 \ {y | G.Adj a y}) \ {a}, by
      have hinf : (st.1 \ {y | G.Adj a y}).Infinite := by
        intro hfin
        apply st.2.1
        apply (hfin.union (Set.not_infinite.mp h)).subset
        intro x hx
        by_cases hx' : G.Adj a x
        · exact Or.inr ⟨hx, hx'⟩
        · exact Or.inl ⟨hx, hx'⟩
      exact hinf.sdiff (Set.finite_singleton a),
      (diff_subset.trans diff_subset).trans st.2.2⟩

private noncomputable def ramSeq : ℕ → {T : Set ℕ // T.Infinite ∧ T ⊆ S} :=
  Nat.rec ⟨S, hS, Subset.rfl⟩ (fun _ st => ramNext G st)

private noncomputable def ramA (n : ℕ) : ℕ :=
  Nat.find (ramSeq G hS n).2.1.nonempty

private noncomputable def ramC (n : ℕ) : Bool :=
  if ((ramSeq G hS n).1 ∩ {y | G.Adj (ramA G hS n) y}).Infinite then true else false

private theorem ramA_mem (n : ℕ) : ramA G hS n ∈ (ramSeq G hS n).1 :=
  Nat.find_spec _

private theorem ramSeq_succ (n : ℕ) :
    (ramSeq G hS (n + 1)).1 ⊆ (ramSeq G hS n).1 \ {ramA G hS n} ∧
    ∀ y ∈ (ramSeq G hS (n + 1)).1, (G.Adj (ramA G hS n) y ↔ ramC G hS n = true) := by
  have hstep : ramSeq G hS (n + 1) = ramNext G (ramSeq G hS n) := rfl
  by_cases h : ((ramSeq G hS n).1 ∩ {y | G.Adj (ramA G hS n) y}).Infinite
  · rw [hstep]
    unfold ramA at h
    unfold ramNext ramC ramA
    rw [dif_pos h, if_pos h]
    exact ⟨fun y hy => ⟨hy.1.1, hy.2⟩, fun y hy => ⟨fun _ => rfl, fun _ => hy.1.2⟩⟩
  · rw [hstep]
    unfold ramA at h
    unfold ramNext ramC ramA
    rw [dif_neg h, if_neg h]
    refine ⟨fun y hy => ⟨hy.1.1, hy.2⟩, fun y hy => ?_⟩
    constructor
    · intro hadj
      exact absurd hadj hy.1.2
    · intro hc
      simp at hc

private theorem ramSeq_mono {m n : ℕ} (h : m ≤ n) :
    (ramSeq G hS n).1 ⊆ (ramSeq G hS m).1 := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  clear h
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
      exact ((ramSeq_succ G hS (m + k)).1.trans diff_subset).trans ih

private theorem ramA_injective : Function.Injective (ramA G hS) := by
  intro m n hmn
  rcases lt_trichotomy m n with h | h | h
  · exfalso
    have hmem : ramA G hS n ∈ (ramSeq G hS (m + 1)).1 :=
      ramSeq_mono G hS h (ramA_mem G hS n)
    have := (ramSeq_succ G hS m).1 hmem
    exact this.2 (by rw [← hmn]; rfl)
  · exact h
  · exfalso
    have hmem : ramA G hS m ∈ (ramSeq G hS (n + 1)).1 :=
      ramSeq_mono G hS h (ramA_mem G hS m)
    have := (ramSeq_succ G hS n).1 hmem
    exact this.2 (by rw [hmn]; rfl)

include hS in
theorem exists_infinite_homogeneous :
    ∃ T ⊆ S, T.Infinite ∧ Homogeneous G T := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, {n | ramC G hS n = b}.Infinite := by
    by_contra h
    push_neg at h
    have : (univ : Set ℕ) ⊆ {n | ramC G hS n = true} ∪ {n | ramC G hS n = false} := by
      intro n _
      cases hc : ramC G hS n <;> simp [hc]
    exact Set.infinite_univ ((h true |>.union (h false)).subset this)
  refine ⟨ramA G hS '' {n | ramC G hS n = b}, ?_, ?_, ?_⟩
  · rintro _ ⟨n, -, rfl⟩
    exact (ramSeq G hS n).2.2 (ramA_mem G hS n)
  · exact hb.image (ramA_injective G hS).injOn
  · cases b with
    | true =>
        refine Or.inl ?_
        rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩ hne
        rcases lt_trichotomy m n with h | h | h
        · have hmem : ramA G hS n ∈ (ramSeq G hS (m + 1)).1 :=
            ramSeq_mono G hS h (ramA_mem G hS n)
          exact ((ramSeq_succ G hS m).2 _ hmem).mpr hm
        · exact absurd (by rw [h]) hne
        · have hmem : ramA G hS m ∈ (ramSeq G hS (n + 1)).1 :=
            ramSeq_mono G hS h (ramA_mem G hS m)
          have hadj := ((ramSeq_succ G hS n).2 _ hmem).mpr hn
          exact hadj.symm
    | false =>
        refine Or.inr ?_
        rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩ hne hadj
        rcases lt_trichotomy m n with h | h | h
        · have hmem : ramA G hS n ∈ (ramSeq G hS (m + 1)).1 :=
            ramSeq_mono G hS h (ramA_mem G hS n)
          have := ((ramSeq_succ G hS m).2 _ hmem).mp hadj
          rw [hm] at this
          simp at this
        · exact hne (by rw [h])
        · have hmem : ramA G hS m ∈ (ramSeq G hS (n + 1)).1 :=
            ramSeq_mono G hS h (ramA_mem G hS m)
          have := ((ramSeq_succ G hS n).2 _ hmem).mp hadj.symm
          rw [hn] at this
          simp at this

end Ramsey

/-- ℛ 是 tall 的（无限 Ramsey）。 -/
theorem random_tall (G : SimpleGraph ℕ) {S : Set ℕ} (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ RandomSmall G T := by
  obtain ⟨T, hTS, hTinf, hThom⟩ := exists_infinite_homogeneous G hS
  exact ⟨T, hTS, hTinf, ⟨{T}, by simp [hThom], by simp⟩⟩

/-- Tall 理想不能一询问 Katětov 归约到 Fin（原文 §1 末段论证）。 -/
theorem not_katetov_finite_of_tall {α : Type u} {I : IdealOn α}
    (htall : ∀ S : Set α, S.Infinite → ∃ T ⊆ S, T.Infinite ∧ I.small T) :
    ¬ Katetov I finiteIdeal := by
  rintro ⟨g, hg⟩
  by_cases hfib : ∃ a, (g ⁻¹' {a}).Infinite
  · obtain ⟨a, ha⟩ := hfib
    exact ha (hg {a} (I.finite (Set.finite_singleton a)))
  · push_neg at hfib
    have hrange : (range g).Infinite := by
      intro hfin
      have hsub : (univ : Set ℕ) ⊆ ⋃ a ∈ range g, g ⁻¹' {a} := by
        intro n _
        exact mem_biUnion ⟨n, rfl⟩ rfl
      exact Set.infinite_univ
        ((hfin.biUnion fun a _ => hfib a).subset hsub)
    obtain ⟨T, hT, hTinf, hTsmall⟩ := htall _ hrange
    have hpre : (g ⁻¹' T).Infinite := by
      classical
      let s : T → ℕ := fun t => Classical.choose (hT t.2)
      have hs : ∀ t : T, g (s t) = t.1 := fun t => Classical.choose_spec (hT t.2)
      have hinj : Function.Injective s := by
        intro a b hab
        apply Subtype.ext
        rw [← hs a, ← hs b, hab]
      apply Set.Infinite.mono (s := range s)
      · rintro _ ⟨t, rfl⟩
        change g (s t) ∈ T
        rw [hs t]
        exact t.2
      · haveI : Infinite T := hTinf.to_subtype
        exact Set.infinite_range_of_injective hinj
    exact hpre (hg T hTsmall)

theorem ed_not_katetov_finite : ¬ Katetov edIdeal finiteIdeal :=
  not_katetov_finite_of_tall fun _ hS => ed_tall hS

theorem random_not_katetov_finite (G : SimpleGraph ℕ) (hG : Rado G) :
    ¬ Katetov (randomIdeal G hG) finiteIdeal :=
  not_katetov_finite_of_tall fun _ hS => random_tall G hS

/-! ## 任意游戏归约到 ED 的两询问模拟（ED < 𝒮 严格性用） -/

def decodePairsED : List ℕ → List (ℕ × ℕ)
  | a :: b :: s => (a, b) :: decodePairsED s
  | _ => []

theorem decodeED_append_even (s r : List ℕ) (he : s.length % 2 = 0) :
    decodePairsED (s ++ r) = decodePairsED s ++ decodePairsED r := by
  match s with
  | [] => rfl
  | [a] => simp at he
  | a :: b :: s =>
      have he' : s.length % 2 = 0 := by simp only [List.length_cons] at he; omega
      simp only [List.cons_append, decodePairsED]
      rw [decodeED_append_even s r he']
termination_by s.length

theorem decodeED_length_even (s : List ℕ) (he : s.length % 2 = 0) :
    2 * (decodePairsED s).length = s.length := by
  match s with
  | [] => rfl
  | [a] => simp at he
  | a :: b :: s =>
      have he' : s.length % 2 = 0 := by simp only [List.length_cons] at he; omega
      have ih := decodeED_length_even s he'
      simp only [decodePairsED, List.length_cons]
      omega
termination_by s.length

def pairRunED (x : ℕ → ℕ) : ℕ → ℕ × ℕ := fun n => (x (2 * n), x (2 * n + 1))

theorem decodeED_prefix (x : ℕ → ℕ) (n : ℕ) :
    decodePairsED (pref x (2 * n)) = pref (pairRunED x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have eq : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [eq, prefix_succ, prefix_succ, List.append_assoc,
        decodeED_append_even _ _ (by simp), prefix_succ, ih]
      rfl

def codedStopsED {α : Type u} (C : PrefixCode (ℕ × ℕ) α) : PrefixCode ℕ α where
  stop := {s | s.length % 2 = 0 ∧ decodePairsED s ∈ C.stop}
  out := fun s => C.out (decodePairsED s)
  antichain := by
    intro s hs t ht hp
    obtain ⟨r, rfl⟩ := hp
    have eq := decodeED_append_even s r hs.1
    have hp' : decodePairsED s <+: decodePairsED (s ++ r) := by
      rw [eq]
      exact List.prefix_append _ _
    have same := C.antichain _ hs.2 _ ht.2 hp'
    have len₁ := decodeED_length_even s hs.1
    have len₂ := decodeED_length_even (s ++ r) ht.1
    rw [← same] at len₂
    exact (List.prefix_append _ _).eq_of_length (len₁.symm.trans len₂)

def goodRowsED (T : BranchTree edIdeal) (t : List (ℕ × ℕ)) : Set ℕ :=
  {i | {j | t ++ [(i, j)] ∉ T.nodes}.Finite}

def nextRowED (T : BranchTree edIdeal) (t : List (ℕ × ℕ)) (i : ℕ) : Set ℕ :=
  {j | t ++ [(i, j)] ∈ T.nodes}

theorem goodRowsED_big (T : BranchTree edIdeal) {t : List (ℕ × ℕ)}
    (ht : t ∈ T.nodes) : Big finiteIdeal (goodRowsED T t) := by
  have hsmall : EDSmall {p | t ++ [p] ∉ T.nodes} := T.branching t ht
  exact ed_rowSmall hsmall

noncomputable def pairPolicyED (T : BranchTree edIdeal) (s : List ℕ) : Set ℕ :=
  let t := decodePairsED s
  if t ∈ T.nodes then
    if s.length % 2 = 0 then goodRowsED T t
    else if s.getLastD 0 ∈ goodRowsED T t then nextRowED T t (s.getLastD 0) else univ
  else univ

theorem pairPolicyED_big (T : BranchTree edIdeal) (s : List ℕ) :
    Big finiteIdeal (pairPolicyED T s) := by
  classical
  by_cases ht : decodePairsED s ∈ T.nodes
  · by_cases he : s.length % 2 = 0
    · simpa [pairPolicyED, ht, he] using goodRowsED_big T ht
    · by_cases hi : s.getLastD 0 ∈ goodRowsED T (decodePairsED s)
      · unfold pairPolicyED
        dsimp only
        rw [ite_eq_left ht, ite_eq_right he, ite_eq_left hi]
        exact hi
      · unfold pairPolicyED
        dsimp only
        rw [ite_eq_left ht, ite_eq_right he, ite_eq_right hi]
        exact big_univ finiteIdeal
  · simpa [pairPolicyED, ht] using big_univ finiteIdeal

theorem pairED_policy_branch (T : BranchTree edIdeal) {x : ℕ → ℕ}
    (hx : Branch (policyTree finiteIdeal (pairPolicyED T) (pairPolicyED_big T)) x) :
    Branch T (pairRunED x) := by
  intro n
  induction n with
  | zero => exact T.root
  | succ n ih =>
      have hdecode := decodeED_prefix x n
      have ht : decodePairsED (pref x (2 * n)) ∈ T.nodes := hdecode.symm ▸ ih
      have h0 := branch_policy hx (2 * n)
      have even : (pref x (2 * n)).length % 2 = 0 := by simp
      have hgood : x (2 * n) ∈ goodRowsED T (decodePairsED (pref x (2 * n))) := by
        simpa [pairPolicyED, ht, even] using h0
      have h1 := branch_policy hx (2 * n + 1)
      have hd : decodePairsED (pref x (2 * n + 1)) = decodePairsED (pref x (2 * n)) := by
        rw [prefix_succ, decodeED_append_even _ _ even]
        simp [decodePairsED]
      have hlast : (pref x (2 * n + 1)).getLastD 0 = x (2 * n) := by
        rw [prefix_succ]
        simp
      have odd : ¬ (pref x (2 * n + 1)).length % 2 = 0 := by simp
      have hnext : x (2 * n + 1) ∈ nextRowED T (decodePairsED (pref x (2 * n))) (x (2 * n)) := by
        unfold pairPolicyED at h1
        dsimp only at h1
        rw [hd, ite_eq_left ht, ite_eq_right odd, hlast, ite_eq_left hgood] at h1
        exact h1
      have hstep : pref (pairRunED x) (n + 1)
          = decodePairsED (pref x (2 * n)) ++ [(x (2 * n), x (2 * n + 1))] := by
        rw [prefix_succ, ← hdecode]
        rfl
      rw [hstep]
      exact hnext

/-- 任意游戏归约到 ED 都可两询问模拟为到 Fin 的归约。 -/
theorem game_simulate_ed {α : Type u} (I : IdealOn α)
    (h : GameReduce I edIdeal) : GameReduce I finiteIdeal := by
  obtain ⟨C, hC⟩ := h
  refine ⟨codedStopsED C, ?_⟩
  intro A hA
  obtain ⟨T, hT⟩ := hC A hA
  refine ⟨policyTree finiteIdeal (pairPolicyED T) (pairPolicyED_big T), ?_⟩
  intro x hx
  obtain ⟨n, hn, hout⟩ := hT (pairRunED x) (pairED_policy_branch T hx)
  refine ⟨2 * n, ?_, ?_⟩
  · change (pref x (2 * n)).length % 2 = 0 ∧ decodePairsED (pref x (2 * n)) ∈ C.stop
    exact ⟨by simp, (decodeED_prefix x n).symm ▸ hn⟩
  · change C.out (decodePairsED (pref x (2 * n))) ∈ A
    rwa [decodeED_prefix]

theorem solecki_not_game_below_ed : ¬ GameReduce soleckiIdeal edIdeal :=
  fun h => solecki_not_game_below_finite (game_simulate_ed soleckiIdeal h)

end KiharaNg
