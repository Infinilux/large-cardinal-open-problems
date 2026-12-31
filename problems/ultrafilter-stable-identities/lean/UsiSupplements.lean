import MathlibEnv.UsiOrderedLinearization
import Mathlib.Tactic.FinCases

/-!
# 超滤子恒等式补充：强扩张、正公式、复合障碍

原文 §4（强典范扩张）、§5（正无量词公式语义判据、复合障碍、
`f(x,x)=g(y)` 反例）。§5 的有限紧致性判据（任意一阶 Γ）未形式化，
文件头与汇报均明示；其余结论全部证明，无 sorry。
-/

namespace OrderedLinearization
open FirstOrder Filter Set
open scoped Classical
noncomputable section

variable {L : Language} {A : Type*} [L.Structure A] [Nonempty A] {X : Type*}


/-- consumeTerm 恰消费叶数个值。 -/
theorem usi_consumeTerm_snd_length (t : L.Term X) (xs : List A)
    (h : (leaves t).length ≤ xs.length) :
    (consumeTerm t xs).2.length = xs.length - (leaves t).length := by
  induction t generalizing xs with
  | var x =>
    cases xs with
    | nil => simp [leaves] at h
    | cons y ys => simp [consumeTerm, leaves]
  | @func n f ts ih =>
    have hargs : ∀ (m : ℕ) (ss : Fin m → L.Term X)
        (hss : ∀ i ys, (leaves (ss i)).length ≤ ys.length →
          (consumeTerm (A := A) (ss i) ys).2.length = ys.length - (leaves (ss i)).length)
        (ys : List A),
        (concatFin m (fun i => leaves (ss i))).length ≤ ys.length →
        (consumeArgs m (fun i => consumeTerm (ss i)) ys).2.length =
          ys.length - (concatFin m (fun i => leaves (ss i))).length := by
      intro m
      induction m with
      | zero => intro ss _ ys _; simp [consumeArgs, concatFin]
      | succ m ihm =>
        intro ss hss ys hy
        have hlen : (concatFin (m+1) (fun i => leaves (ss i))).length =
            (leaves (ss 0)).length +
              (concatFin m (fun i => leaves (ss i.succ))).length := by
          simp [concatFin]
        rw [hlen] at hy
        have h0 : (leaves (ss 0)).length ≤ ys.length := le_trans (Nat.le_add_right _ _) hy
        have e1 := hss 0 ys h0
        have htail : (concatFin m (fun i => leaves (ss i.succ))).length ≤
            (consumeTerm (ss 0) ys).2.length := by rw [e1]; omega
        have e2 := ihm (fun i => ss i.succ) (fun i => hss i.succ) _ htail
        show (consumeArgs (m+1) (fun i => consumeTerm (ss i)) ys).2.length = _
        simp only [consumeArgs]
        rw [e2, e1, hlen]; omega
    have := hargs n ts ih xs h
    show (consumeTerm (.func f ts) xs).2.length = _
    simp only [consumeTerm]
    exact this

/-- consumeTerm 对尾部追加的相容性。 -/
theorem usi_consumeTerm_append (t : L.Term X) (xs ys : List A)
    (h : (leaves t).length ≤ xs.length) :
    consumeTerm t (xs ++ ys) = ((consumeTerm t xs).1, (consumeTerm t xs).2 ++ ys) := by
  induction t generalizing xs ys with
  | var x =>
    cases xs with
    | nil => simp [leaves] at h
    | cons y zs => rfl
  | @func n f ts ih =>
    have hargs : ∀ (m : ℕ) (ss : Fin m → L.Term X)
        (hss : ∀ i zs ws, (leaves (ss i)).length ≤ zs.length →
          consumeTerm (A := A) (ss i) (zs ++ ws) =
            ((consumeTerm (A := A) (ss i) zs).1,
              (consumeTerm (A := A) (ss i) zs).2 ++ ws))
        (zs ws : List A),
        (concatFin m (fun i => leaves (ss i))).length ≤ zs.length →
        consumeArgs m (fun i => consumeTerm (ss i)) (zs ++ ws) =
          ((consumeArgs m (fun i => consumeTerm (ss i)) zs).1,
            (consumeArgs m (fun i => consumeTerm (ss i)) zs).2 ++ ws) := by
      intro m
      induction m with
      | zero => intro ss _ zs ws _; rfl
      | succ m ihm =>
        intro ss hss zs ws hz
        have hlen : (concatFin (m+1) (fun i => leaves (ss i))).length =
            (leaves (ss 0)).length +
              (concatFin m (fun i => leaves (ss i.succ))).length := by
          simp [concatFin]
        rw [hlen] at hz
        have h0 : (leaves (ss 0)).length ≤ zs.length := le_trans (Nat.le_add_right _ _) hz
        have e1 := hss 0 zs ws h0
        have htail : (concatFin m (fun i => leaves (ss i.succ))).length ≤
            (consumeTerm (ss 0) zs).2.length := by
          rw [usi_consumeTerm_snd_length (ss 0) zs h0]; omega
        have e2 := ihm (fun i => ss i.succ) (fun i => hss i.succ) _ ws htail
        show consumeArgs (m+1) (fun i => consumeTerm (ss i)) (zs ++ ws) = _
        simp only [consumeArgs]
        rw [e1, e2]
    have := hargs n ts ih xs ys h
    show consumeTerm (.func f ts) (xs ++ ys) = _
    simp only [consumeTerm]
    rw [this]

/-- 张量求值等价于拼接叶表上的一次嵌套查询（出现逐个绑定）。 -/
theorem usi_tensor_query (U : X → Ultrafilter A) (n : ℕ) (ts : Fin n → L.Term X)
    (P : (Fin n → A) → Prop) :
    (∀ᶠ v in tensor n (fun i => ultraEval U (ts i)), P v) ↔
      Query U (concatFin n (fun i => leaves (ts i)))
        (fun xs => P (consumeArgs n (fun i => consumeTerm (ts i)) xs).1) := by
  induction n with
  | zero =>
    change _ ∈ (pure (Fin.elim0 : Fin 0 → A) : Ultrafilter _) ↔ P _
    rw [Ultrafilter.mem_pure]
    simp [consumeArgs]
  | succ n ih =>
    rw [tensor_succ_eventually, show concatFin (n+1) (fun i => leaves (ts i)) =
      leaves (ts 0) ++ concatFin n (fun i => leaves (ts i.succ)) from rfl,
      query_append]
    rw [show (∀ᶠ a in ultraEval U (ts 0), ∀ᶠ v in tensor n
        (fun i => ultraEval U (ts i.succ)), P (Fin.cons a v)) ↔
      ∀ᶠ a in ultraEval U (ts 0), Query U (concatFin n (fun i => leaves (ts i.succ)))
        (fun ys => P (Fin.cons a (consumeArgs n
          (fun i => consumeTerm (ts i.succ)) ys).1)) from
      eventually_congr (Eventually.of_forall fun a => ih _ _)]
    rw [term_query]
    apply query_congr_length
    intro xs hxs
    apply query_congr_length
    intro ys _
    have hle : (leaves (ts 0)).length ≤ xs.length := le_of_eq hxs.symm
    have e := usi_consumeTerm_append (ts 0) xs ys hle
    have hrest : (consumeTerm (ts 0) xs).2 = [] := by
      apply List.length_eq_zero_iff.mp
      rw [usi_consumeTerm_snd_length _ _ hle, hxs, Nat.sub_self]
    show P (Fin.cons (consumeTerm (ts 0) xs).1
        (consumeArgs n (fun i => consumeTerm (ts i.succ)) ys).1) ↔
      P (consumeArgs (n+1) (fun i => consumeTerm (ts i)) (xs ++ ys)).1
    simp only [consumeArgs]
    rw [e, hrest, List.nil_append]

/-- §4 强扩张：关系在项值的张量上几乎处处成立。 -/
def usi_strongHolds {n : ℕ} (U : X → Ultrafilter A) (R : (Fin n → A) → Prop)
    (ts : Fin n → L.Term X) : Prop :=
  ∀ᶠ v in tensor n (fun i => ultraEval U (ts i)), R v

/-- 全局有序变体：拼接叶表的行号整体严格递增。 -/
def usi_globalVariant {n : ℕ} (ts : Fin n → L.Term X)
    (ss : Fin n → L.Term (X × ℕ)) : Prop :=
  (∀ i, (ss i).relabel Prod.fst = ts i) ∧
    (concatFin n (fun i => (leaves (ss i)).map Prod.snd)).Pairwise (· < ·)

/-- §4 序列判据：强扩张恒等式 ⟺ 每族序列有全局递增行实现。 -/
theorem usi_strong_iff_sequences {n : ℕ} (R : (Fin n → A) → Prop)
    (ts : Fin n → L.Term X) :
    (∀ U : X → Ultrafilter A, usi_strongHolds U R ts) ↔
      ∀ a : X × ℕ → A, ∃ ss, usi_globalVariant ts ss ∧
        R (fun i => (ss i).realize a) := by
  constructor
  · intro h a
    let U : X → Ultrafilter A := fun x => Ultrafilter.map (fun k => a (x,k)) freeRows
    have hR := h U
    have hv := args_eventually_variant a n ts U
      (fun i lo => term_eventually_variant a (ts i) lo) 0
    obtain ⟨v,hvR,hi,ss,hss,hv⟩ := (hR.and hv).exists
    exact ⟨ss,⟨hss.1,hss.2.1⟩,by rwa [funext hv]⟩
  · intro h U
    by_contra hcon
    have hneg : ∀ᶠ v in tensor n (fun i => ultraEval U (ts i)), ¬ R v :=
      Ultrafilter.compl_mem_iff_notMem.mpr hcon
    rw [usi_tensor_query] at hneg
    obtain ⟨a,ha⟩ := query_fusion U 1
      (fun _ => concatFin n (fun i => leaves (ts i)))
      (fun _ xs => ¬ R (consumeArgs n (fun i => consumeTerm (ts i)) xs).1)
      (fun _ => hneg)
    obtain ⟨ss,hss,hR⟩ := h a
    have hlen : ((concatFin n (fun i => (leaves (ss i)).map Prod.snd))).length =
        (concatFin n (fun i => leaves (ts i))).length := by
      have h1 : ∀ (m : ℕ) (pp : Fin m → L.Term X) (qq : Fin m → L.Term (X × ℕ)),
          (∀ i, (leaves (pp i)).length = (leaves (qq i)).length) →
          (concatFin m (fun i => leaves (pp i))).length =
            (concatFin m (fun i => leaves (qq i))).length := by
        intro m
        induction m with
        | zero => intro pp qq _; rfl
        | succ m ihm =>
          intro pp qq hqq
          simp only [concatFin, List.length_append]
          rw [hqq 0, ihm (fun i => pp i.succ) (fun i => qq i.succ)
            (fun i => hqq i.succ)]
      rw [← concatFin_map, List.length_map]
      exact (h1 n ts ss (fun i => by
        have hl := leaves_relabel (ss i) Prod.fst
        rw [hss.1 i] at hl
        exact by rw [hl, List.length_map])).symm
    have hh := ha 0 _ hss.2 hlen
    apply hh
    have hzip : List.zipWith (fun x k => a (x,k))
        (concatFin n (fun i => leaves (ts i)))
        (concatFin n (fun i => (leaves (ss i)).map Prod.snd)) =
        (concatFin n (fun i => leaves (ss i))).map a := by
      rw [← concatFin_map]
      have hl : concatFin n (fun i => leaves (ts i)) =
          (concatFin n (fun i => leaves (ss i))).map Prod.fst := by
        rw [concatFin_map]
        congr 1; funext i
        have := leaves_relabel (ss i) Prod.fst
        rwa [hss.1 i] at this
      rw [hl, zip_map_pair]
    rw [hzip]
    have hc := consumeArgs_correct n ss a []
      (fun i tail => consumeTerm_correct (ss i) a tail)
    rw [List.append_nil] at hc
    have hcons : consumeArgs n (fun i => consumeTerm (ts i))
        ((concatFin n (fun i => leaves (ss i))).map a) =
        (fun i => (ss i).realize a, []) := by
      have he : (fun i => consumeTerm (A := A) (ts i)) =
          (fun i => consumeTerm (A := A) (ss i)) := by
        funext i
        rw [← hss.1 i, consumeTerm_relabel]
      rw [he]; exact hc
    rw [hcons]
    exact hR

/-- 强扩张在 Γ 的一切模型中成立。 -/
def usi_strongStable {L : Language.{u,v}} {X : Type u} {n : ℕ}
    (Γ : Set (Atom L X)) (R : L.Relations n) (ts : Fin n → L.Term X) : Prop :=
  ∀ (M : Type u) [L.Structure M] [Nonempty M], Atom.Models M Γ →
    ∀ U : X → Ultrafilter M, usi_strongHolds U (Language.Structure.RelMap R) ts

/-- §4：强扩张 Γ 刻画 ⟺ Γ 蕴含全线性化（所有出现行号全局递增）。 -/
theorem usi_strongStable_iff {L : Language.{u,v}} {X : Type u} {n : ℕ}
    (Γ : Set (Atom L X)) (R : L.Relations n) (ts : Fin n → L.Term X) :
    usi_strongStable Γ R ts ↔ ∃ ss, usi_globalVariant ts ss ∧
      Atom.EntailsAlignment Γ (.rel R ss) := by
  constructor
  · intro h
    let _ : L.Structure (Atom.Free Γ) := Atom.freeStructure Γ
    let _ : Nonempty (Atom.Free Γ) :=
      ⟨Quotient.mk' (s := Atom.freeSetoid Γ) (.var none)⟩
    have hseq := (usi_strong_iff_sequences
      (Language.Structure.RelMap R) ts).mp
      (h (Atom.Free Γ) (Atom.free_models Γ))
    obtain ⟨ss,hss,hR⟩ := hseq (Atom.generators Γ)
    exact ⟨ss,hss,Atom.generator_truth_entails Γ (.rel R ss) hR⟩
  · rintro ⟨ss,hss,he⟩ M _ _ hM U
    have hv := he M hM
    have hseq : ∀ a : X × ℕ → M, ∃ tt, usi_globalVariant ts tt ∧
        Language.Structure.RelMap R (fun i => (tt i).realize a) :=
      fun a => ⟨ss,hss,hv a⟩
    exact (usi_strong_iff_sequences (Language.Structure.RelMap R) ts).mpr hseq U

/-- 正无量词公式：原子的有限合取/析取。 -/
inductive usi_PosForm (L : Language) (X : Type*)
  | atom : Atom L X → usi_PosForm L X
  | and : usi_PosForm L X → usi_PosForm L X → usi_PosForm L X
  | or : usi_PosForm L X → usi_PosForm L X → usi_PosForm L X

namespace usi_PosForm
variable {L : Language} {X : Type*}

def atoms : usi_PosForm L X → List (Atom L X)
  | .atom φ => [φ]
  | .and F G => F.atoms ++ G.atoms
  | .or F G => F.atoms ++ G.atoms

def eval (P : Atom L X → Prop) : usi_PosForm L X → Prop
  | .atom φ => P φ
  | .and F G => F.eval P ∧ G.eval P
  | .or F G => F.eval P ∨ G.eval P

theorem eval_mono {P Q : Atom L X → Prop} (F : usi_PosForm L X)
    (h : ∀ φ ∈ F.atoms, P φ → Q φ) : F.eval P → F.eval Q := by
  induction F with
  | atom φ => exact h φ (by simp [atoms])
  | and F G ihF ihG =>
    rintro ⟨hF,hG⟩
    exact ⟨ihF (fun φ hφ => h φ (by simp [atoms,hφ])) hF,
      ihG (fun φ hφ => h φ (by simp [atoms,hφ])) hG⟩
  | or F G ihF ihG =>
    rintro (hF|hG)
    · exact Or.inl (ihF (fun φ hφ => h φ (by simp [atoms,hφ])) hF)
    · exact Or.inr (ihG (fun φ hφ => h φ (by simp [atoms,hφ])) hG)
end usi_PosForm

/-- 原子的序列真值（定理 1 的矩形判据，固定序列族）。 -/
def usi_atomSeq (a : X × ℕ → A) : Atom L X → Prop
  | .eq t s => ∃ z, z ∈ OrderedRange a t ∧ z ∈ OrderedRange a s
  | .rel R ts => ∃ w, (∀ i, w i ∈ OrderedRange a (ts i)) ∧
      Language.Structure.RelMap R w

/-- 推送超滤子下原子成立 ⟹ 序列判据成立。 -/
theorem usi_atomSeq_of_ultra (a : X × ℕ → A) (φ : Atom L X)
    (h : Atom.UltraHolds (fun x => Ultrafilter.map (fun k => a (x,k)) freeRows) φ) :
    usi_atomSeq a φ := by
  cases φ with
  | eq t s =>
    have he : ultraEval (fun x => Ultrafilter.map (fun k => a (x,k)) freeRows) t =
        ultraEval (fun x => Ultrafilter.map (fun k => a (x,k)) freeRows) s := h
    obtain ⟨z,hz₀,hz₁⟩ := Ultrafilter.nonempty_of_mem
      (inter_mem (orderedRange_mem a t) (he ▸ orderedRange_mem a s))
    exact ⟨z,hz₀,hz₁⟩
  | rel R ts =>
    exact h (fun i => OrderedRange a (ts i)) (fun i => orderedRange_mem a (ts i))

/-- 列表版有序范围融合。 -/
theorem usi_range_fusion_list (U : X → Ultrafilter A)
    (ps : List (L.Term X × Set A))
    (h : ∀ p ∈ ps, p.2 ∈ ultraEval U p.1) :
    ∃ a : X × ℕ → A, ∀ p ∈ ps, OrderedRange a p.1 ⊆ p.2 := by
  obtain ⟨a,ha⟩ := ordered_range_fusion (fun i : Fin ps.length => (ps.get i).1) U
    (fun i => (ps.get i).2) (fun i => h _ (List.get_mem ps i))
  refine ⟨a,fun p hp => ?_⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
  rw [← hi]; exact ha i

/-- 假原子给出大集对，融合后序列判据亦假。 -/
theorem usi_false_atom_pairs (U : X → Ultrafilter A) (φ : Atom L X)
    (h : ¬ Atom.UltraHolds U φ) :
    ∃ ps : List (L.Term X × Set A), (∀ p ∈ ps, p.2 ∈ ultraEval U p.1) ∧
      ∀ a : X × ℕ → A, (∀ p ∈ ps, OrderedRange a p.1 ⊆ p.2) →
        ¬ usi_atomSeq a φ := by
  cases φ with
  | eq t s =>
    have hne : ultraEval U t ≠ ultraEval U s := h
    obtain ⟨B,hB,hBc⟩ : ∃ B, B ∈ ultraEval U t ∧ Bᶜ ∈ ultraEval U s := by
      by_contra hc
      apply hne
      ext B
      constructor
      · intro hB
        by_contra hBs
        exact hc ⟨B,hB,Ultrafilter.compl_mem_iff_notMem.mpr hBs⟩
      · intro hB
        by_contra hBt
        have hBc : Bᶜ ∈ ultraEval U t := Ultrafilter.compl_mem_iff_notMem.mpr hBt
        exact hc ⟨Bᶜ,hBc,by simpa using hB⟩
    refine ⟨[(t,B),(s,Bᶜ)],by simp [hB,hBc],?_⟩
    intro a ha ⟨z,hz₀,hz₁⟩
    exact ha (s,Bᶜ) (by simp) hz₁ (ha (t,B) (by simp) hz₀)
  | rel R ts =>
    have hW : ¬ WeakLift (Language.Structure.RelMap R)
        (fun i => ultraEval U (ts i)) := h
    obtain ⟨B,hB,hR⟩ : ∃ B : Fin _ → Set A,
        (∀ i, B i ∈ ultraEval U (ts i)) ∧
        ∀ w, (∀ i, w i ∈ B i) → ¬ Language.Structure.RelMap R w := by
      by_contra hc
      apply hW
      intro B hB
      by_contra hcon
      exact hc ⟨B,hB,fun w hw hRw => hcon ⟨w,hw,hRw⟩⟩
    refine ⟨(List.finRange _).map (fun i => (ts i,B i)),?_ ,?_⟩
    · intro p hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact hB i
    · intro a ha ⟨w,hw,hRw⟩
      exact hR w (fun i => ha (ts i,B i)
        (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩) (hw i)) hRw

/-- §5 正公式语义判据：超滤子扩张中成立 ⟺ 序列判据成立。 -/
theorem usi_posForm_iff_sequences (F : usi_PosForm L X) :
    (∀ U : X → Ultrafilter A, F.eval (Atom.UltraHolds U)) ↔
      ∀ a : X × ℕ → A, F.eval (usi_atomSeq a) := by
  constructor
  · intro h a
    exact F.eval_mono (fun φ _ hφ => usi_atomSeq_of_ultra a φ hφ)
      (h (fun x => Ultrafilter.map (fun k => a (x,k)) freeRows))
  · intro h U
    by_contra hcon
    -- 对一切假原子同时融合
    choose ps hps using fun (φ : Atom L X) => (show ∃ ps : List (L.Term X × Set A),
        ¬ Atom.UltraHolds U φ → (∀ p ∈ ps, p.2 ∈ ultraEval U p.1) ∧
          ∀ a : X × ℕ → A, (∀ p ∈ ps, OrderedRange a p.1 ⊆ p.2) →
            ¬ usi_atomSeq a φ from by
      by_cases hφ : ¬ Atom.UltraHolds U φ
      · obtain ⟨ps,h1,h2⟩ := usi_false_atom_pairs U φ hφ
        exact ⟨ps,fun _ => ⟨h1,h2⟩⟩
      · exact ⟨[],fun h => absurd h hφ⟩)
    obtain ⟨a,ha⟩ := usi_range_fusion_list U
      ((F.atoms.filter (fun φ => ¬ Atom.UltraHolds U φ)).flatMap ps)
      (by
        intro p hp
        obtain ⟨φ,hφ,hpφ⟩ := List.mem_flatMap.mp hp
        exact ((hps φ (by simpa using (List.mem_filter.mp hφ).2)).1) p hpφ)
    have hfalse : ∀ φ ∈ F.atoms, ¬ Atom.UltraHolds U φ → ¬ usi_atomSeq a φ := by
      intro φ hφ hU
      exact ((hps φ hU).2) a (fun p hp => ha p
        (List.mem_flatMap.mpr ⟨φ,List.mem_filter.mpr ⟨hφ,by simp [hU]⟩,hp⟩))
    exact hcon (F.eval_mono (fun φ hφ hseq => by
      by_contra hU
      exact hfalse φ hφ hU hseq) (h a))

/-- 自由超滤子的张量平方几乎处处在对角外。 -/
theorem usi_off_diag :
    ∀ᶠ v : Fin 2 → ℕ in tensor 2 (fun _ => freeRows), v 0 ≠ v 1 := by
  rw [tensor_succ_eventually]
  apply Eventually.of_forall
  intro a
  change ∀ᶠ v in tensor 1 (fun _ => freeRows), a ≠ (Fin.cons a v : Fin 2 → ℕ) 1
  rw [tensor_succ_eventually]
  have hcompl : ∀ᶠ b in freeRows, a ≠ b := by
    have hc : ({a} : Set ℕ)ᶜ ∈ freeRows := by
      apply Ultrafilter.compl_mem_iff_notMem.mpr
      intro hmem
      obtain ⟨k,hk₀,hk₁⟩ := Ultrafilter.nonempty_of_mem
        (inter_mem hmem (freeRows_large (a+1)))
      simp only [mem_singleton_iff] at hk₀
      change a + 1 ≤ k at hk₁
      omega
    exact (show ∀ᶠ b in freeRows, b ∈ ({a} : Set ℕ)ᶜ from hc).mono
      (fun b hb => fun he => hb he.symm)
  exact hcompl.mono (fun b hb => by
    change ∀ᶠ v : Fin 0 → ℕ in tensor 0 (fun _ => freeRows), a ≠ b
    exact Eventually.of_forall (fun _ => hb))

/-- 张量平方的坐标推送是原超滤子。 -/
theorem usi_tensor_coord (u : Ultrafilter ℕ) (j : Fin 2) :
    Ultrafilter.map (fun v : Fin 2 → ℕ => v j) (tensor 2 (fun _ => u)) = u := by
  fin_cases j
  · ext S
    rw [Ultrafilter.mem_map]
    change (∀ᶠ v : Fin 2 → ℕ in tensor 2 (fun _ => u), v 0 ∈ S) ↔ S ∈ u
    rw [tensor_succ_eventually]
    constructor
    · intro h
      exact h.mono (fun a ha => (ha.exists).elim (fun _ hw => hw))
    · intro h
      exact (show ∀ᶠ x in u, x ∈ S from h).mono
        (fun a ha => Eventually.of_forall (fun _ => ha))
  · ext S
    rw [Ultrafilter.mem_map]
    change (∀ᶠ v : Fin 2 → ℕ in tensor 2 (fun _ => u), v 1 ∈ S) ↔ S ∈ u
    rw [tensor_succ_eventually]
    constructor
    · intro h
      obtain ⟨a,ha⟩ := h.exists
      change ∀ᶠ v in tensor 1 (fun _ => u), (Fin.cons a v : Fin 2 → ℕ) 1 ∈ S at ha
      rw [tensor_succ_eventually] at ha
      exact ha.mono (fun b hb => (hb.exists).elim (fun _ hw => hw))
    · intro h
      apply Eventually.of_forall
      intro a
      change ∀ᶠ v in tensor 1 (fun _ => u), (Fin.cons a v : Fin 2 → ℕ) 1 ∈ S
      rw [tensor_succ_eventually]
      exact (show ∀ᶠ x in u, x ∈ S from h).mono
        (fun b hb => Eventually.of_forall (fun _ => hb))

/-- §5 复合障碍：无二元扩张同时保持配对恒等式与一元推送。 -/
theorem usi_no_pairing_extension :
    ¬ ∃ Q : Ultrafilter ℕ → Ultrafilter ℕ → Ultrafilter ℕ,
      (∀ u v, Ultrafilter.map (fun n => (Nat.unpair n).1) (Q u v) = u) ∧
      (∀ u v, Ultrafilter.map (fun n => (Nat.unpair n).2) (Q u v) = v) ∧
      (∀ w, Q (Ultrafilter.map (fun n => (Nat.unpair n).1) w)
        (Ultrafilter.map (fun n => (Nat.unpair n).2) w) = w) := by
  rintro ⟨Q,h1,h2,h3⟩
  let u : Ultrafilter ℕ := freeRows
  let w₁ : Ultrafilter ℕ := Ultrafilter.map (fun n => Nat.pair n n) u
  let w₂ : Ultrafilter ℕ := Ultrafilter.map
    (fun v : Fin 2 → ℕ => Nat.pair (v 0) (v 1)) (tensor 2 (fun _ => u))
  have hcoord₁ : ∀ i : ℕ → ℕ, (∀ n, i (Nat.pair n n) = n) →
      Ultrafilter.map i w₁ = u := by
    intro i hi
    rw [Ultrafilter.map_map, show i ∘ (fun n => Nat.pair n n) = id from funext hi]
    exact Ultrafilter.map_id u
  have hcoord₂ : ∀ (j : Fin 2) (i : ℕ → ℕ),
      (∀ v : Fin 2 → ℕ, i (Nat.pair (v 0) (v 1)) = v j) →
      Ultrafilter.map i w₂ = u := by
    intro j i hi
    rw [Ultrafilter.map_map,
      show i ∘ (fun v : Fin 2 → ℕ => Nat.pair (v 0) (v 1)) =
        (fun v : Fin 2 → ℕ => v j) from funext hi]
    exact usi_tensor_coord u j
  have hc1 := hcoord₁ (fun n => (Nat.unpair n).1) (fun n => by simp [Nat.unpair_pair])
  have hc2 := hcoord₁ (fun n => (Nat.unpair n).2) (fun n => by simp [Nat.unpair_pair])
  have hd1 := hcoord₂ 0 (fun n => (Nat.unpair n).1) (fun v => by simp [Nat.unpair_pair])
  have hd2 := hcoord₂ 1 (fun n => (Nat.unpair n).2) (fun v => by simp [Nat.unpair_pair])
  have heq : w₁ = w₂ := by
    have e1 := h3 w₁
    have e2 := h3 w₂
    rw [hc1,hc2] at e1
    rw [hd1,hd2] at e2
    rw [← e1, ← e2]
  have hdiag₁ : {n | ∃ k, n = Nat.pair k k} ∈ w₁ := by
    rw [Ultrafilter.mem_map]
    exact Eventually.of_forall (fun k => ⟨k,rfl⟩)
  have hdiag₂ : {n | ∃ k, n = Nat.pair k k} ∉ w₂ := by
    rw [Ultrafilter.mem_map]
    intro hmem
    obtain ⟨v,hv₀,hv₁⟩ := Ultrafilter.nonempty_of_mem (inter_mem hmem usi_off_diag)
    obtain ⟨k,hk⟩ := hv₀
    have h := congrArg Nat.unpair hk
    simp only [Nat.unpair_pair] at h
    exact hv₁ (by have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; simp only at h1 h2; rw [h1,h2])
  exact hdiag₂ (heq ▸ hdiag₁)

/-- §3 反例：`f(x,x)=g(y)` 在 ℕ 上成立但超滤子扩张中失败。 -/
theorem usi_counterexample :
    (∀ x y : ℕ, (if x = x then 0 else 1) = 0) ∧
    Ultrafilter.map (fun v : Fin 2 → ℕ => if v 0 = v 1 then 0 else 1)
        (tensor 2 (fun _ => freeRows)) ≠ (pure 0 : Ultrafilter ℕ) := by
  refine ⟨fun x y => by simp,?_⟩
  intro he
  have hmem : ({0} : Set ℕ) ∈ Ultrafilter.map
      (fun v : Fin 2 → ℕ => if v 0 = v 1 then 0 else 1)
      (tensor 2 (fun _ => freeRows)) := he.symm ▸ by simp
  rw [Ultrafilter.mem_map] at hmem
  obtain ⟨v,hv₀,hv₁⟩ := Ultrafilter.nonempty_of_mem (inter_mem hmem usi_off_diag)
  change v 0 ≠ v 1 at hv₁
  simp only [mem_preimage, mem_singleton_iff, if_neg hv₁] at hv₀
  exact absurd hv₀ (by simp)

end
end OrderedLinearization
