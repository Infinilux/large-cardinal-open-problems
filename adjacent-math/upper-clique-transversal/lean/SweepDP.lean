/-
整题补齐 §3「Sweep dynamic program」的通用部分：
`adjacent-math/upper-clique-transversal/paper/SimultaneousIntervalXP.md`。

扫描事件依次为引入顶点、处理极大团、遗忘顶点。状态存当前活跃的已选
顶点集 A（至多 B 个）、其中已有私有极大团的标记集 F⊆A，值 val 为
已引入的已选顶点总数。转移按原文：引入时可选选/不选且不超活跃界；
处理团时交集为空则拒绝、交集为单点则标记；遗忘已选顶点要求已标记。

本文件证：任一合法扫描事件列上，DP 可达状态恰对应部分选择
（可靠性：可达状态有见证集 S 满足已处理团全被击中、已遗忘已选顶点
都有私有团；完备性：满足活跃界与私有团先于遗忘出现的 S 全程存活），
以及状态数至多 Σ_{i≤B} C(n,i)2^i。
-/
import CliqueEnumeration
import Mathlib.Tactic

open Classical

namespace UpperCliqueTransversal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 扫描事件。 -/
inductive Event (V : Type*) where
  | intro (v : V)
  | clique (K : Finset V)
  | forget (v : V)
deriving DecidableEq

/-- DP 状态：活跃已选集、已标记集、已引入已选总数。 -/
@[ext]
structure Config (V : Type*) where
  A : Finset V
  F : Finset V
  val : ℕ
deriving DecidableEq

/-- 单步转移（B 为活跃界）。 -/
def step (B : ℕ) : Event V → Config V → Finset (Config V)
  | .intro v, c =>
      {c} ∪ (if (insert v c.A).card ≤ B
        then {⟨insert v c.A, c.F, c.val + 1⟩} else ∅)
  | .clique K, c =>
      if (K ∩ c.A).Nonempty
        then {⟨c.A, c.F ∪ (if (K ∩ c.A).card = 1 then K ∩ c.A else ∅), c.val⟩}
        else ∅
  | .forget v, c =>
      if v ∈ c.A ∧ v ∉ c.F then ∅ else {⟨c.A \ {v}, c.F \ {v}, c.val⟩}

/-- 从一族初始状态出发跑完事件列。 -/
def dpFrom (B : ℕ) (configs : Finset (Config V)) (evs : List (Event V)) :
    Finset (Config V) :=
  evs.foldl (fun cs e => cs.biUnion (step B e)) configs

theorem dpFrom_nil (B : ℕ) (configs : Finset (Config V)) :
    dpFrom B configs [] = configs := rfl

theorem dpFrom_cons (B : ℕ) (configs : Finset (Config V))
    (e : Event V) (evs : List (Event V)) :
    dpFrom B configs (e :: evs) =
      dpFrom B (configs.biUnion (step B e)) evs := rfl

theorem dpFrom_mono (B : ℕ) {cs cs' : Finset (Config V)}
    (h : cs ⊆ cs') (evs : List (Event V)) :
    dpFrom B cs evs ⊆ dpFrom B cs' evs := by
  induction evs generalizing cs cs' with
  | nil => exact h
  | cons e evs ih =>
      apply ih
      intro c hc
      obtain ⟨c₀, hc₀, hc'⟩ := Finset.mem_biUnion.mp hc
      exact Finset.mem_biUnion.mpr ⟨c₀, h hc₀, hc'⟩

/-- 扫描上下文：已引入、已遗忘、已处理团。 -/
@[ext]
structure Ctx (V : Type*) where
  introduced : Finset V
  forgotten : Finset V
  processed : Finset (Finset V)

def ctxAfter (ctx : Ctx V) : Event V → Ctx V
  | .intro v => ⟨insert v ctx.introduced, ctx.forgotten, ctx.processed⟩
  | .clique K => ⟨ctx.introduced, ctx.forgotten, insert K ctx.processed⟩
  | .forget v => ⟨ctx.introduced, insert v ctx.forgotten, ctx.processed⟩

def ctxAfterList (ctx : Ctx V) (evs : List (Event V)) : Ctx V :=
  evs.foldl ctxAfter ctx

/-- 合法扫描：引入未引入过的、处理成员全活跃的团、遗忘活跃顶点。 -/
def SweepFrom (ctx : Ctx V) : List (Event V) → Prop
  | [] => True
  | .intro v :: evs => v ∉ ctx.introduced ∧ SweepFrom (ctxAfter ctx (.intro v)) evs
  | .clique K :: evs =>
      K ⊆ ctx.introduced \ ctx.forgotten ∧ K ∉ ctx.processed ∧
        SweepFrom (ctxAfter ctx (.clique K)) evs
  | .forget v :: evs =>
      v ∈ ctx.introduced \ ctx.forgotten ∧
        SweepFrom (ctxAfter ctx (.forget v)) evs

/-- 单个事件的前置条件。 -/
def EventPre (ctx : Ctx V) : Event V → Prop
  | .intro v => v ∉ ctx.introduced
  | .clique K => K ⊆ ctx.introduced \ ctx.forgotten ∧ K ∉ ctx.processed
  | .forget v => v ∈ ctx.introduced \ ctx.forgotten

theorem sweepFrom_precondition {ctx : Ctx V} {e : Event V}
    {evs : List (Event V)} (h : SweepFrom ctx (e :: evs)) :
    EventPre ctx e := by
  cases e with
  | intro v => exact h.1
  | clique K => exact ⟨h.1, h.2.1⟩
  | forget v => exact h.1

theorem sweepFrom_tail {ctx : Ctx V} {e : Event V}
    {evs : List (Event V)} (h : SweepFrom ctx (e :: evs)) :
    SweepFrom (ctxAfter ctx e) evs := by
  cases e with
  | intro v => exact h.2
  | clique K => exact h.2.2
  | forget v => exact h.2

/-- 见证集 S 与状态 c 在上下文 ctx 下相符。 -/
def Good (ctx : Ctx V) (S : Finset V) (c : Config V) : Prop :=
  c.A = S ∩ (ctx.introduced \ ctx.forgotten) ∧
  c.F = c.A.filter (fun v => ∃ K ∈ ctx.processed, K ∩ S = {v}) ∧
  c.val = (S ∩ ctx.introduced).card ∧
  (∀ K ∈ ctx.processed, K ⊆ ctx.introduced ∧ (K ∩ S).Nonempty) ∧
  (∀ v ∈ S ∩ ctx.forgotten, ∃ K ∈ ctx.processed, K ∩ S = {v})

/-- 与 S、ctx 精确对应的状态。 -/
def exactConfig (ctx : Ctx V) (S : Finset V) : Config V :=
  ⟨S ∩ (ctx.introduced \ ctx.forgotten),
   (S ∩ (ctx.introduced \ ctx.forgotten)).filter
     (fun v => ∃ K ∈ ctx.processed, K ∩ S = {v}),
   (S ∩ ctx.introduced).card⟩

/-- 处理团 K 后的标记集更新公式。 -/
theorem flag_update {A F : Finset V} {S : Finset V}
    {processed : Finset (Finset V)} {K : Finset V}
    (hF : F = A.filter (fun x => ∃ K' ∈ processed, K' ∩ S = {x}))
    (hKS : K ∩ S = K ∩ A) (hhit : (K ∩ A).Nonempty) :
    A.filter (fun x => ∃ K' ∈ insert K processed, K' ∩ S = {x}) =
      F ∪ (if (K ∩ A).card = 1 then K ∩ A else ∅) := by
  rw [hF]; ext x
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
  by_cases hcard : (K ∩ A).card = 1
  · rw [if_pos hcard]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
    constructor
    · rintro ⟨hx, K', rfl | hK', hKS'⟩
      · right; rw [← hKS, hKS']; simp
      · left; exact ⟨hx, K', hK', hKS'⟩
    · rintro (⟨hx, K', hK', hKS'⟩ | hx)
      · exact ⟨hx, K', Or.inr hK', hKS'⟩
      · rw [hy] at hx
        obtain rfl : x = y := Finset.mem_singleton.mp hx
        have hyA : x ∈ A := by
          have hmem : x ∈ K ∩ A := by
            rw [hy]; exact Finset.mem_singleton_self x
          exact (Finset.mem_inter.mp hmem).2
        exact ⟨hyA, K, Or.inl rfl, by rw [hKS, hy]⟩
  · rw [if_neg hcard]
    simp only [Finset.notMem_empty, or_false]
    constructor
    · rintro ⟨hx, K', rfl | hK', hKS'⟩
      · exfalso; apply hcard; rw [← hKS, hKS']; simp
      · exact ⟨hx, K', hK', hKS'⟩
    · rintro ⟨hx, K', hK', hKS'⟩
      exact ⟨hx, K', Or.inr hK', hKS'⟩

/-- 单步可靠性。 -/
theorem step_sound {B : ℕ} {ctx : Ctx V} (hctx : ctx.forgotten ⊆ ctx.introduced)
    {S : Finset V} {c : Config V} (hc : Good ctx S c)
    {e : Event V} (he : EventPre ctx e)
    {c' : Config V} (hc' : c' ∈ step B e c) :
    ∃ S', Good (ctxAfter ctx e) S' c' := by
  obtain ⟨hA, hF, hval, hproc, hforg⟩ := hc
  cases e with
  | intro v =>
      have hv : v ∉ ctx.introduced := he
      have hvf : v ∉ ctx.forgotten := fun h => hv (hctx h)
      have hvK : ∀ K ∈ ctx.processed, v ∉ K :=
        fun K hK hvK => hv ((hproc K hK).1 hvK)
      have hKsdiff : ∀ K ∈ ctx.processed, K ∩ (S \ {v}) = K ∩ S := by
        intro K hK
        ext y
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, h2, fun h => hvK K hK (h ▸ h1)⟩
      have hKinsert : ∀ K ∈ ctx.processed, K ∩ insert v S = K ∩ S := by
        intro K hK
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨h1, rfl | h2⟩
          · exact absurd h1 (hvK K hK)
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
      simp only [step, Finset.mem_union, Finset.mem_singleton] at hc'
      rcases hc' with hc' | hc'
      · -- 不选 v，见证 S \ {v}
        obtain rfl : c = c' := hc'.symm
        refine ⟨S \ {v}, ?_, ?_, ?_, ?_, ?_⟩
        · show c.A = (S \ {v}) ∩ (insert v ctx.introduced \ ctx.forgotten)
          rw [hA]; ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hxS, hxI, hxf⟩
            exact ⟨⟨hxS, fun h => hv (h ▸ hxI)⟩, Or.inr hxI, hxf⟩
          · rintro ⟨⟨hxS, hxv⟩, rfl | hxI, hxf⟩
            · exact absurd rfl hxv
            · exact ⟨hxS, hxI, hxf⟩
        · show c.F = c.A.filter
            (fun x => ∃ K ∈ ctx.processed, K ∩ (S \ {v}) = {x})
          rw [hF]
          apply Finset.filter_congr
          intro x _
          constructor
          · rintro ⟨K, hK, hKS⟩
            exact ⟨K, hK, by rw [hKsdiff K hK]; exact hKS⟩
          · rintro ⟨K, hK, hKS⟩
            exact ⟨K, hK, by rw [hKsdiff K hK] at hKS; exact hKS⟩
        · show c.val = ((S \ {v}) ∩ insert v ctx.introduced).card
          rw [hval]; congr 1; ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hxS, hxI⟩
            exact ⟨⟨hxS, fun h => hv (h ▸ hxI)⟩, Or.inr hxI⟩
          · rintro ⟨⟨hxS, hxv⟩, rfl | hxI⟩
            · exact absurd rfl hxv
            · exact ⟨hxS, hxI⟩
        · intro K hK
          refine ⟨Finset.subset_insert v _ |>.trans' (hproc K hK).1, ?_⟩
          rw [hKsdiff K hK]; exact (hproc K hK).2
        · intro x hx
          obtain ⟨hxS, hxf⟩ := Finset.mem_inter.mp hx
          obtain ⟨K, hK, hKS⟩ := hforg x
            (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxS).1, hxf⟩)
          refine ⟨K, hK, ?_⟩
          rw [hKsdiff K hK]; exact hKS
      · -- 选 v，见证 insert v S
        by_cases hB : (insert v c.A).card ≤ B
        · rw [if_pos hB] at hc'
          obtain rfl : c' = ⟨insert v c.A, c.F, c.val + 1⟩ :=
            Finset.mem_singleton.mp hc'
          refine ⟨insert v S, ?_, ?_, ?_, ?_, ?_⟩
          · show insert v c.A =
              insert v S ∩ (insert v ctx.introduced \ ctx.forgotten)
            rw [hA]; ext x; simp [hvf]; tauto
          · show c.F = (insert v c.A).filter
              (fun x => ∃ K ∈ ctx.processed, K ∩ insert v S = {x})
            rw [hF]; ext x
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hx, K, hK, hKS⟩
              refine ⟨Or.inr hx, K, hK, ?_⟩
              rw [hKinsert K hK]; exact hKS
            · rintro ⟨rfl | hx, K, hK, hKS⟩
              ·
                exfalso
                have : x ∈ K ∩ insert x S := by rw [hKS]; simp
                exact hvK K hK (Finset.mem_inter.mp this).1
              · refine ⟨hx, K, hK, ?_⟩
                rw [hKinsert K hK] at hKS; exact hKS
          · show c.val + 1 = (insert v S ∩ insert v ctx.introduced).card
            rw [hval]
            have : insert v S ∩ insert v ctx.introduced
                = insert v (S ∩ ctx.introduced) := by
              ext x; simp; tauto
            rw [this, Finset.card_insert_of_notMem]
            simp [hv]
          · intro K hK
            refine ⟨Finset.subset_insert v _ |>.trans' (hproc K hK).1, ?_⟩
            rw [hKinsert K hK]; exact (hproc K hK).2
          · intro x hx
            obtain ⟨hxS, hxf⟩ := Finset.mem_inter.mp hx
            have hxS' : x ∈ S := by
              rcases Finset.mem_insert.mp hxS with rfl | h
              · exact absurd hxf hvf
              · exact h
            obtain ⟨K, hK, hKS⟩ := hforg x (Finset.mem_inter.mpr ⟨hxS', hxf⟩)
            refine ⟨K, hK, ?_⟩
            rw [hKinsert K hK]; exact hKS
        · rw [if_neg hB] at hc'; simp at hc'
  | clique K =>
      obtain ⟨hKsub, hKnew⟩ := he
      have hKS : K ∩ S = K ∩ c.A := by
        rw [hA]; ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxK, hxS⟩
          exact ⟨hxK, hxS, Finset.mem_sdiff.mp (hKsub hxK)⟩
        · rintro ⟨hxK, hxS, -⟩; exact ⟨hxK, hxS⟩
      simp only [step] at hc'
      by_cases hhit : (K ∩ c.A).Nonempty
      · rw [if_pos hhit] at hc'
        obtain rfl : c' = ⟨c.A,
            c.F ∪ (if (K ∩ c.A).card = 1 then K ∩ c.A else ∅), c.val⟩ :=
          Finset.mem_singleton.mp hc'
        refine ⟨S, hA, ?_, hval, ?_, ?_⟩
        · show c.F ∪ (if (K ∩ c.A).card = 1 then K ∩ c.A else ∅) =
            c.A.filter (fun x => ∃ K' ∈ insert K ctx.processed, K' ∩ S = {x})
          rw [flag_update hF hKS hhit]
        · intro K' hK'
          rcases Finset.mem_insert.mp hK' with rfl | hK'
          · exact ⟨fun x hx => (Finset.mem_sdiff.mp (hKsub hx)).1,
              hKS ▸ hhit⟩
          · exact hproc K' hK'
        · intro x hx
          obtain ⟨K', hK', hKS'⟩ := hforg x hx
          exact ⟨K', Finset.mem_insert_of_mem hK', hKS'⟩
      · rw [if_neg hhit] at hc'; simp at hc'
  | forget v =>
      have hv : v ∈ ctx.introduced \ ctx.forgotten := he
      simp only [step] at hc'
      by_cases hbad : v ∈ c.A ∧ v ∉ c.F
      · rw [if_pos hbad] at hc'; simp at hc'
      · rw [if_neg hbad] at hc'
        obtain rfl : c' = ⟨c.A \ {v}, c.F \ {v}, c.val⟩ :=
          Finset.mem_singleton.mp hc'
        refine ⟨S, ?_, ?_, hval, hproc, ?_⟩
        · show c.A \ {v} = S ∩ (ctx.introduced \ insert v ctx.forgotten)
          rw [hA]; ext x; simp; tauto
        · show c.F \ {v} = (c.A \ {v}).filter
            (fun x => ∃ K ∈ ctx.processed, K ∩ S = {x})
          rw [hF]; ext x; simp; tauto
        · intro x hx
          obtain ⟨hxS, hxf⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_insert.mp hxf with rfl | hxf
          · -- v ∈ S 且活跃，故 v ∈ A，进而 v ∈ F，有私有团
            have hvA : x ∈ c.A := by
              rw [hA]; exact Finset.mem_inter.mpr ⟨hxS, hv⟩
            have hvF : x ∈ c.F := by
              by_contra h; exact hbad ⟨hvA, h⟩
            rw [hF] at hvF
            exact (Finset.mem_filter.mp hvF).2
          · exact hforg x (Finset.mem_inter.mpr ⟨hxS, hxf⟩)

/-- DP 可靠性：可达状态都有见证集。 -/
theorem dpFrom_sound {B : ℕ} {ctx : Ctx V}
    (hctx : ctx.forgotten ⊆ ctx.introduced)
    {configs : Finset (Config V)} {evs : List (Event V)}
    (hsweep : SweepFrom ctx evs)
    (hcfg : ∀ c ∈ configs, ∃ S, Good ctx S c) :
    ∀ c ∈ dpFrom B configs evs, ∃ S, Good (ctxAfterList ctx evs) S c := by
  induction evs generalizing ctx configs with
  | nil => exact hcfg
  | cons e evs ih =>
      rw [dpFrom_cons]
      have hctx' : (ctxAfter ctx e).forgotten ⊆ (ctxAfter ctx e).introduced := by
        cases e with
        | intro v => exact fun x hx => Finset.mem_insert_of_mem (hctx hx)
        | clique K => exact hctx
        | forget v =>
            have hv : v ∈ ctx.introduced \ ctx.forgotten := hsweep.1
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact (Finset.mem_sdiff.mp hv).1
            · exact hctx hx
      have hsweep' : SweepFrom (ctxAfter ctx e) evs := sweepFrom_tail hsweep
      have hcfg' : ∀ c ∈ configs.biUnion (step B e),
          ∃ S, Good (ctxAfter ctx e) S c := by
        intro c hc
        obtain ⟨c₀, hc₀, hc'⟩ := Finset.mem_biUnion.mp hc
        obtain ⟨S, hS⟩ := hcfg c₀ hc₀
        exact step_sound hctx hS (sweepFrom_precondition hsweep) hc'
      have := ih hctx' hsweep' hcfg'
      have hlist : ctxAfterList ctx (e :: evs) =
          ctxAfterList (ctxAfter ctx e) evs := rfl
      rwa [hlist]

/-- 事件列中处理过的团。 -/
def cliqueSet : List (Event V) → Finset (Finset V)
  | [] => ∅
  | .clique K :: evs => insert K (cliqueSet evs)
  | _ :: evs => cliqueSet evs

/-- 沿途活跃界：每个中间上下文中 S 的活跃部分至多 B。 -/
def BoundAlong (S : Finset V) (B : ℕ) (ctx : Ctx V) : List (Event V) → Prop
  | [] => (S ∩ (ctx.introduced \ ctx.forgotten)).card ≤ B
  | e :: evs => (S ∩ (ctx.introduced \ ctx.forgotten)).card ≤ B ∧
      BoundAlong S B (ctxAfter ctx e) evs

theorem boundAlong_head {S : Finset V} {B : ℕ} {ctx : Ctx V}
    {evs : List (Event V)} (h : BoundAlong S B ctx evs) :
    (S ∩ (ctx.introduced \ ctx.forgotten)).card ≤ B := by
  cases evs with
  | nil => exact h
  | cons e evs => exact h.1

/-- 私有团先于遗忘出现。 -/
def PrivBefore (S : Finset V) (ctx : Ctx V) : List (Event V) → Prop
  | [] => True
  | .forget v :: evs =>
      (v ∈ S → ∃ K ∈ ctx.processed, K ∩ S = {v}) ∧
        PrivBefore S (ctxAfter ctx (.forget v)) evs
  | e :: evs => PrivBefore S (ctxAfter ctx e) evs

/-- 单步完备性：精确状态转移到下一步精确状态。 -/
theorem step_exact {B : ℕ} {ctx : Ctx V} {S : Finset V}
    (hproc : ∀ K ∈ ctx.processed, K ⊆ ctx.introduced)
    (hctx : ctx.forgotten ⊆ ctx.introduced)
    {e : Event V} (he : EventPre ctx e)
    (hbound : (S ∩ ((ctxAfter ctx e).introduced \
      (ctxAfter ctx e).forgotten)).card ≤ B)
    (hhit : ∀ K, e = .clique K → (K ∩ S).Nonempty)
    (hpriv : ∀ v, e = .forget v → v ∈ S →
      ∃ K ∈ ctx.processed, K ∩ S = {v}) :
    exactConfig (ctxAfter ctx e) S ∈ step B e (exactConfig ctx S) := by
  cases e with
  | intro v =>
      have hv : v ∉ ctx.introduced := he
      have hvf : v ∉ ctx.forgotten := fun h => hv (hctx h)
      by_cases hvS : v ∈ S
      · -- 选 v
        have hA' : S ∩ (insert v ctx.introduced \ ctx.forgotten) =
            insert v (S ∩ (ctx.introduced \ ctx.forgotten)) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hxS, rfl | hxI, hxf⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxS, hxI, hxf⟩
          · rintro (rfl | ⟨hxS, hxI, hxf⟩)
            · exact ⟨hvS, Or.inl rfl, hvf⟩
            · exact ⟨hxS, Or.inr hxI, hxf⟩
        have hF' : (S ∩ (insert v ctx.introduced \ ctx.forgotten)).filter
              (fun x => ∃ K ∈ ctx.processed, K ∩ S = {x}) =
            (S ∩ (ctx.introduced \ ctx.forgotten)).filter
              (fun x => ∃ K ∈ ctx.processed, K ∩ S = {x}) := by
          rw [hA']; ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, K, hK, hKS⟩
            · exfalso
              have hmem : x ∈ K ∩ S := by rw [hKS]; simp
              exact hv ((hproc K hK) (Finset.mem_inter.mp hmem).1)
            · exact ⟨hx, K, hK, hKS⟩
          · rintro ⟨hx, K, hK, hKS⟩
            exact ⟨Or.inr hx, K, hK, hKS⟩
        have hval' : (S ∩ insert v ctx.introduced).card =
            (S ∩ ctx.introduced).card + 1 := by
          have h : S ∩ insert v ctx.introduced =
              insert v (S ∩ ctx.introduced) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hxS, rfl | hxI⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxS, hxI⟩
            · rintro (rfl | ⟨hxS, hxI⟩)
              · exact ⟨hvS, Or.inl rfl⟩
              · exact ⟨hxS, Or.inr hxI⟩
          rw [h, Finset.card_insert_of_notMem]
          simp [hv]
        have hcfg : exactConfig (ctxAfter ctx (.intro v)) S =
            ⟨insert v (exactConfig ctx S).A, (exactConfig ctx S).F,
              (exactConfig ctx S).val + 1⟩ :=
          Config.ext hA' hF' hval'
        have hB : (insert v (exactConfig ctx S).A).card ≤ B := by
          have : (insert v (exactConfig ctx S).A) =
              S ∩ (insert v ctx.introduced \ ctx.forgotten) := hA'.symm
          rw [this]; exact hbound
        rw [hcfg]
        simp only [step, Finset.mem_union, Finset.mem_singleton]
        exact Or.inr (by rw [if_pos hB]; simp)
      · -- 不选 v
        have hA' : S ∩ (insert v ctx.introduced \ ctx.forgotten) =
            S ∩ (ctx.introduced \ ctx.forgotten) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hxS, rfl | hxI, hxf⟩
            · exact absurd hxS hvS
            · exact ⟨hxS, hxI, hxf⟩
          · rintro ⟨hxS, hxI, hxf⟩
            exact ⟨hxS, Or.inr hxI, hxf⟩
        have hval' : (S ∩ insert v ctx.introduced).card =
            (S ∩ ctx.introduced).card := by
          congr 1; ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxS, rfl | hxI⟩
            · exact absurd hxS hvS
            · exact ⟨hxS, hxI⟩
          · rintro ⟨hxS, hxI⟩; exact ⟨hxS, Or.inr hxI⟩
        have hcfg : exactConfig (ctxAfter ctx (.intro v)) S =
            exactConfig ctx S :=
          Config.ext hA' (by
            show (S ∩ (insert v ctx.introduced \ ctx.forgotten)).filter
                (fun x => ∃ K ∈ ctx.processed, K ∩ S = {x}) =
              (S ∩ (ctx.introduced \ ctx.forgotten)).filter
                (fun x => ∃ K ∈ ctx.processed, K ∩ S = {x})
            rw [hA']) hval'
        rw [hcfg]
        simp [step]
  | clique K =>
      obtain ⟨hKsub, -⟩ := he
      have hKS : K ∩ S = K ∩ (exactConfig ctx S).A := by
        show K ∩ S = K ∩ (S ∩ (ctx.introduced \ ctx.forgotten))
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxK, hxS⟩
          exact ⟨hxK, hxS, Finset.mem_sdiff.mp (hKsub hxK)⟩
        · rintro ⟨hxK, hxS, -⟩; exact ⟨hxK, hxS⟩
      have hhit' : (K ∩ (exactConfig ctx S).A).Nonempty :=
        hKS ▸ hhit K rfl
      have hcfg : exactConfig (ctxAfter ctx (.clique K)) S =
          ⟨(exactConfig ctx S).A,
            (exactConfig ctx S).F ∪
              (if (K ∩ (exactConfig ctx S).A).card = 1
                then K ∩ (exactConfig ctx S).A else ∅),
            (exactConfig ctx S).val⟩ :=
        Config.ext rfl (flag_update rfl hKS hhit') rfl
      rw [hcfg]
      simp only [step]
      rw [if_pos hhit']
      simp
  | forget v =>
      have hv : v ∈ ctx.introduced \ ctx.forgotten := he
      have hA' : S ∩ (ctx.introduced \ insert v ctx.forgotten) =
          (S ∩ (ctx.introduced \ ctx.forgotten)) \ {v} := by
        ext x; simp; tauto
      have hF' : (S ∩ (ctx.introduced \ insert v ctx.forgotten)).filter
            (fun x => ∃ K ∈ ctx.processed, K ∩ S = {x}) =
          ((S ∩ (ctx.introduced \ ctx.forgotten)).filter
            (fun x => ∃ K ∈ ctx.processed, K ∩ S = {x})) \ {v} := by
        rw [hA']; ext x; simp; tauto
      have hcfg : exactConfig (ctxAfter ctx (.forget v)) S =
          ⟨(exactConfig ctx S).A \ {v}, (exactConfig ctx S).F \ {v},
            (exactConfig ctx S).val⟩ :=
        Config.ext hA' hF' rfl
      have hgood : ¬ (v ∈ (exactConfig ctx S).A ∧
          v ∉ (exactConfig ctx S).F) := by
        rintro ⟨hvA, hvF⟩
        apply hvF
        have hvS : v ∈ S := (Finset.mem_inter.mp hvA).1
        exact Finset.mem_filter.mpr ⟨hvA, hpriv v rfl hvS⟩
      rw [hcfg]
      simp only [step]
      rw [if_neg hgood]
      simp

theorem boundAlong_tail {S : Finset V} {B : ℕ} {ctx : Ctx V}
    {e : Event V} {evs : List (Event V)}
    (h : BoundAlong S B ctx (e :: evs)) :
    BoundAlong S B (ctxAfter ctx e) evs := h.2

theorem privBefore_tail {S : Finset V} {ctx : Ctx V}
    {e : Event V} {evs : List (Event V)}
    (h : PrivBefore S ctx (e :: evs)) :
    PrivBefore S (ctxAfter ctx e) evs := by
  cases e with
  | intro v => exact h
  | clique K => exact h
  | forget v => exact h.2

theorem cliqueSet_subset_cons (e : Event V) (evs : List (Event V)) :
    cliqueSet evs ⊆ cliqueSet (e :: evs) := by
  cases e with
  | intro v => exact Finset.Subset.refl _
  | clique K => exact Finset.subset_insert K _
  | forget v => exact Finset.Subset.refl _

/-- DP 完备性：满足活跃界与私有团条件的 S 全程存活。 -/
theorem dpFrom_complete {B : ℕ} {ctx : Ctx V} {S : Finset V}
    (hctx : ctx.forgotten ⊆ ctx.introduced)
    {evs : List (Event V)} (hsweep : SweepFrom ctx evs)
    (hbound : BoundAlong S B ctx evs)
    (hpriv : PrivBefore S ctx evs)
    (hhit : ∀ K ∈ cliqueSet evs, (K ∩ S).Nonempty)
    (hproc : ∀ K ∈ ctx.processed, K ⊆ ctx.introduced ∧ (K ∩ S).Nonempty)
    (hforg : ∀ v ∈ S ∩ ctx.forgotten,
      ∃ K ∈ ctx.processed, K ∩ S = {v}) :
    exactConfig (ctxAfterList ctx evs) S ∈
      dpFrom B {exactConfig ctx S} evs := by
  induction evs generalizing ctx with
  | nil => simp [dpFrom, ctxAfterList]
  | cons e evs ih =>
      rw [dpFrom_cons]
      have he := sweepFrom_precondition hsweep
      have hstep : exactConfig (ctxAfter ctx e) S ∈
          step B e (exactConfig ctx S) := by
        apply step_exact (fun K hK => (hproc K hK).1) hctx he
        · exact boundAlong_head (boundAlong_tail hbound)
        · intro K rfl
          apply hhit
          simp [cliqueSet]
        · intro v rfl hvS
          exact hpriv.1 hvS
      have hsub : ({exactConfig (ctxAfter ctx e) S} :
            Finset (Config V)) ⊆
          ({exactConfig ctx S} : Finset (Config V)).biUnion (step B e) := by
        intro c hc
        obtain rfl : c = exactConfig (ctxAfter ctx e) S :=
          Finset.mem_singleton.mp hc
        exact Finset.mem_biUnion.mpr
          ⟨exactConfig ctx S, Finset.mem_singleton_self _, hstep⟩
      have hctx' : (ctxAfter ctx e).forgotten ⊆
          (ctxAfter ctx e).introduced := by
        cases e with
        | intro v => exact fun x hx => Finset.mem_insert_of_mem (hctx hx)
        | clique K => exact hctx
        | forget v =>
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact (Finset.mem_sdiff.mp he).1
            · exact hctx hx
      have hproc' : ∀ K ∈ (ctxAfter ctx e).processed,
          K ⊆ (ctxAfter ctx e).introduced ∧ (K ∩ S).Nonempty := by
        intro K hK
        cases e with
        | intro v =>
            obtain ⟨h1, h2⟩ := hproc K hK
            exact ⟨Finset.Subset.trans h1 (Finset.subset_insert v _), h2⟩
        | clique K₀ =>
            rcases Finset.mem_insert.mp hK with rfl | hK
            · exact ⟨fun x hx => (Finset.mem_sdiff.mp (he.1 hx)).1,
                hhit K (by simp [cliqueSet])⟩
            · exact hproc K hK
        | forget v => exact hproc K hK
      have hforg' : ∀ v ∈ S ∩ (ctxAfter ctx e).forgotten,
          ∃ K ∈ (ctxAfter ctx e).processed, K ∩ S = {v} := by
        intro v hv
        cases e with
        | intro w => exact hforg v hv
        | clique K =>
            obtain ⟨K', hK', hKS'⟩ := hforg v hv
            exact ⟨K', Finset.mem_insert_of_mem hK', hKS'⟩
        | forget w =>
            obtain ⟨hvS, hvf⟩ := Finset.mem_inter.mp hv
            rcases Finset.mem_insert.mp hvf with rfl | hvf
            · exact hpriv.1 hvS
            · exact hforg v (Finset.mem_inter.mpr ⟨hvS, hvf⟩)
      have := ih hctx' (sweepFrom_tail hsweep) (boundAlong_tail hbound)
        (privBefore_tail hpriv)
        (fun K hK => hhit K (cliqueSet_subset_cons e evs hK))
        hproc' hforg'
      have hlist : ctxAfterList ctx (e :: evs) =
          ctxAfterList (ctxAfter ctx e) evs := rfl
      rw [hlist]
      exact dpFrom_mono B hsub evs this

/-- 可达状态满足活跃界与 F ⊆ A。 -/
theorem dpFrom_config_bound {B : ℕ} {configs : Finset (Config V)}
    (hcfg : ∀ c ∈ configs, c.A.card ≤ B ∧ c.F ⊆ c.A)
    (evs : List (Event V)) :
    ∀ c ∈ dpFrom B configs evs, c.A.card ≤ B ∧ c.F ⊆ c.A := by
  induction evs generalizing configs with
  | nil => exact hcfg
  | cons e evs ih =>
      rw [dpFrom_cons]
      apply ih
      intro c hc
      obtain ⟨c₀, hc₀, hc'⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨hcard, hFA⟩ := hcfg c₀ hc₀
      cases e with
      | intro v =>
          simp only [step, Finset.mem_union, Finset.mem_singleton] at hc'
          rcases hc' with rfl | hc'
          · exact ⟨hcard, hFA⟩
          · by_cases hB : (insert v c₀.A).card ≤ B
            · rw [if_pos hB] at hc'
              obtain rfl : c = ⟨insert v c₀.A, c₀.F, c₀.val + 1⟩ :=
                Finset.mem_singleton.mp hc'
              exact ⟨hB, Finset.Subset.trans hFA (Finset.subset_insert v _)⟩
            · rw [if_neg hB] at hc'; simp at hc'
      | clique K =>
          simp only [step] at hc'
          by_cases hhit : (K ∩ c₀.A).Nonempty
          · rw [if_pos hhit] at hc'
            obtain rfl : c = ⟨c₀.A, c₀.F ∪
                (if (K ∩ c₀.A).card = 1 then K ∩ c₀.A else ∅), c₀.val⟩ :=
              Finset.mem_singleton.mp hc'
            refine ⟨hcard, Finset.union_subset hFA ?_⟩
            split
            · exact Finset.inter_subset_right
            · exact Finset.empty_subset _
          · rw [if_neg hhit] at hc'; simp at hc'
      | forget v =>
          simp only [step] at hc'
          by_cases hbad : v ∈ c₀.A ∧ v ∉ c₀.F
          · rw [if_pos hbad] at hc'; simp at hc'
          · rw [if_neg hbad] at hc'
            obtain rfl : c = ⟨c₀.A \ {v}, c₀.F \ {v}, c₀.val⟩ :=
              Finset.mem_singleton.mp hc'
            exact ⟨le_trans (Finset.card_le_card Finset.sdiff_subset) hcard,
              Finset.sdiff_subset_sdiff hFA (Finset.Subset.refl _)⟩

/-- 状态 (A,F)（F⊆A、|A|≤B）的个数至多 Σ_{i≤B} C(n,i)2^i。 -/
theorem card_states_le (B : ℕ) :
    (Finset.univ.filter (fun p : Finset V × Finset V =>
      p.2 ⊆ p.1 ∧ p.1.card ≤ B)).card ≤
      ∑ i ∈ Finset.range (B + 1), Nat.choose (Fintype.card V) i * 2 ^ i := by
  have himage : Finset.univ.filter (fun p : Finset V × Finset V =>
        p.2 ⊆ p.1 ∧ p.1.card ≤ B) =
      ((Finset.univ.filter (fun A : Finset V => A.card ≤ B)).sigma
        (fun A => A.powerset)).image (fun q => (q.1, q.2)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_sigma, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨p.1, p.2⟩, ⟨hcard, hsub⟩, rfl⟩
    · rintro ⟨⟨A, F⟩, ⟨hcard, hsub⟩, rfl⟩
      exact ⟨hsub, hcard⟩
  rw [himage]
  calc (((Finset.univ.filter (fun A : Finset V => A.card ≤ B)).sigma
          (fun A => A.powerset)).image (fun q => (q.1, q.2))).card
      ≤ ((Finset.univ.filter (fun A : Finset V => A.card ≤ B)).sigma
          (fun A => A.powerset)).card := Finset.card_image_le
    _ = ∑ A ∈ Finset.univ.filter (fun A : Finset V => A.card ≤ B),
          2 ^ A.card := by
        rw [Finset.card_sigma]
        apply Finset.sum_congr rfl
        intro A _
        rw [Finset.card_powerset]
    _ = ∑ i ∈ Finset.range (B + 1),
          ∑ A ∈ Finset.powersetCard i (Finset.univ : Finset V),
            2 ^ A.card := by
        have hset : Finset.univ.filter (fun A : Finset V => A.card ≤ B) =
            (Finset.range (B + 1)).biUnion
              (fun i => Finset.powersetCard i (Finset.univ : Finset V)) := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
          constructor
          · intro h
            exact ⟨A.card, Nat.lt_succ_of_le h, Finset.subset_univ A, rfl⟩
          · rintro ⟨i, hi, -, rfl⟩
            exact Nat.le_of_lt_succ hi
        rw [hset, Finset.sum_biUnion (by
          intro i _ j _ hij
          apply Finset.disjoint_left.mpr
          intro A hA hA'
          rw [Finset.mem_powersetCard] at hA hA'
          exact hij (hA.2.symm.trans hA'.2))]
    _ = ∑ i ∈ Finset.range (B + 1),
          Nat.choose (Fintype.card V) i * 2 ^ i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_congr rfl (g := fun _ => 2 ^ i) (by
          intro A hA
          rw [Finset.mem_powersetCard] at hA
          rw [hA.2]), Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, smul_eq_mul]

end UpperCliqueTransversal
