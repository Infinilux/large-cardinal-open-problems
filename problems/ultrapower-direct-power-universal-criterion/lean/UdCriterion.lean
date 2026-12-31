import Mathlib.ModelTheory.Ultraproducts
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# 超幂嵌入直幂的精确一致判据（整题）

原文 `paper/SharpUltrafilterCriterion.md` 全部结论：
- 主定理三等价（`sharp_completeness`、`initial_ordinals_suffice`）：
  基数 ≤κ 的任意结构超幂可嵌入直幂 ⟺ 序数 λ≤κ 的严格序结构可嵌入
  ⟺ 超滤子 κ⁺-完全（交形式 `FamilyComplete`，与分划/纤维形式等价）。
- 无界情形（`all_iff_principal`）：对一切结构可嵌入 ⟺ 主超滤子。
- 非主超滤子同基数、同二元语言两种结局（`nonprincipal_two_outcomes`）：
  严格序不可嵌入，空关系可嵌入。
- 补充段（`ud_τ_not_induced` 等）：纯等词 ω 上 a=[n]、b=[n+1] 的对换
  带参数 a,b 可定义（`ud_τ_definable`），但不能由 [f]↦[u∘f∘h] 诱导；
  纯等词自同构以 Equiv 编码。原文明确不算 Problem 1 完整回答。

区分：主定理与无界/两结局部分仓库已有（UltrapowerDirectPower.lean），
本次迁移核对并补齐此前缺失的补充段。`ud_τ` 用经典判定故 noncomputable，
非构造实例。无 sorry、无核心结论留作假设。
-/

/-! Teixeira Yago, *Embeddings, ultrapowers and direct powers*, v3, Open Problem 2.
Actual ultrapower quotient and actual pointwise direct power structure. -/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
open scoped Cardinal

namespace UltrapowerDirectPower
universe u v w l₁ l₂
variable {I : Type u} (U : Ultrafilter I)

abbrev UP (A : Type v) := (U : Filter I).Product (fun _ => A)

@[instance_reducible] def DirectStructure (L : Language.{l₁,l₂}) (A : Type*) [L.Structure A] :
    L.Structure (I → A) where
  funMap f x i := funMap f (fun j => x j i)
  RelMap r x := ∀ i, RelMap r (fun j => x j i)

def StrictLanguage : Language.{0,0} :=
  ⟨fun _ => Empty, fun n => PLift (n = 2)⟩

def strictRel : StrictLanguage.Relations 2 := ⟨rfl⟩

@[instance_reducible] def StrictStructure (A : Type*) [LT A] : StrictLanguage.Structure A where
  funMap := fun {_} e => e.elim
  RelMap := fun {n} r x =>
    x ⟨0, by have := r.down; omega⟩ < x ⟨1, by have := r.down; omega⟩

/-- The strict-order relation is interpreted pointwise in direct powers. -/
theorem strict_rel_direct {A : Type v} [LT A] (x : Fin 2 → I → A) :
    @RelMap StrictLanguage (I → A) (letI := StrictStructure A; DirectStructure (I := I) StrictLanguage A) 2 strictRel x ↔
      ∀ i, x 0 i < x 1 i := Iff.rfl

/-- The actual quotient's strict-order relation is eventual strict order. -/
theorem strict_rel_up {A : Type v} [LT A] (f g : I → A) :
    letI := StrictStructure A
    RelMap (M := UP U A) strictRel ![(f : UP U A),(g : UP U A)] ↔ ∀ᶠ i in U, f i < g i := by
  let := StrictStructure A
  have h := relMap_quotient_mk' ((U : Filter I).productSetoid (fun _ : I => A)) strictRel ![f,g]
  have e : (fun i : Fin 2 => (![f,g] i : UP U A)) = ![(f : UP U A),(g : UP U A)] := by
    funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  have hh : (RelMap (M := UP U A) strictRel (fun i : Fin 2 => (![f,g] i : UP U A))) ↔
      ∀ᶠ i in U, f i < g i := h
  exact (congrArg (fun v : Fin 2 → UP U A => RelMap strictRel v) e).symm ▸ hh

/-- A κ^+-complete ultrafilter, in the equivalent partition/fiber form
of the original paper's Proposition 3.2. -/
def FiberComplete (k : Cardinal.{v}) : Prop :=
  ∀ (A : Type v), #A ≤ k → ∀ f : I → A, ∃ a : A, ∀ᶠ i in U, f i = a

/-- Failure at a type A gives a cofinal ultrapower element over some ordinal
with cardinality at most that of A. The least eventual *ordinal bound* avoids
needing a separately chosen minimal cardinal partition. -/
theorem no_fiber_cofinal {A : Type v} (f : I → A)
    (nf : ∀ a : A, ¬ ∀ᶠ i in U, f i = a) :
    ∃ o : Ordinal.{v}, o ≤ (#A).ord ∧ ∃ g : I → o.ToType,
      ∀ x : o.ToType, ∀ᶠ i in U, x < g i := by
  classical
  let e : A ≃ (#A).ord.ToType := Classical.choice (Cardinal.eq.mp (by simp))
  let F : I → Ordinal.{v} := fun i => (Ordinal.ToType.toOrd (e (f i))).val
  let S : Set Ordinal.{v} := {o | ∀ᶠ i in U, F i < o}
  have hF : (#A).ord ∈ S := Filter.Eventually.of_forall fun i => (Ordinal.ToType.toOrd (e (f i))).property
  have Sne : S.Nonempty := ⟨_,hF⟩
  let o := wellFounded_lt.min S Sne
  have op : o ∈ S := wellFounded_lt.min_mem S Sne
  have ob : ∀ x : Ordinal.{v}, x < o → ¬ x ∈ S := by
    intro x hx hxs
    exact (wellFounded_lt.not_lt_min S hxs) hx
  have nfe (x : Ordinal.{v}) : ¬∀ᶠ i in U, F i = x := by
    intro hx
    obtain ⟨i,hi⟩ := hx.exists
    exact nf (f i) (hx.mono fun j hj =>
      e.injective (Ordinal.ToType.mk.symm.injective (Subtype.ext (hj.trans hi.symm))))
  have upper (x : Ordinal.{v}) (hx : x < o) : ∀ᶠ i in U, x < F i := by
    rcases U.em (fun i => x < F i) with h | h
    · exact h
    · exfalso
      have hn : ∀ᶠ i in U, F i ≠ x := Ultrafilter.eventually_not.mpr (nfe x)
      have hh : x ∈ S := (h.and hn).mono fun i hi => lt_of_le_of_ne (le_of_not_gt hi.1) hi.2
      exact ob x hx hh
  have op' : ∀ᶠ i in U, F i < o := op
  obtain ⟨i₀,hi₀⟩ := op'.exists
  let c : o.ToType := Ordinal.ToType.mk ⟨F i₀,hi₀⟩
  let g : I → o.ToType := fun i => if hi : F i < o then
    Ordinal.ToType.mk ⟨F i,hi⟩ else c
  refine ⟨o, ?_, g, ?_⟩
  · exact le_of_not_gt (fun h => ob _ h hF)
  · intro x
    have hx : (Ordinal.ToType.toOrd x).val < o := (Ordinal.ToType.toOrd x).property
    apply (op'.and (upper _ hx)).mono
    intro i hi
    have hgi : Ordinal.ToType.toOrd (g i) = ⟨F i,hi.1⟩ := by simp [g,hi.1]
    apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
    change Ordinal.ToType.toOrd x < Ordinal.ToType.toOrd (g i)
    rw [hgi]
    exact hi.2

/-- The diagonal into the actual ultrapower. -/
def diag (A : Type v) (a : A) : UP U A := ((fun _ : I => a) : I → A)

theorem diag_injective (A : Type v) : Function.Injective (diag U A) := by
  intro a b hab
  have h : ∀ᶠ _ : I in U, a = b := Quotient.exact' hab
  exact Filter.Eventually.exists h |>.choose_spec

theorem diag_surj {A : Type v} (hf : ∀ f : I → A, ∃ a, ∀ᶠ i in U, f i = a) :
    Function.Surjective (diag U A) := by
  intro q
  induction q using Quotient.inductionOn with
  | h f =>
    obtain ⟨a,ha⟩ := hf f
    exact ⟨a, (Quotient.sound' ha).symm⟩

/-- Every element is constant for a complete ultrafilter at this cardinal,
and the inverse diagonal followed by the direct diagonal is a genuine
embedding in every finitary language. -/
theorem fiber_embedding (L : Language.{l₁,l₂}) (A : Type v) [L.Structure A]
    (hf : ∀ f : I → A, ∃ a, ∀ᶠ i in U, f i = a) :
    letI := DirectStructure (I := I) L A
    Nonempty ((UP U A) ↪[L] (I → A)) := by
  classical
  let := DirectStructure (I := I) L A
  let e : A ≃ UP U A := Equiv.ofBijective _ ⟨diag_injective U A,diag_surj U hf⟩
  have de : ∀ a : A, e a = diag U A a := fun _ => rfl
  refine ⟨{ toFun := fun q _ => e.symm q
            inj' := fun x y h => e.symm.injective (by
              obtain ⟨i⟩ : Nonempty I := ⟨(Filter.Eventually.exists (Filter.Eventually.of_forall (f := (U : Filter I)) fun _ => True.intro)).choose⟩
              exact congrFun h i)
            map_fun' := ?_
            map_rel' := ?_ }⟩
  · intro n f x
    have ex : x = fun j => diag U A (e.symm (x j)) := by
      funext j
      exact (e.apply_symm_apply (x j)).symm
    have he : funMap f x = diag U A (funMap f (e.symm ∘ x)) := by
      conv_lhs => rw [ex]
      exact Ultraproduct.funMap_cast f (fun j _ => e.symm (x j))
    funext i
    change e.symm (funMap f x) = funMap f (e.symm ∘ x)
    rw [he, ←de, Equiv.symm_apply_apply]
  · intro n r x
    have ex : x = fun j => diag U A (e.symm (x j)) := by
      funext j; exact (e.apply_symm_apply (x j)).symm
    have he : RelMap r x ↔ RelMap r (e.symm ∘ x) := by
      conv_lhs => rw [ex]
      exact (relMap_quotient_mk' ((U : Filter I).productSetoid (fun _ : I => A)) r
        (fun j _ => e.symm (x j))).trans eventually_const
    change (∀ i : I, RelMap r (e.symm ∘ x)) ↔ RelMap r x
    have ne : Nonempty I := ⟨(Filter.Eventually.exists (Filter.Eventually.of_forall (f := (U : Filter I)) fun _ => True.intro)).choose⟩
    exact ⟨fun h => he.mpr (h ne.some),fun h _ => he.mp h⟩

/-- No embedding into the direct power exists for an ordinal with a cofinal
ultrapower element. Projecting along one coordinate is strictly increasing
on the diagonal but places its entire image below the extra element. -/
theorem ordinal_obstruction (o : Ordinal.{v}) (g : I → o.ToType)
    (cofinal : ∀ x : o.ToType, ∀ᶠ i in U, x < g i) :
    letI := StrictStructure o.ToType
    letI := DirectStructure (I := I) StrictLanguage o.ToType
    IsEmpty ((UP U o.ToType) ↪[StrictLanguage] (I → o.ToType)) := by
  let := StrictStructure o.ToType
  let := DirectStructure (I := I) StrictLanguage o.ToType
  classical
  refine ⟨fun e => ?_⟩
  obtain ⟨i₀,_⟩ := Filter.Eventually.exists (Filter.Eventually.of_forall (f := (U : Filter I)) fun _ => True.intro)
  let h : o.ToType → o.ToType := fun a => e (diag U o.ToType a) i₀
  have mono : StrictMono h := by
    intro a b hab
    have hs := (strict_rel_up U (A := o.ToType) (fun _ => a) (fun _ => b)).mpr (Eventually.of_forall fun _ => hab)
    have he := (e.map_rel strictRel ![diag U o.ToType a,diag U o.ToType b]).mpr hs
    exact (strict_rel_direct _).mp he i₀
  have all (a : o.ToType) : h a < e (g : UP U o.ToType) i₀ := by
    have hs := (strict_rel_up U (A := o.ToType) (fun _ => a) g).mpr (cofinal a)
    have he := (e.map_rel strictRel ![diag U o.ToType a,(g : UP U o.ToType)]).mpr hs
    exact (strict_rel_direct _).mp he i₀
  let x : o.ToType := e (g : UP U o.ToType) i₀
  exact (not_lt_of_ge (mono.le_apply (x := x))) (all x)

/-- Foundation-language embedding property at a fixed cardinality bound. -/
def AllEmbeddings (k : Cardinal.{v}) : Prop :=
  ∀ (L : Language.{0,0}) (A : Type v) [L.Structure A], #A ≤ k →
    letI := DirectStructure (I := I) L A
    Nonempty ((UP U A) ↪[L] (I → A))

/-- Testing only genuine ordinal well-orders in one binary relation
language suffices. -/
def OrdinalEmbeddings (k : Cardinal.{v}) : Prop :=
  ∀ o : Ordinal.{v}, o.card ≤ k →
    letI := StrictStructure o.ToType
    letI := DirectStructure (I := I) StrictLanguage o.ToType
    Nonempty ((UP U o.ToType) ↪[StrictLanguage] (I → o.ToType))

theorem bounded_universal (k : Cardinal.{v}) :
    OrdinalEmbeddings U k ↔ FiberComplete U k := by
  constructor
  · intro h A hA f
    by_contra! hn
    obtain ⟨o,ho,g,hg⟩ := no_fiber_cofinal U f (fun a => Ultrafilter.eventually_not.mp (hn a))
    have hcard : o.card ≤ #A := by simpa using Ordinal.card_le_card ho
    exact (ordinal_obstruction U o g hg).false (Classical.choice (h o (hcard.trans hA)))
  · intro h o ho
    let := StrictStructure o.ToType
    exact fiber_embedding U StrictLanguage o.ToType (h _ (by simpa using ho))

theorem general_universal (k : Cardinal.{v}) :
    AllEmbeddings U k ↔ FiberComplete U k := by
  constructor
  · intro h
    apply (bounded_universal U k).mp
    intro o ho
    let := StrictStructure o.ToType
    exact h StrictLanguage o.ToType (by simpa using ho)
  · intro h L A inst hA
    exact fiber_embedding U L A (h A hA)

/-- Usual κ^+-completeness: intersections of any family of at most κ
members of the ultrafilter are still members. -/
def FamilyComplete (k : Cardinal.{v}) : Prop :=
  ∀ (J : Type v), #J ≤ k → ∀ (p : J → I → Prop),
    (∀ j, ∀ᶠ i in U, p j i) → ∀ᶠ i in U, ∀ j, p j i

theorem complete_iff (k : Cardinal.{v}) :
    FiberComplete U k ↔ FamilyComplete U k := by
  classical
  constructor
  · intro hf J hj p hp
    rcases U.em (fun i => ∀ j, p j i) with h | h
    · exact h
    · exfalso
      have hc : ∀ᶠ i in U, ∃ j, ¬ p j i := h.mono fun _ hh => not_forall.mp hh
      obtain ⟨i₀,h₀⟩ := hc.exists
      obtain ⟨j₀,_⟩ := h₀
      let f : I → J := fun i => if h' : ∃ j, ¬ p j i then Classical.choose h' else j₀
      obtain ⟨j,hj'⟩ := hf J hj f
      have hfalse : ∀ᶠ _ : I in U, False := (hc.and (hj'.and (hp j))).mono fun i hi => by
        have hv : ¬p (f i) i := by
          dsimp [f]; rw [dite_eq_left hi.1]; exact Classical.choose_spec hi.1
        exact hv (hi.2.1.symm ▸ hi.2.2)
      exact hfalse.exists.choose_spec
  · intro h A hA f
    by_contra! hnf
    have hfalse : ∀ᶠ _ : I in U, False :=
      (h A hA (fun a i => f i ≠ a) hnf).mono fun i hi => hi (f i) rfl
    exact hfalse.exists.choose_spec

theorem sharp_completeness (k : Cardinal.{v}) :
    (AllEmbeddings U k ↔ FamilyComplete U k) ∧
    (OrdinalEmbeddings U k ↔ FamilyComplete U k) :=
  ⟨(general_universal U k).trans (complete_iff U k),
    (bounded_universal U k).trans (complete_iff U k)⟩

/-- A nonprincipal ultrafilter already fails on an ordinal of cardinality
at most that of its index set. Principal ultrafilters are handled for
any language and any type, even in independent Lean universes. -/
theorem principal_all (U : Ultrafilter I) (hp : ∃ i, U = pure i)
    (L : Language.{l₁,l₂}) (A : Type v) [L.Structure A] :
    letI := DirectStructure (I := I) L A
    Nonempty ((UP U A) ↪[L] (I → A)) := by
  obtain ⟨i,rfl⟩ := hp
  exact fiber_embedding _ L A (fun f => ⟨f i, by simp⟩)

theorem all_iff_principal :
    (∀ k : Cardinal.{u}, AllEmbeddings U k) ↔ ∃ i, U = pure i := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (general_universal U (#I)).mp (h (#I)) I le_rfl id
    exact ⟨i, Ultrafilter.ext (fun s => by
      rw [Ultrafilter.mem_pure]
      constructor
      · intro hs
        have hh : ∀ᶠ x in U, x ∈ s ∧ x = i := (show ∀ᶠ x in U, x ∈ s from hs).and hi
        obtain ⟨x,hx,he⟩ := hh.exists
        exact he ▸ hx
      · intro hs
        exact hi.mono (fun x hx => by have he : x = i := hx; exact he.symm ▸ hs))⟩
  · intro h k L A inst _
    exact principal_all U h L A

/-- The same nonprincipal ultrafilter also embeds its ultrapower of an
otherwise identical binary relational structure, interpreting the sole
binary predicate as empty. -/
@[instance_reducible] def EmptyRelStructure (A : Type*) : StrictLanguage.Structure A where
  funMap := fun {_} e => e.elim
  RelMap := fun {_} _ _ => False

theorem empty_rel_embedding (A : Type v) :
    letI := EmptyRelStructure A
    letI := DirectStructure (I := I) StrictLanguage A
    Nonempty ((UP U A) ↪[StrictLanguage] (I → A)) := by
  let := EmptyRelStructure A
  let := DirectStructure (I := I) StrictLanguage A
  classical
  refine ⟨{ toEmbedding := @Function.Embedding.quotientOut (I → A) ((U : Filter I).productSetoid (fun _ : I => A))
            map_fun' := fun {_} f _ => f.elim
            map_rel' := ?_ }⟩
  intro n r x
  have e : x = (fun j => ((Quotient.out (s := (U : Filter I).productSetoid (fun _ : I => A)) (x j) : I → A) : UP U A)) := by
    funext j
    exact (Quotient.out_eq (x j)).symm
  have hf : ¬RelMap r x := by
    rw [e]
    have hh := relMap_quotient_mk' ((U : Filter I).productSetoid (fun _ : I => A)) r
      (fun j => Quotient.out (x j))
    exact fun h => by
      have hfalse : ∀ᶠ _ : I in U, False := hh.mp h
      exact hfalse.exists.choose_spec
  have ne : Nonempty I := ⟨(Filter.Eventually.exists (Filter.Eventually.of_forall (f := (U : Filter I)) fun _ => True.intro)).choose⟩
  have hg : ¬ RelMap (M := I → A) r (@Function.Embedding.quotientOut (I → A) ((U : Filter I).productSetoid (fun _ : I => A)) ∘ x) :=
    fun h => h ne.some
  exact iff_of_false hg hf

/-- Same language and same underlying cardinal, opposite outcomes. -/
theorem nonprincipal_two_outcomes (hn : ¬∃ i, U = pure i) :
    ∃ o : Ordinal.{u}, o.card ≤ #I ∧
        (letI := StrictStructure o.ToType
         letI := DirectStructure (I := I) StrictLanguage o.ToType
         IsEmpty ((UP U o.ToType) ↪[StrictLanguage] (I → o.ToType))) ∧
        (letI := EmptyRelStructure o.ToType
         letI := DirectStructure (I := I) StrictLanguage o.ToType
         Nonempty ((UP U o.ToType) ↪[StrictLanguage] (I → o.ToType))) := by
  have hnid : ∀ i : I, ¬∀ᶠ x in U, id x = i := by
    intro i hi
    apply hn
    exact ⟨i, Ultrafilter.ext (fun s => by
      rw [Ultrafilter.mem_pure]
      constructor
      · intro hs
        obtain ⟨x,hx,he⟩ := ((show ∀ᶠ x in U, x ∈ s from hs).and hi).exists
        exact he ▸ hx
      · intro hs
        exact hi.mono (fun x hx => by have he : x = i := hx; exact he.symm ▸ hs))⟩
  obtain ⟨o,ho,g,hg⟩ := no_fiber_cofinal U id hnid
  exact ⟨o,by simpa using Ordinal.card_le_card ho,ordinal_obstruction U o g hg,empty_rel_embedding U o.ToType⟩

/-- Even restricting to ordinals ≤ the initial ordinal κ is enough, in
the exact literal scope of the paper's stated strengthening. -/
def InitialOrdinalEmbeddings (k : Cardinal.{v}) : Prop :=
  ∀ o : Ordinal.{v}, o ≤ k.ord →
    letI := StrictStructure o.ToType
    letI := DirectStructure (I := I) StrictLanguage o.ToType
    Nonempty ((UP U o.ToType) ↪[StrictLanguage] (I → o.ToType))

theorem initial_ordinals_suffice (k : Cardinal.{v}) :
    InitialOrdinalEmbeddings U k ↔ FamilyComplete U k := by
  rw [← complete_iff]
  constructor
  · intro h A hA f
    by_contra! hn
    obtain ⟨o,ho,g,hg⟩ := no_fiber_cofinal U f (fun a => Ultrafilter.eventually_not.mp (hn a))
    exact (ordinal_obstruction U o g hg).false ((h o (ho.trans (Cardinal.ord_le_ord.mpr hA))).some)
  · intro h o ho
    exact (bounded_universal U k).mpr h o (by simpa using Ordinal.card_le_card ho)

/-- The sufficient half is universe-polymorphic in **both** symbol sorts,
so even very large finitary signatures are allowed. -/
theorem complete_any_language (k : Cardinal.{v}) (h : FamilyComplete U k)
    (L : Language.{l₁,l₂}) (A : Type v) [L.Structure A] (hA : #A ≤ k) :
    letI := DirectStructure (I := I) L A
    Nonempty ((UP U A) ↪[L] (I → A)) :=
  fiber_embedding U L A ((complete_iff U k).mpr h A hA)


/-! ## 补充段：Open Problem 1 带参数可定义情形的否定回答

原文补充段（非 Problem 1 的完整回答）：纯等词结构 ω、非主超滤子 `V`，
`a=[n↦n]`、`b=[n↦n+1]` 的对换是带参数 `a,b` 可定义的自同构，
但不能由原文的 `u,h` 诱导映射 `[f]↦[u∘f∘h]` 给出。
纯等词语言的自同构即双射，下以 `Equiv` 加参数定义公式编码。 -/

section Supplement
variable (V : Ultrafilter ℕ) (hV : ¬ ∃ i, V = pure i)

/-- 商类相等即最终相等。 -/
theorem ud_mk_eq {f g : ℕ → ℕ} :
    ((f : UP V ℕ)) = ((g : UP V ℕ)) ↔ ∀ᶠ n in V, f n = g n :=
  Quotient.eq

include hV in
/-- 非主超滤子不含有限集。 -/
theorem ud_finite_not_mem {s : Set ℕ} (hs : s.Finite) : s ∉ V := by
  rcases V.le_cofinite_or_eq_pure with h | h
  · intro hm
    have hcompl : sᶜ ∈ V := h (Filter.mem_cofinite.mpr (by rwa [compl_compl]))
    have hempty : (∅ : Set ℕ) ∈ V := by
      have := Filter.inter_mem hm hcompl
      rwa [Set.inter_compl_self] at this
    exact (by simp : (∅ : Set ℕ) ∉ V) hempty
  · exact absurd h hV

include hV in
/-- 等值集有限的两个代表元给出不同商类。 -/
theorem ud_ne_of_finite {f g : ℕ → ℕ}
    (h : {n | f n = g n}.Finite) : ((f : UP V ℕ)) ≠ ((g : UP V ℕ)) :=
  fun he => ud_finite_not_mem V hV h ((ud_mk_eq V).mp he)

def ud_a : UP V ℕ := ((fun n => n : ℕ → ℕ) : UP V ℕ)
def ud_b : UP V ℕ := ((fun n => n + 1 : ℕ → ℕ) : UP V ℕ)

/-- 外部定义的倍增运算 `D : [f] ↦ [2f]`。 -/
def ud_D : UP V ℕ → UP V ℕ :=
  Quotient.map (fun f n => 2 * f n)
    (fun _ _ h => h.mono fun n hn => congrArg (2 * ·) hn)

theorem ud_D_mk (f : ℕ → ℕ) :
    ud_D V ((f : UP V ℕ)) = (((fun n => 2 * f n) : ℕ → ℕ) : UP V ℕ) := rfl

include hV in
/-- 四个类 `a, b, D a, D b` 两两不同：等值集均有限。 -/
theorem ud_pairwise_ne :
    ud_a V ≠ ud_b V ∧ ud_a V ≠ ud_D V (ud_a V) ∧ ud_a V ≠ ud_D V (ud_b V) ∧
    ud_b V ≠ ud_D V (ud_a V) ∧ ud_b V ≠ ud_D V (ud_b V) ∧
    ud_D V (ud_a V) ≠ ud_D V (ud_b V) := by
  have key : ∀ f g : ℕ → ℕ, (∀ n, f n = g n → n ≤ 1) →
      ((f : UP V ℕ)) ≠ ((g : UP V ℕ)) :=
    fun f g h => ud_ne_of_finite V hV ((Finset.range 2).finite_toSet.subset fun n hn => Finset.mem_range.mpr (by have := h n hn; omega))
  exact ⟨key _ _ (fun n h => by first | omega | (simp only [] at h; omega)), key _ _ (fun n h => by first | omega | (simp only [] at h; omega)),
    key _ _ (fun n h => by first | omega | (simp only [] at h; omega)), key _ _ (fun n h => by first | omega | (simp only [] at h; omega)),
    key _ _ (fun n h => by first | omega | (simp only [] at h; omega)), key _ _ (fun n h => by first | omega | (simp only [] at h; omega))⟩

open Classical in
/-- 对换 `τ`：交换 `a,b`，固定其余（经典判定，故 noncomputable）。 -/
noncomputable def ud_τ : UP V ℕ ≃ UP V ℕ := Equiv.swap (ud_a V) (ud_b V)

theorem ud_τ_a : ud_τ V (ud_a V) = ud_b V := by classical exact Equiv.swap_apply_left _ _
theorem ud_τ_b : ud_τ V (ud_b V) = ud_a V := by classical exact Equiv.swap_apply_right _ _

include hV in
/-- `τ` 固定每个对角元：对角类与 `a,b` 的等值集有限。 -/
theorem ud_τ_diag (m : ℕ) : ud_τ V (diag V ℕ m) = diag V ℕ m := by
  classical
  apply Equiv.swap_apply_of_ne_of_ne
  · exact ud_ne_of_finite V hV
      ((Set.finite_singleton m).subset fun n hn => hn.symm)
  · exact ud_ne_of_finite V hV
      ((Finset.range (m + 1)).finite_toSet.subset fun n hn => Finset.mem_range.mpr (by have h2 : m = n + 1 := hn; omega))

include hV in
/-- `τ` 固定 `D a`（与 `a,b` 均不同）。 -/
theorem ud_τ_Da : ud_τ V (ud_D V (ud_a V)) = ud_D V (ud_a V) := by
  classical
  exact Equiv.swap_apply_of_ne_of_ne (ud_pairwise_ne V hV).2.1.symm
    (ud_pairwise_ne V hV).2.2.2.1.symm

include hV in
/-- `τ` 由带参数 `a,b` 的纯等词公式定义。 -/
theorem ud_τ_definable (x y : UP V ℕ) :
    ud_τ V x = y ↔ (x = ud_a V ∧ y = ud_b V) ∨ (x = ud_b V ∧ y = ud_a V) ∨
      (x ≠ ud_a V ∧ x ≠ ud_b V ∧ y = x) := by
  rcases eq_or_ne x (ud_a V) with rfl | ha
  · rw [ud_τ_a]
    constructor
    · intro h; exact Or.inl ⟨rfl, h.symm⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -, -⟩)
      · exact h.symm
      · exact absurd h (ud_pairwise_ne V hV).1
      · exact absurd rfl h
  · rcases eq_or_ne x (ud_b V) with rfl | hb
    · rw [ud_τ_b]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
      · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩)
        · exact absurd h (ud_pairwise_ne V hV).1.symm
        · exact h.symm
        · exact absurd rfl h
    · classical
      have hτ : ud_τ V x = x := Equiv.swap_apply_of_ne_of_ne ha hb
      rw [hτ]
      constructor
      · intro h; exact Or.inr (Or.inr ⟨ha, hb, h.symm⟩)
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩)
        · exact absurd h ha
        · exact absurd h hb
        · exact h.symm

include hV in
/-- `τ` 不能由任何 `u,h` 经 `[f]↦[u∘f∘h]` 诱导：
固定对角元迫使 `u=id`，诱导映射与 `D` 交换，
但 `τ` 固定 `D a` 而 `D (τ a) = D b ≠ D a`。 -/
theorem ud_τ_not_induced (u h : ℕ → ℕ) :
    ¬ ∀ f : ℕ → ℕ, ud_τ V ((f : UP V ℕ)) =
      (((u ∘ f ∘ h) : ℕ → ℕ) : UP V ℕ) := by
  intro hind
  -- 固定对角元 ⟹ u = id
  have hu : ∀ m, u m = m := by
    intro m
    have he := hind (fun _ => m)
    rw [show ((fun _ => m : ℕ → ℕ) : UP V ℕ) = diag V ℕ m from rfl,
      ud_τ_diag V hV m] at he
    have hev := (ud_mk_eq V).mp he.symm
    obtain ⟨n, hn⟩ := hev.exists
    simpa using hn
  -- τ a = b ⟹ h 最终等于 n+1
  have hh : ∀ᶠ n in V, h n = n + 1 := by
    have he := hind (fun n => n)
    rw [show ((fun n => n : ℕ → ℕ) : UP V ℕ) = ud_a V from rfl, ud_τ_a] at he
    have hev := (ud_mk_eq V).mp he
    exact hev.mono fun n hn => by simp [hu] at hn; omega
  -- τ (D a) = D a，但诱导式给出 [2∘h] = [2(n+1)] ≠ [2n]
  have he := hind (fun n => 2 * n)
  rw [show (((fun n => 2 * n) : ℕ → ℕ) : UP V ℕ) = ud_D V (ud_a V) from rfl,
    ud_τ_Da V hV] at he
  have hev := (ud_mk_eq V).mp he
  have hcontra : ∀ᶠ n in V, (2 : ℕ) * (n + 1) = 2 * n :=
    (hev.and hh).mono fun n hn => by simpa [hu, hn.2] using hn.1
  obtain ⟨n, hn⟩ := hcontra.exists
  omega

end Supplement
end UltrapowerDirectPower
