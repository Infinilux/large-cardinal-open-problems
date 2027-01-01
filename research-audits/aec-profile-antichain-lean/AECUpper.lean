module

public import AECProfile
public import Mathlib.Data.Set.Countable
public import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic

@[expose] public section
open Set Cardinal
namespace AECProfile
universe u v
variable {M : Type u} [AddCommGroup M]

def ae_pure (A B : AddSubgroup M) : Prop :=
  A ≤ B ∧ ∀ a ∈ A, ∀ q, ae_div B q a → ae_div A q a

theorem ae_pure_between {A B C : AddSubgroup M} (h : ae_pure A C) (hAB : A ≤ B) (hBC : B ≤ C) :
    ae_pure A B :=
  ⟨hAB,fun a ha q hd => h.2 a ha q (ae_div_mono hBC hd)⟩

theorem ae_pure_union {ι : Type v} [Nonempty ι] {C : ι → AddSubgroup M} {B : AddSubgroup M}
    (d : Directed (· ≤ ·) C) (h : ∀ i, ae_pure (C i) B) : ae_pure (⨆ i,C i) B := by
  refine ⟨iSup_le fun i => (h i).1,?_⟩
  intro a ha q hd
  obtain ⟨i,hi⟩ := (AddSubgroup.mem_iSup_of_directed d).mp ha
  exact ae_div_mono (le_iSup C i) ((h i).2 a hi q hd)

theorem ae_countable_hull (B : AddSubgroup M) (X : Set M) (hX : X.Countable) (hXB : X ⊆ B) :
    ∃ C : AddSubgroup M, X ⊆ C ∧ (C : Set M).Countable ∧ ae_pure C B := by
  obtain ⟨C,hXC,hc,hCB,hdiv⟩ := ae_small_pure_in B X hXB
  refine ⟨C,hXC,?_,hCB,hdiv⟩
  exact mk_le_aleph0_iff.mp (hc.trans (max_le (mk_le_aleph0_iff.mpr hX) le_rfl))

/-- 交替纯闭包：C 在 B 中纯，且 A∩C 在 A 中纯；二者同时可数。 -/
theorem ae_pair_hull {A B : AddSubgroup M} (hAB : A ≤ B) (X : Set M)
    (hX : X.Countable) (hXB : X ⊆ B) :
    ∃ C : AddSubgroup M, X ⊆ C ∧ (C : Set M).Countable ∧
      ae_pure C B ∧ ae_pure (A ⊓ C) A := by
  classical
  let I := {C : AddSubgroup M // (C : Set M).Countable ∧ ae_pure C B}
  obtain ⟨C₀,h₀,hc₀,hp₀⟩ := ae_countable_hull B X hX hXB
  have step (C : I) : ∃ D : I, C.1 ≤ D.1 ∧
      ∃ E : AddSubgroup M, A ⊓ C.1 ≤ E ∧ ae_pure E A ∧ E ≤ D.1 := by
    obtain ⟨E,hCE,hEc,hEA⟩ := ae_countable_hull A (A ⊓ C.1 : AddSubgroup M)
      (C.2.1.mono inf_le_right) inf_le_left
    obtain ⟨D,hD,hDc,hDB⟩ := ae_countable_hull B ((C.1 : Set M) ∪ E)
      (C.2.1.union hEc) (union_subset C.2.2.1 (hEA.1.trans hAB))
    exact ⟨⟨D,hDc,hDB⟩,fun a ha => hD (Or.inl ha),
      E,hCE,hEA,fun a ha => hD (Or.inr ha)⟩
  choose f hf using step
  let F : ℕ → I := Nat.rec ⟨C₀,hc₀,hp₀⟩ fun _ C => f C
  let C (n : ℕ) := (F n).1
  have hm : Monotone C := monotone_nat_of_le_succ (fun n => (hf (F n)).1)
  have hd : Directed (· ≤ ·) C := hm.directed_le
  let U := ⨆ n,C n
  have hUB : ae_pure U B := ae_pure_union hd (fun n => (F n).2.2)
  refine ⟨U,fun a ha => le_iSup C 0 (h₀ ha),?_,hUB,inf_le_left,?_⟩
  · rw [show (U : Set M) = ⋃ n,(C n : Set M) by exact AddSubgroup.coe_iSup_of_directed hd]
    exact countable_iUnion fun n => (F n).2.1
  · intro a ha q hq
    obtain ⟨n,hn⟩ := (AddSubgroup.mem_iSup_of_directed hd).mp ha.2
    obtain ⟨E,hCE,hEA,hED⟩ := (hf (F n)).2
    obtain ⟨x,hx,e⟩ := hEA.2 a (hCE ⟨ha.1,hn⟩) q hq
    exact ⟨x,⟨hEA.1 hx,le_iSup C (n+1) (hED hx)⟩,e⟩

/-- 任意两个纯性之下 AEC 的反包含只需检验可数子群对。 -/
theorem ae_countable_order (R T : AECLower.{u}) :
    ae_le R T ↔ ∀ (M : Type u) [AddCommGroup M] (A B : AddSubgroup M),
      (B : Set M).Countable → T.r A B → R.r A B := by
  constructor
  · intro h M _ A B _ hab; exact h M A B hab
  · intro H M _ A B hAB
    let I := {C : AddSubgroup M // (C : Set M).Countable ∧ ae_pure C B ∧ ae_pure (A ⊓ C) A}
    have hHull (X : Set M) (hc : X.Countable) (hXB : X ⊆ B) :
        ∃ i : I, X ⊆ i.1 := by
      obtain ⟨C,h₁,h₂,h₃,h₄⟩ := ae_pair_hull (T.sub hAB) X hc hXB
      exact ⟨⟨C,h₂,h₃,h₄⟩,h₁⟩
    let _ : Nonempty I := ⟨(hHull ∅ countable_empty (empty_subset _)).choose⟩
    let D (i : I) := A ⊓ i.1
    have hd (i j : I) : ∃ k : I, i.1 ≤ k.1 ∧ j.1 ≤ k.1 := by
      obtain ⟨k,hk⟩ := hHull ((i.1 : Set M) ∪ j.1) (i.2.1.union j.2.1)
        (union_subset i.2.2.1.1 j.2.2.1.1)
      exact ⟨k,fun a ha => hk (Or.inl ha),fun a ha => hk (Or.inr ha)⟩
    have hD (i : I) : R.r (D i) B := by
      have t : T.r (D i) B := T.trans (T.pure i.2.2.2.1 i.2.2.2.2) hAB
      have t' : T.r (D i) i.1 := T.coh t inf_le_right (T.pure i.2.2.1.1 i.2.2.1.2)
      exact R.trans (H M _ _ i.2.1 t') (R.pure i.2.2.1.1 i.2.2.1.2)
    have hs (i j : I) (h : i.1 ≤ j.1) : R.r (D i) (D j) :=
      let e := ae_pure_between i.2.2.2 (inf_le_inf_left A h) inf_le_left
      R.pure e.1 e.2
    have hdir : ∀ i j, ∃ k, R.r (D i) (D k) ∧ R.r (D j) (D k) := by
      intro i j; obtain ⟨k,hi,hj⟩ := hd i j; exact ⟨k,hs i k hi,hs j k hj⟩
    have hEq : (⨆ i,D i) = A := by
      apply le_antisymm (iSup_le fun _ => inf_le_left)
      intro a ha
      obtain ⟨i,hi⟩ := hHull {a} (countable_singleton a) (singleton_subset_iff.mpr (T.sub hAB ha))
      exact le_iSup D i ⟨ha,hi (mem_singleton a)⟩
    exact hEq ▸ (R.union D hdir).2 B hD


/-- 可数群对的编码：群的载体、子群载体和加法图。 -/
abbrev AECode := Set ℕ × Set ℕ × Set (ℕ × ℕ × ℕ)

def ae_code (f : M ↪ ℕ) (A : AddSubgroup M) : AECode :=
  (range f,f '' (A : Set M),{t | ∃ x y, (f x,f y,f (x+y)) = t})

theorem ae_code_card : #AECode = (2 : Cardinal.{0}) ^ ℵ₀ := by
  have h : ℵ₀ ≤ (2 : Cardinal.{0}) ^ ℵ₀ := (Cardinal.cantor _).le
  simp only [AECode,mk_prod,mk_set,mk_nat,lift_id,aleph0_mul_aleph0,mul_eq_self h]

/-- 同一码的两个群对子确有加法同构，且保持指定子群。 -/
theorem ae_code_iso {N : Type u} [AddCommGroup N] (f : M ↪ ℕ) (g : N ↪ ℕ)
    (A : AddSubgroup M) (B : AddSubgroup N) (h : ae_code f A = ae_code g B) :
    ∃ e : M ≃+ N, AddSubgroup.map e.toAddMonoidHom A = B := by
  have h₁ : range f = range g := congrArg Prod.fst h
  have h₂ : f '' (A : Set M) = g '' (B : Set N) := congrArg (fun t : AECode => t.2.1) h
  have h₃ := congrArg (fun t : AECode => t.2.2) h
  let e₀ : M ≃ N := (Equiv.ofInjective f f.injective).trans
    ((Equiv.subtypeEquivRight fun x => by rw [h₁]).trans (Equiv.ofInjective g g.injective).symm)
  have H (x : M) : g (e₀ x) = f x := by
    exact Equiv.apply_ofInjective_symm g.injective _
  let e : M ≃+ N :=
    ⟨e₀, by
        intro x y
        have hm : (f x,f y,f (x+y)) ∈ (ae_code f A).2.2 := ⟨x,y,rfl⟩
        rw [h₃] at hm
        obtain ⟨a,b,hab⟩ := hm
        have hxy : g a = f x ∧ g b = f y ∧ g (a+b) = f (x+y) := by simpa using hab
        have e₁ : a = e₀ x := g.injective (hxy.1.trans (H x).symm)
        have e₂ : b = e₀ y := g.injective (hxy.2.1.trans (H y).symm)
        apply g.injective
        change g (e₀ (x+y)) = g (e₀ x + e₀ y)
        rw [H,← e₁,← e₂,hxy.2.2]⟩
  refine ⟨e,?_⟩
  have K (x : M) : e x ∈ B ↔ x ∈ A := by
    constructor
    · intro hx
      have hm : f x ∈ g '' (B : Set N) := ⟨e x,hx,H x⟩
      rw [← h₂] at hm
      obtain ⟨y,hy,he⟩ := hm
      exact (f.injective he) ▸ hy
    · intro hx
      have hm : f x ∈ f '' (A : Set M) := ⟨x,hx,rfl⟩
      rw [h₂] at hm
      obtain ⟨y,hy,he⟩ := hm
      exact (g.injective (he.trans (H x).symm)) ▸ hy
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact ⟨fun ⟨a,ha,he⟩ => (K x).mpr ((e.injective he) ▸ ha),
    fun hx => ⟨x,(K x).mp hx,rfl⟩⟩

/-- 禁止的可数对子表。不同实现在同一个码下不会产生冲突。 -/
def ae_table (R : AECLower.{u}) : Set AECode :=
  {c | ∃ (G : Type u) (i : AddCommGroup G), let _ := i
    ∃ (f : G ↪ ℕ) (A : AddSubgroup G), ae_code f A = c ∧ ¬R.r A (⊤ : AddSubgroup G)}

theorem ae_table_order (R T : AECLower.{u}) : ae_le R T ↔ ae_table R ⊆ ae_table T := by
  constructor
  · intro h c hc
    obtain ⟨G,i,f,A,e,hn⟩ := hc
    let _ := i
    exact ⟨G,i,f,A,e,fun ht => hn (h G A ⊤ ht)⟩
  · intro h
    apply (ae_countable_order R T).mpr
    intro M _ A B hB hT
    by_contra hn
    have hAB := T.sub hT
    have hTr := (T.restrict hAB).mp hT
    have hRr : ¬R.r (AddSubgroup.comap B.subtype A) (⊤ : AddSubgroup B) :=
      fun hr => hn ((R.restrict hAB).mpr hr)
    let _ : Countable B := hB
    obtain ⟨f,hf⟩ := Countable.exists_injective_nat B
    let e : B ↪ ℕ := ⟨f,hf⟩
    have hc : ae_code e (AddSubgroup.comap B.subtype A) ∈ ae_table R :=
      ⟨B,inferInstance,e,_,rfl,hRr⟩
    obtain ⟨G,i,g,C,he,ht⟩ := h hc
    let _ := i
    obtain ⟨j,hj⟩ := ae_code_iso e g (AddSubgroup.comap B.subtype A) C he.symm
    have H := T.iso j (AddSubgroup.comap B.subtype A) ⊤
    rw [hj,AddSubgroup.map_top_of_surjective _ j.surjective] at H
    exact ht (H.mpr hTr)

theorem ae_table_inj : Function.Injective (ae_table.{u}) := by
  intro R T h
  have hRT := (ae_table_order R T).mpr (h ▸ Subset.rfl)
  have hTR := (ae_table_order T R).mpr (h ▸ Subset.rfl)
  have e : @R.r = @T.r := by
    funext M i A B
    exact propext ⟨hTR M A B,hRT M A B⟩
  cases R; cases T; cases e; rfl

/-- 可数对子表给出全格基数上界，与上一模块的反链下界相合。 -/
theorem ae_lattice_card : #(AECLower.{u}) =
    Cardinal.lift ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ ℵ₀)) := by
  apply le_antisymm
  · have h := Cardinal.lift_mk_le_lift_mk_of_injective (ae_table_inj.{u})
    rw [lift_uzero,Cardinal.mk_set,ae_code_card] at h
    exact h
  · obtain ⟨K,_,_,h⟩ := ae_max_antichain.{u}
    rw [← h]
    exact Cardinal.mk_set_le _


/-- 任一严格良序递增链：每个非末端元素的下一步加入一个全新可数对子码。 -/
theorem ae_wellordered_bound {ι : Type v} [LinearOrder ι] [WellFoundedLT ι]
    (F : ι → AECLower.{u})
    (h : ∀ i j, i < j → ae_le (F i) (F j) ∧ ¬ae_le (F j) (F i)) :
    #ι ≤ Cardinal.lift.{v} ((2 : Cardinal.{0}) ^ ℵ₀) := by
  classical
  have hNext (i : ι) (hi : ∃ j, i < j) : ∃ j, i < j ∧ ∀ k, i < k → j ≤ k := by
    obtain ⟨j,hj,hmin⟩ := (wellFounded_lt : WellFounded ((· < ·) : ι → ι → Prop)).has_min (Ioi i) hi
    exact ⟨j,hj,fun k hk => le_of_not_gt (hmin k hk)⟩
  have hCode (i : ι) (hi : ∃ j, i < j) : ∃ c : AECode,
      c ∉ ae_table (F i) ∧ ∀ k, i < k → c ∈ ae_table (F k) := by
    obtain ⟨j,hij,hmin⟩ := hNext i hi
    have H := (h i j hij).2
    rw [ae_table_order] at H
    obtain ⟨c,hcj,hci⟩ := not_subset.mp H
    refine ⟨c,hci,fun k hik => ?_⟩
    rcases eq_or_lt_of_le (hmin k hik) with rfl | hjk
    · exact hcj
    · exact (ae_table_order (F j) (F k)).mp (h j k hjk).1 hcj
  choose g hg using hCode
  let G (i : ι) : Option AECode := if hi : ∃ j, i < j then some (g i hi) else none
  have hne (i j : ι) (hij : i < j) : G i ≠ G j := by
    have hi : ∃ k, i < k := ⟨j,hij⟩
    by_cases hj : ∃ k, j < k
    · rw [show G i = some (g i hi) by simp [G,hi],show G j = some (g j hj) by simp [G,hj]]
      intro e
      exact (hg j hj).1 ((Option.some.inj e) ▸ (hg i hi).2 j hij)
    · simp [G,hi,hj]
  have hG : Function.Injective G := fun i j e => (lt_trichotomy i j).elim
    (fun h => False.elim (hne i j h e)) (fun h => h.elim id (fun h => False.elim (hne j i h e.symm)))
  have e := Cardinal.lift_mk_le_lift_mk_of_injective hG
  have hc : #(Option AECode) = (2 : Cardinal.{0}) ^ ℵ₀ := by
    rw [Cardinal.mk_option,ae_code_card,add_eq_left (Cardinal.cantor _).le]
    exact one_le_aleph0.trans (Cardinal.cantor _).le
  rwa [lift_uzero,hc] at e

end AECProfile
