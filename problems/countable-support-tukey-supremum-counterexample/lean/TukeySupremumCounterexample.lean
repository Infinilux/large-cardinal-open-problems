/-
Formalization of the full ZFC argument of
`problems/countable-support-tukey-supremum-counterexample/PaperProof.md`
in Infinilux/xiaoti-kuangzuo.

For uncountable `X`, `I = [X]^{≤ℵ₀}`, `P = {u : X → ω : supp u ∈ I}`,
`D = I × ω^ω`: `D` is a Tukey supremum of `I` and the family
`{ω^A : A ∈ I}`, but `P ≰_T D`.

Encoding notes (file scope):
* Tukey `P ≤_T Q` is encoded, as in the companion formalization
  `gamified-katotov-tukey-zf/lean/TukeySeparation.lean`, by a monotone
  map `Q → P` with cofinal image.  The paper defines it by a map
  `Q → P` sending cofinal sets to cofinal sets and notes the standard
  equivalence with the unbounded-map form; the equivalence of the two
  definitions is not formalized here.  Under the monotone encoding,
  Step 1 of the paper (monotone replacement) is absorbed into the
  definition, and Steps 2–4 are formalized as written.
* "Supremum" is stated as: `D` is an upper bound for `I` and every
  `ω^A`, and every directed `Q` dominating `I` and every `ω^A`
  dominates `D` (via a countably infinite `A₀ ⊆ X` with
  `ω^{A₀} ≡_T ω^ω` and the finite-product join argument).
* Cylinders `[s]`, `s ∈ ω^{<ω}`, are encoded by pairs
  `(n, s : Fin n → ω)`; good pairs `(n, s, k)` form a countable type.

No `sorry`, no extra axioms.
-/
import Mathlib.Data.Set.Countable
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Group.Support

namespace TukeySupremum

attribute [local instance] Classical.propDecidable

/-- `P ≤_T Q`: a monotone map `Q → P` with cofinal image. -/
def TukeyLE (P Q : Type*) [Preorder P] [Preorder Q] : Prop :=
  ∃ φ : Q → P, Monotone φ ∧ ∀ p : P, ∃ q : Q, p ≤ φ q

theorem TukeyLE.trans {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    (h₁ : TukeyLE P Q) (h₂ : TukeyLE Q R) : TukeyLE P R := by
  obtain ⟨φ, hφm, hφc⟩ := h₁
  obtain ⟨ψ, hψm, hψc⟩ := h₂
  refine ⟨φ ∘ ψ, hφm.comp hψm, fun p => ?_⟩
  obtain ⟨q, hq⟩ := hφc p
  obtain ⟨r, hr⟩ := hψc q
  exact ⟨r, le_trans hq (hφm hr)⟩

variable {X : Type*} [Uncountable X]

/-- The ideal `I = [X]^{≤ℵ₀}` of countable subsets, ordered by inclusion. -/
abbrev IdealX (X : Type*) : Type _ := {A : Set X // A.Countable}

/-- `P = {u : X → ω : supp u countable}`, pointwise order. -/
abbrev SupportProd (X : Type*) : Type _ :=
  {u : X → ℕ // (Function.support u).Countable}

/-- `D = I × ω^ω`. -/
abbrev DProd (X : Type*) : Type _ := IdealX X × (ℕ → ℕ)

/-! ## `D` is an upper bound -/

theorem ideal_le_D : TukeyLE (IdealX X) (DProd X) :=
  ⟨Prod.fst, monotone_fst, fun A => ⟨(A, 0), le_refl A⟩⟩

theorem omega_le_D : TukeyLE (ℕ → ℕ) (DProd X) :=
  ⟨Prod.snd, monotone_snd, fun v => ⟨(⟨∅, Set.countable_empty⟩, v), le_refl v⟩⟩

/-- Every full product `ω^A`, `A ∈ I`, is Tukey below `ω^ω`
(monotone surjection `g ↦ g ∘ j` for an injection `j : A → ω`). -/
theorem fullProd_le_omega (A : IdealX X) : TukeyLE (A.1 → ℕ) (ℕ → ℕ) := by
  haveI : Countable A.1 := A.2.to_subtype
  obtain ⟨j, hj⟩ := Countable.exists_injective_nat A.1
  refine ⟨fun g a => g (j a), fun _ _ h a => h (j a), fun w => ?_⟩
  refine ⟨fun n => if h : ∃ a, j a = n then w h.choose else 0, fun a => ?_⟩
  have hex : ∃ a', j a' = j a := ⟨a, rfl⟩
  show w a ≤ (if h : ∃ a', j a' = j a then w h.choose else 0)
  rw [dif_pos hex, show hex.choose = a from hj hex.choose_spec]

theorem fullProd_le_D (A : IdealX X) : TukeyLE (A.1 → ℕ) (DProd X) :=
  (fullProd_le_omega A).trans omega_le_D

/-! ## `D` is the least upper bound -/

/-- A countably infinite `A₀ ⊆ X` with `ω^ω ≤_T ω^{A₀}`. -/
theorem exists_omega_le_fullProd :
    ∃ A₀ : IdealX X, TukeyLE (ℕ → ℕ) (A₀.1 → ℕ) := by
  haveI : Infinite X := inferInstance
  obtain ⟨f, hf⟩ : ∃ f : ℕ → X, Function.Injective f :=
    ⟨Infinite.natEmbedding X, (Infinite.natEmbedding X).injective⟩
  refine ⟨⟨Set.range f, Set.countable_range f⟩, ?_⟩
  let e : ℕ ≃ Set.range f := Equiv.ofInjective f hf
  refine ⟨fun w n => w (e n), fun _ _ h n => h (e n), fun v => ?_⟩
  exact ⟨fun a => v (e.symm a), fun n => by simp [e]⟩

/-- Join: a directed `Q` dominating `I` and `ω^ω` dominates `D`. -/
theorem D_le_of_dominates {Q : Type*} [Preorder Q] [IsDirected Q (· ≤ ·)]
    (hI : TukeyLE (IdealX X) Q) (hω : TukeyLE (ℕ → ℕ) Q) :
    TukeyLE (DProd X) Q := by
  obtain ⟨φ, hφm, hφc⟩ := hI
  obtain ⟨ψ, hψm, hψc⟩ := hω
  refine ⟨fun q => (φ q, ψ q), fun a b hab => ⟨hφm hab, hψm hab⟩, fun d => ?_⟩
  obtain ⟨q₁, hq₁⟩ := hφc d.1
  obtain ⟨q₂, hq₂⟩ := hψc d.2
  obtain ⟨q, hq₁', hq₂'⟩ := IsDirected.directed (r := (· ≤ ·)) q₁ q₂
  exact ⟨q, le_trans hq₁ (hφm hq₁'), le_trans hq₂ (hψm hq₂')⟩

/-- `D` is a Tukey supremum of `I` and `{ω^A : A ∈ I}`. -/
theorem D_is_supremum :
    TukeyLE (IdealX X) (DProd X) ∧
    (∀ A : IdealX X, TukeyLE (A.1 → ℕ) (DProd X)) ∧
    ∀ (Q : Type) [Preorder Q] [IsDirected Q (· ≤ ·)],
      TukeyLE (IdealX X) Q → (∀ A : IdealX X, TukeyLE (A.1 → ℕ) Q) →
      TukeyLE (DProd X) Q := by
  refine ⟨ideal_le_D, fullProd_le_D, fun Q _ _ hI hA => ?_⟩
  obtain ⟨A₀, hA₀⟩ := exists_omega_le_fullProd (X := X)
  exact D_le_of_dominates hI (hA₀.trans (hA A₀))

/-! ## `P ≰_T D` -/

section Diagonal

variable {h : DProd X → SupportProd X}

/-- Step 2: `H g x = sup_{A ∈ I} h (A, g) x`, a finite natural. -/
noncomputable def Hfun (g : ℕ → ℕ) (x : X) : ℕ :=
  sSup {n | ∃ A : IdealX X, (h (A, g)).1 x = n}

theorem Hfun_bddAbove (hmono : Monotone h) (g : ℕ → ℕ) (x : X) :
    BddAbove {n | ∃ A : IdealX X, (h (A, g)).1 x = n} := by
  by_contra hb
  rw [not_bddAbove_iff] at hb
  choose m hm using fun n => hb n
  choose A hA using fun n => (hm n).1
  -- `h (A n, g) x = m n > n`; the countable union `A*` dominates all.
  set AStar : IdealX X :=
    ⟨⋃ n, (A n).1, Set.countable_iUnion fun n => (A n).2⟩ with hAStar
  have hle : ∀ n, (A n, g) ≤ (AStar, g) :=
    fun n => ⟨Set.subset_iUnion (fun n => (A n).1) n, le_refl g⟩
  have : ∀ n, n < (h (AStar, g)).1 x := by
    intro n
    exact lt_of_lt_of_le (hm n).2 (hA n ▸ hmono (hle n) x)
  exact Nat.lt_irrefl _ (this ((h (AStar, g)).1 x))

theorem le_Hfun (hmono : Monotone h) (A : IdealX X) (g : ℕ → ℕ) (x : X) :
    (h (A, g)).1 x ≤ Hfun (h := h) g x :=
  le_csSup (Hfun_bddAbove hmono g x) ⟨A, rfl⟩

theorem Hfun_le (hmono : Monotone h) {g : ℕ → ℕ} {x : X} {k : ℕ}
    (hk : ∀ A : IdealX X, (h (A, g)).1 x ≤ k) : Hfun (h := h) g x ≤ k :=
  csSup_le ⟨(h (⟨∅, Set.countable_empty⟩, g)).1 x, ⟨⟨∅, Set.countable_empty⟩, rfl⟩⟩
    (by rintro n ⟨A, rfl⟩; exact hk A)

theorem Hfun_mono (hmono : Monotone h) : Monotone (Hfun (h := h)) := by
  intro g g' hgg' x
  apply Hfun_le hmono
  intro A
  exact le_trans (hmono (show (A, g) ≤ (A, g') from ⟨le_refl A, hgg'⟩) x)
    (le_Hfun hmono A g' x)

/-- Cofinality of `h` gives: every `u ∈ P` is dominated by some `H g`. -/
theorem exists_Hfun_ge (hmono : Monotone h)
    (hcof : ∀ u : SupportProd X, ∃ d : DProd X, u ≤ h d)
    (u : SupportProd X) :
    ∃ g : ℕ → ℕ, ∀ x, u.1 x ≤ Hfun (h := h) g x := by
  obtain ⟨⟨A, g⟩, hd⟩ := hcof u
  exact ⟨g, fun x => le_trans (hd x) (le_Hfun hmono A g x)⟩

/-- Step 3: a monotone `q : ω^ω → ω` is bounded on some cylinder
around every `g`. -/
theorem monotone_locally_bounded {q : (ℕ → ℕ) → ℕ} (hq : Monotone q)
    (g : ℕ → ℕ) :
    ∃ n k, ∀ g' : ℕ → ℕ, (∀ i < n, g' i = g i) → q g' ≤ k := by
  by_contra hcon
  push_neg at hcon
  choose g' hg' hq' using fun n => hcon n n
  -- `v` dominates every `g' n`.
  set v : ℕ → ℕ := fun k =>
    (Finset.range (k + 1)).sup (fun n => g' n k) ⊔ g k with hv
  have hdom : ∀ n, g' n ≤ v := by
    intro n k
    by_cases hnk : n ≤ k
    · exact le_trans (Finset.le_sup (f := fun n => g' n k)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk))) le_sup_left
    · have : g' n k = g k := hg' n k (Nat.lt_of_not_ge hnk)
      rw [this]; exact le_sup_right
  have : ∀ n, n < q v := fun n => lt_of_lt_of_le (hq' n) (hq (hdom n))
  exact Nat.lt_irrefl _ (this (q v))

/-- The set `X_{n,s,k}` of the paper (cylinder `[s]`, bound `k`). -/
def Xset (p : Σ n : ℕ, (Fin n → ℕ) × ℕ) : Set X :=
  {x | ∀ g : ℕ → ℕ, (∀ i : Fin p.1, g i = p.2.1 i) → Hfun (h := h) g x ≤ p.2.2}

/-- A pair is good when `X_{n,s,k}` is uncountable. -/
def Good (p : Σ n : ℕ, (Fin n → ℕ) × ℕ) : Prop := ¬ (Xset (h := h) p).Countable

/-- Step 4, covering: every `g` lies in the cylinder of a good pair. -/
theorem exists_good_of_mem (hmono : Monotone h) (g : ℕ → ℕ) :
    ∃ p : Σ n : ℕ, (Fin n → ℕ) × ℕ, Good (h := h) p ∧
      ∀ i : Fin p.1, g i = p.2.1 i := by
  by_contra hcon
  push_neg at hcon
  -- Every `X_{n, g↾n, k}` is countable, yet they cover `X`.
  have hcount : ∀ n k, (Xset (h := h) ⟨n, (fun i : Fin n => g i), k⟩).Countable := by
    intro n k
    by_contra hgood
    obtain ⟨i, hi⟩ := hcon ⟨n, (fun i : Fin n => g i), k⟩ hgood
    exact hi rfl
  have hcover : (Set.univ : Set X) ⊆
      ⋃ n, ⋃ k, Xset (h := h) ⟨n, (fun i : Fin n => g i), k⟩ := by
    intro x _
    obtain ⟨n, k, hk⟩ := monotone_locally_bounded
      (q := fun g' => Hfun (h := h) g' x)
      (fun a b hab => Hfun_mono hmono hab x) g
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, fun g' hg' => ?_⟩⟩
    exact hk g' (fun i hi => hg' ⟨i, hi⟩)
  have hcu := (Set.countable_iUnion fun n =>
    Set.countable_iUnion fun k => hcount n k).mono hcover
  haveI := hcu.to_subtype
  exact not_countable (Countable.of_equiv _ (Equiv.Set.univ X))

end Diagonal

/-- Used-set recursion for choosing distinct points. -/
noncomputable def usedSets {α : Type*} (pt : ℕ → Finset α → α) : ℕ → Finset α
  | 0 => ∅
  | n + 1 => insert (pt n (usedSets pt n)) (usedSets pt n)

/-- Main theorem: `D` is the Tukey supremum, but `P ≰_T D`. -/
theorem main :
    (TukeyLE (IdealX X) (DProd X) ∧
     (∀ A : IdealX X, TukeyLE (A.1 → ℕ) (DProd X)) ∧
     ∀ (Q : Type) [Preorder Q] [IsDirected Q (· ≤ ·)],
       TukeyLE (IdealX X) Q → (∀ A : IdealX X, TukeyLE (A.1 → ℕ) Q) →
       TukeyLE (DProd X) Q) ∧
    ¬ TukeyLE (SupportProd X) (DProd X) := by
  refine ⟨D_is_supremum, ?_⟩
  rintro ⟨h, hmono, hcof⟩
  -- Enumerate the good pairs.
  haveI : Countable (Σ n : ℕ, (Fin n → ℕ) × ℕ) := inferInstance
  obtain ⟨p₀, hp₀, -⟩ := exists_good_of_mem (h := h) hmono 0
  haveI : Nonempty {p // Good (h := h) p} := ⟨⟨p₀, hp₀⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {p // Good (h := h) p}
  -- Choose distinct points `x n ∈ Xset (e n)`, avoiding finitely many used.
  have hex : ∀ (p : {p // Good (h := h) p}) (F : Finset X),
      ∃ x ∈ Xset (h := h) p.1, x ∉ F := by
    intro p F
    by_contra hcon
    push_neg at hcon
    exact p.2 ((F.countable_toSet).mono hcon)
  choose pt hpt_mem hpt_not using hex
  -- Used-set recursion.
  set used : ℕ → Finset X := usedSets (fun n F => pt (e n) F) with hused_def
  set x : ℕ → X := fun n => pt (e n) (used n) with hx
  have hused_succ : ∀ n, used (n + 1) = insert (x n) (used n) := fun n => rfl
  have hused_mono : ∀ {m n}, m ≤ n → used m ⊆ used n := by
    intro m n hmn
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
      exact Finset.Subset.refl _
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact Finset.Subset.refl _
      · refine Finset.Subset.trans (ih (Nat.lt_succ_iff.mp hlt)) ?_
        rw [hused_succ n]; exact Finset.subset_insert (x n) (used n)
  have hx_mem : ∀ n, x n ∈ Xset (h := h) (e n).1 := fun n => hpt_mem _ _
  have hx_inj : Function.Injective x := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exfalso
      have hmem : x m ∈ used n :=
        hused_mono (Nat.succ_le_of_lt hlt)
          (hused_succ m ▸ Finset.mem_insert_self _ _)
      exact hpt_not (e n) (used n) (show x n ∈ used n by rw [← hmn]; exact hmem)
    · exact heq
    · exfalso
      have hmem : x n ∈ used m :=
        hused_mono (Nat.succ_le_of_lt hgt)
          (hused_succ n ▸ Finset.mem_insert_self _ _)
      exact hpt_not (e m) (used m) (show x m ∈ used m by rw [hmn]; exact hmem)
  -- The diagonal `u ∈ P`: `u (x n) = (e n).1.2.2 + 1`, else `0`.
  set u : X → ℕ := fun y =>
    if hy : ∃ n, x n = y then (e hy.choose).1.2.2 + 1 else 0 with hu
  have hu_x : ∀ n, u (x n) = (e n).1.2.2 + 1 := by
    intro n
    have hex : ∃ m, x m = x n := ⟨n, rfl⟩
    rw [hu]
    simp only [dif_pos hex]
    rw [show hex.choose = n from hx_inj hex.choose_spec]
  have hu_supp : (Function.support u).Countable := by
    refine Set.Countable.mono ?_ (Set.countable_range x)
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyr
    apply hy
    have hnex : ¬ ∃ n, x n = y := fun ⟨n, hn⟩ => hyr ⟨n, hn⟩
    show u y = 0
    rw [hu]
    simp only [dif_neg hnex]
  -- No `H g` dominates `u`, contradicting cofinality.
  obtain ⟨g, hg⟩ := exists_Hfun_ge hmono hcof ⟨u, hu_supp⟩
  obtain ⟨p, hpgood, hpg⟩ := exists_good_of_mem (h := h) hmono g
  obtain ⟨n, hn⟩ := he ⟨p, hpgood⟩
  have hle : Hfun (h := h) g (x n) ≤ (e n).1.2.2 := by
    have := hx_mem n g (by rw [hn]; exact hpg)
    exact this
  have hle2 := hg (x n)
  change u (x n) ≤ Hfun (h := h) g (x n) at hle2
  rw [hu_x n] at hle2
  omega

end TukeySupremum
