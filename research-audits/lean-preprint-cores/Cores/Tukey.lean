import Cores.Random

/-! # The uniform bad events and the Galois–Tukey morphism -/
namespace RandomPart
open Classical
universe u v w
variable {X : Type u} {μ : Probability X}

structure Slalom where
  atN : Nat → List Nat
  width : ∀ n, (atN n).length ≤ n+1

def Captured (a : Nat → Nat) (σ : Slalom) := ∃ k, ∀ n, k ≤ n → a n ∈ σ.atN n

structure DenseLabels (μ : Probability X) where
  q : Nat → Label μ
  approx : ∀ A : Label μ, ∀ n, ∃ i, μ.small n 1 (fun x => (q i).f x ≠ A.f x)

variable (L : DenseLabels μ)

noncomputable def code (A : Label μ) := fun n => (L.approx A n).choose
def err (e : Nat × Nat) (x) := (L.q e.1).f x ≠ (L.q e.2).f x
def edge (n) (e) := μ.small n 2 (err L e)
def bad (n) (e) := fun x => edge L n e ∧ err L e x

def pairs (σ : Slalom) (n : Nat) :=
  (σ.atN n).flatMap (fun i => (σ.atN (n+1)).map (fun j => (i,j)))

theorem width (σ : Slalom) (n : Nat) : (pairs σ n).length ≤ (n+1)*(n+2) := by
  have e (l : List Nat) :
      (l.flatMap (fun i => (σ.atN (n+1)).map (fun j => (i,j)))).length =
        l.length * (σ.atN (n+1)).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
      omega
  unfold pairs
  rw [e]
  exact Nat.mul_le_mul (σ.width _) (σ.width _)

def exceptional (σ : Slalom) (n) := unionL (pairs σ n) (bad L n)

theorem exceptional_small (σ : Slalom) (n) :
    μ.small n ((n+1)*(n+2)*2) (exceptional L σ n) := by
  have h (e) : μ.small n 2 (bad L n e) := by
    by_cases he : edge L n e
    · exact μ.mono _ _ _ _ _ he (Nat.le_refl _) (fun _ v => v.2)
    · exact μ.mono _ _ _ _ _ (μ.empty n) (Nat.zero_le _) (fun _ v => he v.1)
  exact μ.mono _ _ _ _ _ (small_union (pairs σ n) _ _ h)
    (Nat.mul_le_mul_right 2 (width σ n)) (fun _ => id)

theorem borel_union {I : Type} (l : List I) (f : I → Event X) (h : ∀ i, μ.borel (f i)) :
    μ.borel (unionL l f) := by
  induction l with
  | nil =>
    rw [show unionL [] f = fun _ => False by funext x; simp [unionL]]
    exact μ.all _
  | cons i l ih =>
    have e : unionL (i::l) f = fun x => ¬(¬ f i x ∧ ¬unionL l f x) := by
      funext x; apply propext; simp only [unionL,List.mem_cons]; grind
    rw [e]
    exact μ.neg _ (μ.inter _ _ (μ.neg _ (h i)) (μ.neg _ ih))

theorem exceptional_borel (σ : Slalom) (n) : μ.borel (exceptional L σ n) :=
  borel_union _ _ (fun e => μ.inter _ _ (μ.all _)
    (pairTest (L.q e.1) (L.q e.2) (fun i j => i ≠ j)))

theorem path_edge (A : Label μ) (n) : edge L n (code L A n,code L A (n+1)) := by
  have h (m) : μ.small m 1 (fun x => (L.q (code L A m)).f x ≠ A.f x) :=
    (L.approx A m).choose_spec
  apply μ.mono _ _ _ _ _ (μ.add _ _ _ _ _ (h n) (μ.halve n _ (h (n+1)))) (Nat.le_refl _)
  intro x hx
  change (L.q (code L A n)).f x ≠ (L.q (code L A (n+1))).f x at hx
  grind

theorem stable (σ : Slalom) (A : Label μ) {k}
    (tail : ∀ n, k ≤ n → code L A n ∈ σ.atN n)
    (x : X) (n) (hn : k ≤ n) (clean : ∀ m, n ≤ m → ¬exceptional L σ m x)
    (m) (hm : n ≤ m) :
    (L.q (code L A n)).f x = (L.q (code L A m)).f x := by
  induction hm with
  | refl => rfl
  | @step m he ih =>
    apply ih.trans
    apply Classical.byContradiction
    intro ne
    have e := Nat.le_trans hn he
    exact clean m he ⟨(code L A m,code L A (m+1)),
      List.mem_flatMap.mpr ⟨_,tail _ e,List.mem_map.mpr ⟨_,tail _ (Nat.le_succ_of_le e),rfl⟩⟩,
      path_edge L A m,ne⟩

/-- The code-dependent exceptional set only enters *after* B is fixed. -/
theorem exact_tail (σ : Slalom) (k) :
    ∃ B : Label μ, ∀ A : Label μ, (∀ n, k ≤ n → code L A n ∈ σ.atN n) → Exact μ A B := by
  have all := μ.bc _ (exceptional_small L σ)
  obtain ⟨l,hl⟩ := late _ (exceptional_borel L σ) all k
  refine ⟨layer l L.q σ.atN,fun A h => ?_⟩
  let E := fun n x => (L.q (code L A n)).f x ≠ A.f x
  have path := bc_one (E := E) (μ := μ) (fun n => (L.approx A n).choose_spec)
  have eq (x : X) (hx : (k ≤ l.f x ∧ ∀ n, l.f x ≤ n → ¬ exceptional L σ n x) ∧
      ∃ b, ∀ n, b ≤ n → ¬E n x) :
      (L.q (code L A (l.f x))).f x = A.f x := by
    obtain ⟨⟨hk,hclean⟩,b,hb⟩ := hx
    exact (stable L σ A h x _ hk hclean (max (l.f x) b) (Nat.le_max_left ..)).trans
      (Classical.byContradiction (hb _ (Nat.le_max_right ..)))
  apply factor (μ.ae_and hl path)
  intro x y hx hy same
  obtain ⟨cut,agree⟩ := layer_eq same
  have atCut := agree _ (h _ hx.1.1)
  have right := eq y hy
  rw [← cut] at right
  exact (eq x hx).symm.trans (atCut.trans right)

theorem one_partition (σ : Slalom) :
    ∃ B, ∀ A : Label μ, Captured (code L A) σ → Almost μ A B := by
  let F := fun k => (exact_tail L σ k).choose
  obtain ⟨B,hB⟩ := fold F
  refine ⟨B,fun A h => ?_⟩
  obtain ⟨k,hk⟩ := h
  exact compose ((exact_tail L σ k).choose_spec A hk) (hB k)

def Tukey {A B : Type u} {C D : Type v} (R : A → B → Prop) (S : C → D → Prop) :=
  ∃ f : A → C, ∃ g : D → B, ∀ x y, S (f x) y → R x (g y)

theorem Tukey.trans {A B : Type u} {C D : Type v} {E F : Type w}
    {R : A → B → Prop} {S : C → D → Prop} {T : E → F → Prop}
    (r : Tukey R S) (s : Tukey S T) : Tukey R T := by
  obtain ⟨f,g,h⟩ := r
  obtain ⟨p,q,k⟩ := s
  exact ⟨p ∘ f,g ∘ q,fun x y e => h x _ (k _ y e)⟩

include L in
theorem reverse : Tukey (Almost μ) Captured :=
  ⟨code L,fun σ => (one_partition L σ).choose,
    fun A σ => (one_partition L σ).choose_spec A⟩

/-- The two literature inputs use the same orientation as the paper. -/
theorem equivalence {N : Type v} (incl : N → N → Prop)
    (localization : Tukey Captured incl) (bhp : Tukey incl (Almost μ))
    (L : DenseLabels μ) : Tukey (Almost μ) incl ∧ Tukey incl (Almost μ) :=
  ⟨(reverse L).trans localization,bhp⟩
end RandomPart

namespace RandomPart
universe u v w
def Dominates {A B : Type u} (R : A → B → Prop) (I : Type w) :=
  ∃ f : I → B, ∀ a, ∃ i, R a (f i)
def Unbounded {A B : Type u} (R : A → B → Prop) (I : Type w) :=
  ∃ f : I → A, ¬ ∃ b, ∀ i, R (f i) b

theorem Tukey.d {A B : Type u} {C D : Type v} {R : A → B → Prop} {S : C → D → Prop}
    (h : Tukey R S) {I : Type w} (s : Dominates S I) : Dominates R I := by
  obtain ⟨f,g,k⟩ := h
  obtain ⟨y,hy⟩ := s
  refine ⟨g ∘ y,fun x => ?_⟩
  obtain ⟨i,hi⟩ := hy (f x)
  exact ⟨i,k _ _ hi⟩

theorem Tukey.b {A B : Type u} {C D : Type v} {R : A → B → Prop} {S : C → D → Prop}
    (h : Tukey R S) {I : Type w} (s : Unbounded R I) : Unbounded S I := by
  obtain ⟨f,g,k⟩ := h
  obtain ⟨x,hx⟩ := s
  refine ⟨f ∘ x,?_⟩
  rintro ⟨b,hb⟩
  exact hx ⟨g b,fun i => k _ _ (hb i)⟩

theorem invariants {X : Type u} {μ : Probability X} {N : Type v} (incl : N → N → Prop)
    (localization : Tukey Captured incl) (bhp : Tukey incl (Almost μ))
    (L : DenseLabels μ) (I : Type w) :
    (Dominates (Almost μ) I ↔ Dominates incl I) ∧
    (Unbounded (Almost μ) I ↔ Unbounded incl I) := by
  obtain ⟨h,g⟩ := equivalence incl localization bhp L
  exact ⟨⟨g.d,h.d⟩,⟨h.b,g.b⟩⟩
end RandomPart
