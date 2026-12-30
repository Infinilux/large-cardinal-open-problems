import Cores.Pair

/-!
# Random-algebra partitions, represented by Borel labels

A set of size at most k·2^(-n-4) is called small n k. The interface
records only the probability estimates needed from the background,
including Borel–Cantelli for the indicated polynomial times a geometric
sequence. All finite unions of admissible edges are constructed below.
-/

namespace RandomPart
open NatCode
open Classical
universe u
variable {X : Type u}
abbrev Event (X : Type u) := X → Prop
def unionL {I : Type} (l : List I) (p : I → Event X) :=
  fun x => ∃ i, i ∈ l ∧ p i x

structure Probability (X : Type u) where
  borel : Event X → Prop
  small : Nat → Nat → Event X → Prop
  ae : Event X → Prop
  all : ∀ p : Prop, borel (fun _ => p)
  neg : ∀ A, borel A → borel (fun x => ¬A x)
  inter : ∀ A B, borel A → borel B → borel (fun x => A x ∧ B x)
  count : ∀ A : Nat → Event X, (∀ n, borel (A n)) → borel (fun x => ∃ n, A n x)
  over : ∀ A : Nat → Event X, (∀ n, borel (A n)) → borel (fun x => ∀ n, A n x)
  empty : ∀ n, small n 0 (fun _ => False)
  mono : ∀ n i k A B, small n i A → i ≤ k → (∀ x, B x → A x) → small n k B
  add : ∀ n i j A B, small n i A → small n j B → small n (i+j) (fun x => A x ∨ B x)
  halve : ∀ n A, small (n+1) 1 A → small n 1 A
  lim : ∀ f : X → Nat, (∀ k, borel (fun x => f x = k)) →
    ∀ n, ∃ b, small n 1 (fun x => b ≤ f x)
  ae_mono : ∀ {A B}, ae A → (∀ x, A x → B x) → ae B
  ae_and : ∀ {A B}, ae A → ae B → ae (fun x => A x ∧ B x)
  bc : ∀ E : Nat → Event X, (∀ n, small n ((n+1)*(n+2)*2) (E n)) →
    ae (fun x => ∃ k, ∀ n, k ≤ n → ¬ E n x)

variable (μ : Probability X)
structure Label where
  f : X → Nat
  meas : ∀ k, μ.borel (fun x => f x = k)

def Exact (A B : Label μ) := ∃ g : Nat → Nat, μ.ae (fun x => A.f x = g (B.f x))
def merge (b i : Nat) := if i < b then 0 else i+1
/-- Merging an initial finite segment suffices, since every finite set
of labels is contained in one and null fibers are ignored by ae. -/
def Almost (A B : Label μ) :=
  ∃ b, ∃ g : Nat → Nat, μ.ae (fun x => merge b (A.f x) = g (B.f x))

variable {μ}
theorem finiteMax (f : Nat → Nat) (b) : ∃ k, ∀ i, i < b → f i < k := by
  induction b with
  | zero => exact ⟨0,by simp⟩
  | succ b ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨max k (f b+1),fun i hi => ?_⟩
    by_cases h : i = b
    · subst i; omega
    · have := hk i (by omega); omega

theorem compose {A B C : Label μ} (h : Exact μ A B) (g : Almost μ B C) :
    Almost μ A C := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨b,t,ht⟩ := g
  obtain ⟨k,hk⟩ := finiteMax f b
  refine ⟨k,fun z => if t z = 0 then 0 else merge k (f (t z - 1)),
    μ.ae_mono (μ.ae_and hf ht) ?_⟩
  rintro x ⟨h,e⟩
  dsimp only
  rw [h,← e]
  by_cases hi : B.f x < b
  · simp only [merge,hi,hk _ hi,ite_true]
  · simp [merge,hi]

theorem factor {f g : X → Nat} {P : Event X} (h : μ.ae P)
    (constant : ∀ x y, P x → P y → g x = g y → f x = f y) :
    ∃ t : Nat → Nat, μ.ae (fun x => f x = t (g x)) := by
  let t := fun z => if e : ∃ y, P y ∧ g y = z then f e.choose else 0
  refine ⟨t,μ.ae_mono h (fun x hx => ?_)⟩
  have e : ∃ y, P y ∧ g y = g x := ⟨x,hx,rfl⟩
  simp only [t,dite_eq_left e]
  exact constant _ _ hx e.choose_spec.1 e.choose_spec.2.symm

theorem small_union {I : Type} (l : List I) (p : I → Event X) (n : Nat)
    (h : ∀ i, μ.small n 2 (p i)) : μ.small n (l.length*2) (unionL l p) := by
  induction l with
  | nil =>
    have e : unionL [] p = fun _ => False := by funext x; simp [unionL]
    rw [e]; exact μ.empty n
  | cons i l ih =>
    apply μ.mono _ _ _ _ _ (μ.add _ _ _ _ _ (h i) ih) (by simp; omega)
    rintro x ⟨j,hj,hp⟩
    rcases List.mem_cons.mp hj with rfl|hl
    · exact .inl hp
    · exact .inr ⟨j,hl,hp⟩

theorem bc_one {E : Nat → Event X} (h : ∀ n, μ.small n 1 (E n)) :
    μ.ae (fun x => ∃ k, ∀ n, k ≤ n → ¬ E n x) := by
  apply μ.bc
  intro n
  apply μ.mono _ _ _ _ _ (h n) _ (fun _ => id)
  exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))

/-- Borel closure under arbitrary tests on a discrete label. -/
theorem discrete (a : Label μ) (P : Nat → Prop) : μ.borel (fun x => P (a.f x)) := by
  have e : (fun x => P (a.f x)) = fun x => ∃ n, a.f x = n ∧ P n := by
    funext x; simp
  rw [e]
  exact μ.count _ (fun n => μ.inter _ _ (a.meas n) (μ.all _))

theorem pairTest (a b : Label μ) (P : Nat → Nat → Prop) :
    μ.borel (fun x => P (a.f x) (b.f x)) := by
  have e : (fun x => P (a.f x) (b.f x)) =
      fun x => ∃ n, a.f x = n ∧ P n (b.f x) := by funext x; simp
  rw [e]
  exact μ.count _ (fun n => μ.inter _ _ (a.meas n) (discrete b (P n)))

def join (a b : Label μ) : Label μ :=
  ⟨fun x => pair (a.f x) (b.f x), fun k => pairTest a b (fun i j => pair i j = k)⟩

def tuple (F : Nat → Label μ) : List Nat → Label μ
  | [] => ⟨fun _ => 0,fun _ => μ.all _⟩
  | i::l => join (F i) (tuple F l)

theorem tuple_eq {F : Nat → Label μ} {l x y}
    (h : (tuple F l).f x = (tuple F l).f y) (i) (hi : i ∈ l) :
    (F i).f x = (F i).f y := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    have e := pair_inj h
    rcases List.mem_cons.mp hi with rfl|hl
    · exact e.1
    · exact ih e.2 hl
end RandomPart

namespace RandomPart
open NatCode
open Classical
universe u
variable {X : Type u} {μ : Probability X}

def First (P : Nat → Prop) (n) := P n ∧ ∀ j, j < n → ¬ P j

theorem first_exists {P : Nat → Prop} (h : ∃ n, P n) : ∃ i, First P i := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ k, k < n ∧ P k
    · obtain ⟨k,hk,he⟩ := earlier
      exact ih k hk he
    · exact ⟨n,hn,fun i hi h => earlier ⟨i,hi,h⟩⟩

theorem first_unique {P : Nat → Prop} {i j} (h : First P i) (g : First P j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact False.elim (g.2 i lt h.1)
  · exact eq
  · exact False.elim (h.2 j gt g.1)

theorem impMeas (A B : Event X) (hA : μ.borel A) (hB : μ.borel B) :
    μ.borel (fun x => A x → B x) := by
  have e : (fun x => A x → B x) = (fun x => ¬(A x ∧ ¬B x)) := by
    funext x; apply propext; grind
  rw [e]
  exact μ.neg _ (μ.inter _ _ hA (μ.neg _ hB))

/-- First successful stage. Use a default on the exceptional null set. -/
theorem first_label (P : Nat → Event X) (hp : ∀ i, μ.borel (P i))
    (ae : μ.ae (fun x => ∃ n, P n x)) :
    ∃ l : Label μ, μ.ae (fun x => P (l.f x) x) := by
  let ok := fun x n => P n x
  let f := fun x => if h : ∃ n, P n x then (first_exists (P := ok x) h).choose else 0
  have spec (x) (h : ∃ n, P n x) : First (ok x) (f x) := by
    simp only [f,dite_eq_left h]; exact (first_exists (P := ok x) h).choose_spec
  have meas (i) : μ.borel (fun x => f x = i) := by
    let ex := fun x => ∃ n, P n x
    have e : (fun x => f x = i) = fun x =>
        (ex x → First (ok x) i) ∧ (¬ex x → 0 = i) := by
      funext x
      apply propext
      by_cases h : ∃ n, P n x
      · exact ⟨fun eq => ⟨fun _ => eq ▸ spec x h,fun no => False.elim (no h)⟩,
          fun z => first_unique (spec x h) (z.1 h)⟩
      · simp [ex,h,f]
    rw [e]
    have he := μ.count _ hp
    apply μ.inter
    · exact impMeas _ _ he (μ.inter _ _ (hp i)
        (μ.over _ (fun j => impMeas _ _ (μ.all _) (μ.neg _ (hp _)))))
    · exact impMeas _ _ (μ.neg _ he) (μ.all _)
  exact ⟨⟨f,meas⟩,μ.ae_mono ae (fun x h => (spec x h).1)⟩

theorem late (A : Nat → Event X) (borel : ∀ i, μ.borel (A i))
    (ae : μ.ae (fun x => ∃ k, ∀ n, k ≤ n → ¬A n x)) (k : Nat) :
    ∃ l : Label μ, μ.ae (fun x => k ≤ l.f x ∧ ∀ n, l.f x ≤ n → ¬A n x) := by
  let P := fun i x => k ≤ i ∧ ∀ n, i ≤ n → ¬A n x
  apply first_label P
  · intro i
    exact μ.inter _ _ (μ.all _) (μ.over _ (fun n => impMeas _ _ (μ.all _) (μ.neg _ (borel n))))
  · apply μ.ae_mono ae
    rintro x ⟨m,hm⟩
    exact ⟨max k m, Nat.le_max_left _ _,fun n hn => hm n (by omega)⟩

/-- Combine the first clean stage with the list of labels at that
stage. Finite tuples, even empty tuples, have natural number codes. -/
def layer (l : Label μ) (F : Nat → Label μ) (S : Nat → List Nat) : Label μ :=
  ⟨fun x => pair (l.f x) ((tuple F (S (l.f x))).f x),by
    intro k
    have e : (fun x => pair (l.f x) ((tuple F (S (l.f x))).f x) = k) =
        fun x => ∃ n, l.f x = n ∧ pair n ((tuple F (S n)).f x) = k := by
      funext x; simp
    rw [e]
    exact μ.count _ (fun n => μ.inter _ _ (l.meas n)
      (discrete (tuple F (S n)) (fun j => pair n j = k)))⟩

theorem layer_eq {l : Label μ} {F S x y} (h : (layer l F S).f x = (layer l F S).f y) :
    l.f x = l.f y ∧ ∀ i, i ∈ S (l.f x) → (F i).f x = (F i).f y := by
  obtain ⟨a,b⟩ := pair_inj h
  rw [← a] at b
  exact ⟨a,tuple_eq b⟩

/-- Countable directedness. One summable bad event per label suffices.
If a point is assigned to stage n < i then its i-label is below b i. -/
theorem fold (F : Nat → Label μ) : ∃ B, ∀ i, Almost μ (F i) B := by
  have bound (i) := μ.lim (F i).f (F i).meas i
  let b := fun i => (bound i).choose
  let E := fun i x => b i ≤ (F i).f x
  have ae := bc_one (E := E) (μ := μ) (fun i => (bound i).choose_spec)
  obtain ⟨l,hl⟩ := late E (fun i => discrete (F i) (fun j => b i ≤ j)) ae 0
  refine ⟨layer l F (fun n => List.range (n+1)),fun i => ⟨b i,?_⟩⟩
  apply factor hl
  intro x y hx hy h
  obtain ⟨e,agree⟩ := layer_eq h
  by_cases hi : i ≤ l.f x
  · rw [agree i (List.mem_range.mpr (by omega))]
  · have h₁ : (F i).f x < b i := Nat.lt_of_not_ge (hx.2 i (by omega))
    have h₂ : (F i).f y < b i := Nat.lt_of_not_ge (hy.2 i (by omega))
    simp only [merge,h₁,h₂,ite_true]

end RandomPart
