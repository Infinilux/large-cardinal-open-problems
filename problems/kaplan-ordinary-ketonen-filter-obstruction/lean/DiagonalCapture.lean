import Std

/-! Kaplan's ordinary Ketonen filter obstruction: the diagonal partition
capture core, separated from the actual forcing and ultrapower machinery. -/
namespace Kaplan

universe u v w x

abbrev Set (α : Type u) := α → Prop

def Subset {α : Type u} (A B : Set α) : Prop := ∀ a, A a → B a

structure ProperFilter (α : Type u) where
  mem : Set α → Prop
  univ : mem (fun _ => True)
  empty_not : ¬ mem (fun _ => False)
  mono : ∀ {A B}, mem A → Subset A B → mem B
  inter : ∀ {A B}, mem A → mem B → mem (fun a => A a ∧ B a)

structure Ultra (α : Type u) extends ProperFilter α where
  decide_set : ∀ A, mem A ∨ mem (fun a => ¬ A a)

namespace ProperFilter

variable {α : Type u} (U : ProperFilter α)

theorem complement_not {A : Set α} (hA : U.mem A) : ¬ U.mem (fun a => ¬ A a) := by
  intro h
  exact U.empty_not (U.mono (U.inter hA h) (fun _ h' => h'.2 h'.1))

theorem finite_cover (L : List (Set α)) (h : ∀ a, ∃ A ∈ L, A a)
    (hdec : ∀ A ∈ L, U.mem A ∨ U.mem (fun a => ¬ A a)) :
    ∃ A ∈ L, U.mem A := by
  induction L with
  | nil =>
    have hf : U.mem (fun _ => False) := U.mono U.univ (by
      intro a _
      obtain ⟨A,ha,_⟩ := h a
      simp at ha)
    exact False.elim (U.empty_not hf)
  | cons A L ih =>
    rcases hdec A (by simp) with hA | hA
    · exact ⟨A,by simp,hA⟩
    · -- Relativize the remaining cover to the complement of A.
      classical
      by_cases hex : ∃ B ∈ L, U.mem B
      · obtain ⟨B,hB,hmem⟩ := hex
        exact ⟨B,by simp [hB],hmem⟩
      · exfalso
        have hAll : ∀ B ∈ L, U.mem (fun a => ¬ B a) := by
          intro B hB
          rcases hdec B (by simp [hB]) with he | he
          · exact False.elim (hex ⟨B,hB,he⟩)
          · exact he
        have hmeet : U.mem (fun a => ∀ B ∈ L, ¬ B a) := by
          clear ih hex hdec h
          induction L with
          | nil => simpa using U.univ
          | cons B L ih =>
            have hb := hAll B (by simp)
            have hl := ih (fun C hc => hAll C (by simp [hc]))
            exact U.mono (U.inter hb hl) (by intro a h'; simpa using h')
        apply U.empty_not (U.mono (U.inter hA hmeet) ?_)
        intro a ha
        obtain ⟨B,hB,hmem⟩ := h a
        rcases List.mem_cons.mp hB with he|he
        · subst B; exact ha.1 hmem
        · exact ha.2 B he hmem

end ProperFilter

-- The partition criterion for completeness, for a fixed index type.
def PartitionCapture {α : Type u} (U : Ultra α) (C : Type v) : Prop :=
  ∀ f : α → C, ∃ c, U.mem (fun a => f a = c)

def IntersectionComplete {α : Type u} (U : Ultra α) (C : Type v) : Prop :=
  ∀ A : C → Set α, (∀ c, U.mem (A c)) → U.mem (fun a => ∀ c, A c a)

theorem capture_of_intersection {α : Type u} {U : Ultra α} {C : Type v}
    (h : IntersectionComplete U C) : PartitionCapture U C := by
  classical
  intro f
  by_cases he : ∃ c, U.mem (fun a => f a = c)
  · exact he
  · exfalso
    have all : ∀ c, U.mem (fun a => f a ≠ c) := by
      intro c
      rcases U.decide_set (fun a => f a = c) with he' | he'
      · exact False.elim (he ⟨c,he'⟩)
      · exact he'
    have h' := h _ all
    exact U.empty_not (U.mono h' (fun a ha => ha (f a) rfl))

theorem intersection_of_capture {α : Type u} {U : Ultra α} {C : Type v}
    (h : PartitionCapture U C) : IntersectionComplete U C := by
  classical
  intro A hA
  by_cases hn : Nonempty C
  · obtain ⟨default⟩ := hn
    let f : α → C := fun a =>
      if h : ∃ c, ¬ A c a then Classical.choose h else default
    obtain ⟨c,hc⟩ := h f
    rcases U.decide_set (fun a => ∀ c, A c a) with hgood | hbad
    · exact hgood
    · exfalso
      apply U.empty_not (U.mono (U.inter (U.inter hc hbad) (hA c)) ?_)
      intro a ha
      have hf : ∃ j, ¬ A j a := by
        by_cases he : ∃ j, ¬ A j a
        · exact he
        · exact False.elim (ha.1.2 (fun j => by
            by_cases hj : A j a
            · exact hj
            · exact False.elim (he ⟨j,hj⟩)))
      have hh := Classical.choose_spec hf
      have he : f a = Classical.choose hf := by simp [f,hf]
      exact hh (by rw [← he,ha.1.1]; exact ha.2)
  · exact U.mono U.univ (fun _ _ c => False.elim (hn ⟨c⟩))

/-- Normality's diagonal intersection operation (relative to the given strict
order). -/
def DiagonalComplete {α : Type u} (U : Ultra α) (R : α → α → Prop) : Prop :=
  ∀ A : α → Set α, (∀ η, U.mem (A η)) →
    U.mem (fun β => ∀ η, R η β → A η β)

/-- The only indexed intersections needed at a finite-iteration seed are
families parametrized by tuples with fixed maximum. -/
def FiberComplete {α : Type u} (U : Ultra α) {T : Type v} (level : T → α) : Prop :=
  ∀ η, IntersectionComplete U {t : T // level t = η}

/-- Diagonalizing selected cells of all small ground partitions, simultaneously.
For actual normal measures T is the set of increasing s-tuples and level is
their maximum. The fiber-completeness premise is exactly the <κ bound on
each such set of tuples. -/
theorem ground_capture {α : Type u} {T : Type v} {C : Type w}
    (U : Ultra α) (R : α → α → Prop) (level : T → α)
    (hdiag : DiagonalComplete U R) (hsmall : FiberComplete U level)
    (hpart : PartitionCapture U C) (f : T → α → C) :
    ∃ (n : T → C) (A : Set α), U.mem A ∧
      ∀ t β, R (level t) β → A β → f t β = n t := by
  classical
  let n : T → C := fun t => Classical.choose (hpart (f t))
  have hn (t : T) : U.mem (fun β => f t β = n t) := Classical.choose_spec (hpart (f t))
  let Aη : α → Set α := fun η β => ∀ t : {t : T // level t = η}, f t.val β = n t.val
  have hAη (η : α) : U.mem (Aη η) := hsmall η _ (fun t => hn t.val)
  refine ⟨n,fun β => ∀ η, R η β → Aη η β,hdiag Aη hAη,?_⟩
  intro t β hlt hA
  exact hA (level t) hlt ⟨t,rfl⟩

/-- The seed-evaluation data supplied by a represented partition at one
interval of a finite normal iteration. 'transfer' is the pointwise
elementary transfer rule for the relevant formula, not a positive-cell
hypothesis. It is kept separate from the actual ultrapower construction. -/
structure SeedPartition {α : Type u} {β : Type v} {C : Type w}
    (R : α → α → Prop) (J : Set α → Set β) (I : Set β) (g : β → C) where
  T : Type x
  level : T → α
  f : T → α → C
  select : (T → C) → C
  transfer : ∀ n A, (∀ t z, R (level t) z → A z → f t z = n t) →
    ∀ b, I b → J A b → g b = select n

/-- Capturing a positive interval cell from the ground diagonal argument
and the exact filter trace. -/
theorem capture_interval {α : Type u} {β : Type v} {C : Type w} {U : Ultra α} {D : Ultra β}
    (R : α → α → Prop) (J : Set α → Set β) (I : Set β) (g : β → C)
    (seed : SeedPartition.{u,v,w,x} R J I g)
    (hdiag : DiagonalComplete U R) (hsmall : FiberComplete U seed.level)
    (hpart : PartitionCapture U C)
    (htrace : ∀ A, U.mem A → D.mem (J A)) (hI : D.mem I) :
    ∃ c, D.mem (fun b => g b = c) := by
  obtain ⟨n,A,hA,hcapture⟩ := ground_capture U R seed.level hdiag hsmall hpart seed.f
  exact ⟨seed.select n,D.mono (D.inter hI (htrace A hA))
    (fun b hb => seed.transfer n A hcapture b hb.1 hb.2)⟩

/-- Below the original critical point, the trace agrees on the base
region with the ground membership test. No normality is needed here. -/
theorem capture_base {α : Type u} {β : Type v} {C : Type w} {U : Ultra α} {D : Ultra β}
    (J : Set α → Set β) (base : Set β) (e : α → β) (g : β → C)
    (hpart : PartitionCapture U C) (htrace : ∀ A, U.mem A → D.mem (J A))
    (hb : D.mem base) (hr : ∀ A b, base b → J A b → ∃ a, A a ∧ e a = b) :
    ∃ c, D.mem (fun b => g b = c) := by
  obtain ⟨c,hc⟩ := hpart (g ∘ e)
  refine ⟨c,D.mono (D.inter hb (htrace _ hc)) ?_⟩
  intro b hb'
  obtain ⟨a,ha,he⟩ := hr _ b hb'.1 hb'.2
  exact he ▸ ha

theorem capture_singleton {β : Type v} {C : Type w} {D : Ultra β} (b : β) (g : β → C)
    (h : D.mem (fun z => z = b)) : ∃ c, D.mem (fun z => g z = c) :=
  ⟨g b,D.mono h (fun _z hz => congrArg g hz)⟩

/-- The finite critical-interval cover. If each possible selected part
is a base, singleton, or diagonal-captured interval, every small partition
has a positive cell. -/
theorem capture_finite_cover {β : Type v} {C : Type w} {D : Ultra β}
    (g : β → C) (L : List (Set β)) (hcover : ∀ b, ∃ A ∈ L, A b)
    (hparts : ∀ A ∈ L, D.mem A → ∃ c, D.mem (fun b => g b = c)) :
    ∃ c, D.mem (fun b => g b = c) := by
  obtain ⟨A,hA,hpos⟩ := D.toProperFilter.finite_cover L hcover (fun _ _ => D.decide_set _)
  exact hparts A hA hpos


/-- The concrete base/singletons/intervals case split for an arbitrary
finite normal-iteration length. Every seed partition is handled by
the ground diagonal lemma. -/
theorem finite_iteration_capture {α : Type u} {β : Type v} {C : Type w}
    {U : Ultra α} {D : Ultra β} {m : Nat}
    (R : α → α → Prop) (J : Set α → Set β) (g : β → C)
    (base : Set β) (e : α → β) (point : Fin m → β) (I : Fin m → Set β)
    (seed : ∀ r, SeedPartition.{u,v,w,x} R J (I r) g)
    (hdiag : DiagonalComplete U R) (hsmall : ∀ r, FiberComplete U (seed r).level)
    (hpart : PartitionCapture U C) (htrace : ∀ A, U.mem A → D.mem (J A))
    (hr : ∀ A b, base b → J A b → ∃ a, A a ∧ e a = b)
    (hcover : ∀ b, base b ∨ ∃ r, b = point r ∨ I r b) :
    ∃ c, D.mem (fun b => g b = c) := by
  let L := base :: (List.finRange m).flatMap (fun r => [fun b => b = point r, I r])
  have hc (b : β) : ∃ A ∈ L, A b := by
    rcases hcover b with h | ⟨r,h⟩
    · exact ⟨base,by simp [L],h⟩
    · rcases h with h | h
      · refine ⟨fun z => z = point r, ?_,h⟩
        exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨r,List.mem_finRange r,by simp⟩))
      · refine ⟨I r, ?_,h⟩
        exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨r,List.mem_finRange r,by simp⟩))
  apply capture_finite_cover g L hc
  intro A hA hD
  rcases List.mem_cons.mp hA with h | h
  · subst A
    exact capture_base J base e g hpart htrace hD hr
  · obtain ⟨r,_,hAR⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hAR
    rcases hAR with h | h
    · subst A
      exact capture_singleton (point r) g hD
    · subst A
      exact capture_interval R J (I r) g (seed r) hdiag (hsmall r) hpart htrace hD

/-- A proper extension preserves the precise trace if the embedding
preserves complementary sets. -/
theorem extension_exact_trace {α : Type u} {β : Type v}
    (U : Ultra α) (Z D : ProperFilter β) (J : Set α → Set β)
    (hext : ∀ A, Z.mem A → D.mem A)
    (hJ : ∀ A b, J (fun a => ¬ A a) b → ¬ J A b)
    (htrace : ∀ A, U.mem A ↔ Z.mem (J A)) :
    ∀ A, U.mem A ↔ D.mem (J A) := by
  intro A
  constructor
  · intro h
    exact hext _ ((htrace A).mp h)
  · intro h
    rcases U.decide_set A with hA | hA
    · exact hA
    · exfalso
      have hcomp := hext _ ((htrace (fun a => ¬ A a)).mp hA)
      exact D.empty_not (D.mono (D.inter h hcomp) (fun b hb => (hJ A b hb.2) hb.1))

/-- If the source prohibits a complete witness, a proper filter with
the prescribed trace cannot exist, provided the underlying model has the
ultrafilter extension property and the captured partitions. -/
theorem no_proper_trace_filter {α : Type u} {β : Type v} {C : Type w}
    (U : Ultra α) (J : Set α → Set β)
    (hJ : ∀ A b, J (fun a => ¬ A a) b → ¬ J A b)
    (extend : ∀ Z : ProperFilter β, ∃ D : Ultra β, ∀ A, Z.mem A → D.mem A)
    (complete : ∀ D : Ultra β, (∀ A, U.mem A ↔ D.mem (J A)) → PartitionCapture D C)
    (forbidden : ¬ ∃ D : Ultra β, (∀ A, U.mem A ↔ D.mem (J A)) ∧ IntersectionComplete D C) :
    ¬ ∃ Z : ProperFilter β, ∀ A, U.mem A ↔ Z.mem (J A) := by
  intro h
  obtain ⟨Z,hZ⟩ := h
  obtain ⟨D,hD⟩ := extend Z
  have htrace := extension_exact_trace U Z D.toProperFilter J hD hJ hZ
  exact forbidden ⟨D,htrace,intersection_of_capture (complete D htrace)⟩

#print axioms ground_capture
#print axioms capture_interval
#print axioms capture_base
#print axioms intersection_of_capture
#print axioms capture_finite_cover
#print axioms finite_iteration_capture
#print axioms no_proper_trace_filter

end Kaplan
