import BackAndForth
import TraceDecomposition

namespace IdealHierarchy
open Chromatic (Unbounded Increasing)

theorem extends_traceIdeal {b : BranchOn Nat} {s : List Nat} :
    TraceIdeal.Extends b s ↔ Extends b s := by
  induction s generalizing b with
  | nil => exact Iff.rfl
  | cons a s ih =>
    exact and_congr_right (fun _ => ih)

theorem trace_traceIdeal (e : Nat → BranchOn Nat) (X : Pred Nat) (s : List Nat) :
    TraceIdeal.Trace e X s ↔ Trace e X s := by
  constructor
  · intro h n
    obtain ⟨i,hi,hX,he⟩ := h n
    exact ⟨i,hi,hX,extends_traceIdeal.mp he⟩
  · intro h n
    obtain ⟨i,hi,hX,he⟩ := h n
    exact ⟨i,hi,hX,extends_traceIdeal.mpr he⟩

theorem walk_labels (sel : TraceIdeal.Labels) (q p : List Nat) :
    TraceIdeal.path q (fun r => sel (TraceIdeal.walk sel q r)) p =
      TraceIdeal.walk sel q p := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih => exact ih (q ++ [sel q a])

theorem lave_positive_iff_core (e : Nat → BranchOn Nat) (X : Pred Nat) (s : List Nat) :
    TraceIdeal.LaverPositive e X s ↔ Core FinIdeal (Trace e X) s := by
  classical
  constructor
  · rintro ⟨f,hf,htr⟩
    let P : Tree Nat := fun t => ∃ p, TraceIdeal.path s f p = t
    refine ⟨P,⟨[],rfl⟩,?_,?_⟩
    · rintro t ⟨p,rfl⟩
      exact (trace_traceIdeal e X _).mp (htr p)
    · rintro t ⟨p,rfl⟩
      refine ⟨⟨p,rfl⟩,(not_bounded_iff_unbounded _).mpr ?_⟩
      intro n
      exact ⟨f p n,Chromatic.increasing_ge (hf p) n,p++[n],TraceIdeal.path_extension s f p n⟩
  · rintro ⟨P,hP,hsub,hpost⟩
    let sel : TraceIdeal.Labels := fun t => if h : P t then
      Classical.choose (Chromatic.unbounded_enumeration
        ((not_bounded_iff_unbounded _).mp (hpost t h).2)) else id
    have hsel : TraceIdeal.GoodLabels sel := by
      intro t
      by_cases ht : P t
      · simp only [sel,dite_eq_left ht]
        exact (Classical.choose_spec (Chromatic.unbounded_enumeration
          ((not_bounded_iff_unbounded _).mp (hpost t ht).2))).1
      · simp only [sel,dite_eq_right ht]
        exact fun i j h => h
    have hchild : ∀ t, P t → ∀ n, P (t ++ [sel t n]) := by
      intro t ht n
      simp only [sel,dite_eq_left ht]
      exact (Classical.choose_spec (Chromatic.unbounded_enumeration
        ((not_bounded_iff_unbounded _).mp (hpost t ht).2))).2 n
    have hwalk : ∀ t, P t → ∀ p, P (TraceIdeal.walk sel t p) := by
      intro t ht p
      induction p generalizing t with
      | nil => exact ht
      | cons a p ih => exact ih _ (hchild t ht a)
    refine ⟨fun p => sel (TraceIdeal.walk sel s p),fun p => hsel _,fun p => ?_⟩
    rw [walk_labels]
    exact (trace_traceIdeal e X _).mpr (hsub _ (hwalk s hP p))

theorem trace_small_iff_full_small (e : Nat → BranchOn Nat) (X : Pred Nat) :
    TraceIdeal.LaverSmall e X [] ↔ FullSmall FinIdeal e X :=
  not_congr (lave_positive_iff_core e X [])

-- The least-increasing enumeration of any unbounded subset of omega is
-- onto the subset (not merely an infinite subenumeration).
noncomputable def enumNext (S : Pred Nat) (hS : Unbounded S) (lo : Nat) : Nat :=
  Classical.choose (Chromatic.least_nat (hS lo))

theorem enumNext_spec (S : Pred Nat) (hS : Unbounded S) (lo : Nat) :
    (lo ≤ enumNext S hS lo ∧ S (enumNext S hS lo)) ∧
      ∀ j, lo ≤ j ∧ S j → enumNext S hS lo ≤ j :=
  Classical.choose_spec (Chromatic.least_nat (hS lo))

noncomputable def enumerate (S : Pred Nat) (hS : Unbounded S) : Nat → Nat :=
  Nat.rec (enumNext S hS 0) (fun _ i => enumNext S hS (i+1))

theorem enumerate_increasing (S : Pred Nat) (hS : Unbounded S) :
    Increasing (enumerate S hS) :=
  Chromatic.increasing_of_steps (fun n =>
    Nat.lt_of_succ_le (enumNext_spec S hS (enumerate S hS n+1)).1.1)

theorem enumerate_mem (S : Pred Nat) (hS : Unbounded S) (i : Nat) :
    S (enumerate S hS i) := by
  cases i with
  | zero => exact (enumNext_spec S hS 0).1.2
  | succ i => exact (enumNext_spec S hS (enumerate S hS i+1)).1.2

theorem enumerate_onto (S : Pred Nat) (hS : Unbounded S) {m : Nat} (hm : S m) :
    ∃ n, enumerate S hS n = m := by
  have hex : ∃ n, m ≤ enumerate S hS n :=
    ⟨m,Chromatic.increasing_ge (enumerate_increasing S hS) m⟩
  obtain ⟨n,hn,hmin⟩ := Chromatic.least_nat hex
  cases n with
  | zero =>
    have he := (enumNext_spec S hS 0).2 m ⟨by omega,hm⟩
    exact ⟨0,Nat.le_antisymm he hn⟩
  | succ n =>
    have hlt : enumerate S hS n < m := by
      apply Classical.byContradiction
      intro h
      have := hmin n (by omega)
      omega
    have hle := (enumNext_spec S hS (enumerate S hS n+1)).2 m ⟨by omega,hm⟩
    exact ⟨n+1,Nat.le_antisymm hle hn⟩

theorem extends_split {X : Type} (b : BranchOn X) (s t : List X) :
    Extends b (s ++ t) ↔ Extends b s ∧ Extends (fun i => b (s.length+i)) t := by
  induction s generalizing b with
  | nil => simp [Extends]
  | cons a s ih =>
    constructor
    · rintro ⟨ha,h⟩
      obtain ⟨hs,ht⟩ := (ih (fun i => b (i+1))).mp h
      refine ⟨⟨ha,hs⟩,?_⟩
      have he : (fun i => b (s.length+i+1)) = (fun i => b ((a::s).length+i)) := by
        funext i; congr 1; simp; omega
      rwa [← he]
    · rintro ⟨⟨ha,hs⟩,ht⟩
      refine ⟨ha,(ih (fun i => b (i+1))).mpr ⟨hs,?_⟩⟩
      have he : (fun i => b (s.length+i+1)) = (fun i => b ((a::s).length+i)) := by
        funext i; congr 1; simp; omega
      rwa [he]

noncomputable def coneEnum (e : Nat → BranchOn Nat) (s : List Nat) (hd : DenseDictionary e) : Nat → Nat :=
  enumerate (fun i => Extends (e i) s) (hd s)

noncomputable def coneDict (e : Nat → BranchOn Nat) (s : List Nat) (hd : DenseDictionary e) :
    Nat → BranchOn Nat :=
  fun i n => e (coneEnum e s hd i) (s.length+n)

theorem coneEnum_mem (e : Nat → BranchOn Nat) (s : List Nat) (hd : DenseDictionary e) (i : Nat) :
    Extends (e (coneEnum e s hd i)) s := enumerate_mem (fun j => Extends (e j) s) (hd s) i

theorem coneEnum_increasing (e : Nat → BranchOn Nat) (s : List Nat) (hd : DenseDictionary e) :
    Increasing (coneEnum e s hd) := enumerate_increasing _ _

theorem coneEnum_onto (e : Nat → BranchOn Nat) (s : List Nat) (hd : DenseDictionary e)
    {m : Nat} (hm : Extends (e m) s) : ∃ i, coneEnum e s hd i = m :=
  enumerate_onto _ _ hm

theorem cone_injective {e : Nat → BranchOn Nat} {s : List Nat} (hd : DenseDictionary e)
    (he : Chromatic.Injective e) : Chromatic.Injective (coneDict e s hd) := by
  intro i j hij
  apply Chromatic.increasing_injective (coneEnum_increasing e s hd)
  apply he
  funext n
  by_cases hn : n < s.length
  · have h1 := (extends_iff_prefix _ _).mp (coneEnum_mem e s hd i)
    have h2 := (extends_iff_prefix _ _).mp (coneEnum_mem e s hd j)
    exact (prefix_eq_iff _ _ _).mp (h1.trans h2.symm) n hn
  · have hle : s.length ≤ n := by omega
    have hh := congrFun hij (n-s.length)
    have he : s.length + (n-s.length) = n := by omega
    simpa only [coneDict,he] using hh

theorem cone_trace (e : Nat → BranchOn Nat) (s : List Nat) (hd : DenseDictionary e)
    (X : Pred Nat) (t : List Nat) :
    Trace e X (s ++ t) ↔ Trace (coneDict e s hd) (Preimage (coneEnum e s hd) X) t := by
  constructor
  · intro h n
    obtain ⟨m,hm,hX,he⟩ := h (coneEnum e s hd n)
    obtain ⟨hes,het⟩ := (extends_split _ _ _).mp he
    obtain ⟨i,hi⟩ := coneEnum_onto e s hd hes
    have hni : n ≤ i := by
      apply Classical.byContradiction
      intro hn
      have hl : i < n := by omega
      have hh := coneEnum_increasing e s hd i n hl
      omega
    refine ⟨i,hni,?_,?_⟩
    · change X (coneEnum e s hd i); rw [hi]; exact hX
    · change Extends (fun j => e (coneEnum e s hd i) (s.length+j)) t
      rw [hi]; exact het
  · intro h n
    obtain ⟨i,hi,hX,he⟩ := h n
    refine ⟨coneEnum e s hd i,by have := Chromatic.increasing_ge (coneEnum_increasing e s hd) i; omega,
      hX,(extends_split _ _ _).mpr ⟨coneEnum_mem _ _ _ _,he⟩⟩

theorem cone_dense (e : Nat → BranchOn Nat) (s : List Nat) (hd : DenseDictionary e) :
    DenseDictionary (coneDict e s hd) :=
  fun t n => by
    have h := (cone_trace e s hd (fun _ => True) t).mp (fun n => by
      obtain ⟨i,hi,he⟩ := hd (s++t) n
      exact ⟨i,hi,trivial,he⟩)
    obtain ⟨i,hi,_,he⟩ := h n
    exact ⟨i,hi,he⟩

theorem core_cone {J : Ideal Nat} (e : Nat → BranchOn Nat) (s : List Nat)
    (hd : DenseDictionary e) (X : Pred Nat) :
    Core J (Trace e X) s ↔
      Core J (Trace (coneDict e s hd) (Preimage (coneEnum e s hd) X)) [] := by
  constructor
  · rintro ⟨P,hP,hsub,hpost⟩
    let Q : Tree Nat := fun t => P (s ++ t)
    refine ⟨Q,by simpa [Q] using hP,fun t ht => (cone_trace e s hd X t).mp (hsub _ ht),?_⟩
    intro t ht
    refine ⟨ht,?_⟩
    have h := (hpost (s++t) ht).2
    exact fun hs => h (J.down hs (fun a ha => by
      change P ((s++t)++[a]) at ha
      change P (s++(t++[a]))
      rwa [← List.append_assoc]))
  · rintro ⟨P,hP,hsub,hpost⟩
    let Q : Tree Nat := fun u => ∃ t, P t ∧ u = s++t
    refine ⟨Q,⟨[],hP,by simp⟩,?_,?_⟩
    · rintro u ⟨t,ht,rfl⟩
      exact (cone_trace e s hd X t).mpr (hsub _ ht)
    · rintro u ⟨t,ht,rfl⟩
      refine ⟨⟨t,ht,rfl⟩,fun hs => (hpost t ht).2 (J.down hs ?_)⟩
      intro a ha
      exact ⟨t++[a],ha,by rw [List.append_assoc]⟩

theorem local_small_reindex (e : Nat → BranchOn Nat) (s : List Nat) (hd : DenseDictionary e)
    (X : Pred Nat) :
    TraceIdeal.LaverSmall e X s ↔
      TraceIdeal.LaverSmall (coneDict e s hd) (Preimage (coneEnum e s hd) X) [] := by
  exact not_congr ((lave_positive_iff_core e X s).trans
    ((core_cone e s hd X).trans (lave_positive_iff_core _ _ []).symm))

#print axioms lave_positive_iff_core
#print axioms local_small_reindex
end IdealHierarchy
