import IdealDerivative
import CrossSeparation

namespace IdealHierarchy
open Chromatic (Increasing Unbounded)

abbrev BranchOn (X : Type) := Nat → X

def Extends {X : Type} (b : BranchOn X) : List X → Prop
  | [] => True
  | a :: s => b 0 = a ∧ Extends (fun i => b (i+1)) s

theorem extends_append {X : Type} {b : BranchOn X} {s t : List X}
    (h : Extends b (s ++ t)) : Extends b s := by
  induction s generalizing b with
  | nil => trivial
  | cons a s ih => exact ⟨h.1,ih h.2⟩

def Trace {X : Type} (e : Nat → BranchOn X) (P : Pred Nat) : Tree X :=
  fun s => Unbounded (fun i => P i ∧ Extends (e i) s)

theorem trace_prefix {X : Type} (e : Nat → BranchOn X) (P : Pred Nat) :
    PrefixClosed (Trace e P) := by
  intro s t ht n
  obtain ⟨i,hi,hP,he⟩ := ht n
  exact ⟨i,hi,hP,extends_append he⟩

def FullSmall {X : Type} (J : Ideal X) (e : Nat → BranchOn X) (P : Pred Nat) : Prop :=
  ¬ Core J (Trace e P) []

def StageSmall {X I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    (J : Ideal X) (e : Nat → BranchOn X) (i : I) (P : Pred Nat) : Prop :=
  ¬ Iterate wf J (Trace e P) i []

def DenseDictionary {X : Type} (e : Nat → BranchOn X) : Prop :=
  ∀ s : List X, Unbounded (fun i => Extends (e i) s)

def BlockBranch {X : Type} (b : BranchOn X) : BranchOn (X × X) :=
  fun n => (b (2*n),b (2*n+1))

theorem extends_block {X : Type} (b : BranchOn X) (p : List (X × X)) :
    Extends (BlockBranch b) p ↔ Extends b (Flatten p) := by
  induction p generalizing b with
  | nil => exact Iff.rfl
  | cons a p ih =>
    rcases a with ⟨a,b'⟩
    have he : (fun i => BlockBranch b (i+1)) = BlockBranch (fun i => b (i+1+1)) := by
      funext i
      unfold BlockBranch
      congr 2 <;> omega
    change ((b 0,b 1) = (a,b') ∧ Extends (fun i => BlockBranch b (i+1)) p) ↔
      (b 0 = a ∧ b 1 = b' ∧ Extends (fun i => b (i+1+1)) (Flatten p))
    rw [he,ih]
    exact ⟨fun h => ⟨congrArg Prod.fst h.1,congrArg Prod.snd h.1,h.2⟩,
      fun h => ⟨Prod.ext h.1 h.2.1,h.2.2⟩⟩

theorem trace_block {X : Type} (e : Nat → BranchOn X) (P : Pred Nat) :
    Trace (fun i => BlockBranch (e i)) P = Block (Trace e P) := by
  funext p
  exact propext ⟨fun h n => by obtain ⟨i,hi,hp,he⟩ := h n; exact ⟨i,hi,hp,(extends_block _ _).mp he⟩,
    fun h n => by obtain ⟨i,hi,hp,he⟩ := h n; exact ⟨i,hi,hp,(extends_block _ _).mpr he⟩⟩

theorem block_full_small {X : Type} (J : Ideal X) (e : Nat → BranchOn X) (P : Pred Nat) :
    FullSmall (Fubini J J) (fun i => BlockBranch (e i)) P ↔ FullSmall J e P := by
  unfold FullSmall
  rw [trace_block, block_core J (trace_prefix e P)]
  rfl

theorem block_dense {X : Type} {e : Nat → BranchOn X} (he : DenseDictionary e) :
    DenseDictionary (fun i => BlockBranch (e i)) := by
  intro p n
  obtain ⟨i,hi,h⟩ := he (Flatten p) n
  exact ⟨i,hi,(extends_block _ _).mpr h⟩

-- The finite Fubini square is strictly above Fin in the Katetov order.
theorem fubini_fin_not_le_fin : ¬ Katetov (Fubini FinIdeal FinIdeal) FinIdeal := by
  classical
  rintro ⟨f,hf⟩
  by_cases hrow : ∃ a, Unbounded (fun i => (f i).1 = a)
  · obtain ⟨a,ha⟩ := hrow
    let P : Pred (Nat × Nat) := fun p => p.1 = a
    have hsmall : (Fubini FinIdeal FinIdeal).small P := by
      refine ⟨a+1,fun n hn hh => ?_⟩
      apply hh
      exact ⟨0,fun m _ hp => by change n = a at hp; omega⟩
    exact ((not_bounded_iff_unbounded _).mpr ha) (hf P hsmall)
  · have hbounded : ∀ a, Bounded (fun i => (f i).1 = a) :=
      fun a => Chromatic.not_unbounded_bound (fun h => hrow ⟨a,h⟩)
    have hlow : ∀ v, Bounded (fun i => (f i).1 ≤ v) := by
      intro v
      induction v with
      | zero =>
        obtain ⟨N,hN⟩ := hbounded 0
        exact ⟨N,fun i hi hv => hN i hi (by omega)⟩
      | succ v ih =>
        obtain ⟨N,hN⟩ := ih
        obtain ⟨M,hM⟩ := hbounded (v+1)
        refine ⟨max N M,fun i hi hv => ?_⟩
        by_cases he : (f i).1 = v+1
        · exact hM i (by omega) he
        · exact hN i (by omega) (by omega)
    have hsel : ∀ lo value, ∃ i ≥ lo, True ∧ value < (f i).1 := by
      intro lo value
      obtain ⟨N,hN⟩ := hlow value
      let i := max lo N
      exact ⟨i,by omega,trivial,Nat.lt_of_not_ge (hN i (by omega))⟩
    obtain ⟨a,ha,hrows,_⟩ := Chromatic.select_increasing (P := fun _ => True) (fun i => (f i).1) hsel
    let P : Pred (Nat × Nat) := fun p => ∃ i, f (a i) = p
    have hsmall : (Fubini FinIdeal FinIdeal).small P := by
      refine ⟨0,fun k _ hh => ?_⟩
      apply hh
      by_cases he : ∃ m, P (k,m)
      · obtain ⟨m,i,hi⟩ := he
        refine ⟨m+1,fun l hl hp => ?_⟩
        obtain ⟨j,hj⟩ := hp
        have heq : (f (a j)).1 = (f (a i)).1 := (congrArg Prod.fst hj).trans (congrArg Prod.fst hi).symm
        have hij := Chromatic.increasing_injective hrows heq
        subst j
        have hh : (k,m) = (k,l) := hi.symm.trans hj
        have := congrArg Prod.snd hh
        omega
      · exact ⟨0,fun m _ h => he ⟨m,h⟩⟩
    have hunb : Unbounded (Preimage f P) :=
      fun n => ⟨a n,Chromatic.increasing_ge ha n,n,rfl⟩
    exact ((not_bounded_iff_unbounded _).mpr hunb) (hf P hsmall)

-- A concrete bijective coding, so the counterexample can use ideals
-- on omega rather than an unmentioned change of countable domain.
def triangular : Nat → Nat
  | 0 => 0
  | n+1 => triangular n+n+1

theorem triangular_increasing : Increasing triangular :=
  Chromatic.increasing_of_steps (fun n => by rw [triangular]; omega)

def pairCode (p : Nat × Nat) : Nat := triangular (p.1+p.2)+p.1

theorem pairCode_injective : Chromatic.Injective pairCode := by
  intro x y h
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change triangular (a+b)+a = triangular (c+d)+c at h
  have hbad : ∀ a b c d, a+b < c+d →
      triangular (a+b)+a ≠ triangular (c+d)+c := by
    intro a b c d hs he
    have hle : triangular (a+b+1) ≤ triangular (c+d) := by
      by_cases hh : a+b+1 = c+d
      · rw [hh]; exact Nat.le_refl _
      · exact Nat.le_of_lt (triangular_increasing _ _ (by omega))
    rw [triangular] at hle
    omega
  rcases Nat.lt_trichotomy (a+b) (c+d) with hh | hh | hh
  · exact False.elim (hbad a b c d hh h)
  · rw [hh] at h
    exact Prod.ext (by omega) (by omega)
  · exact False.elim (hbad c d a b hh h.symm)

theorem pairCode_surjective (n : Nat) : ∃ p, pairCode p = n := by
  induction n with
  | zero => exact ⟨(0,0),rfl⟩
  | succ n ih =>
    obtain ⟨⟨a,b⟩,h⟩ := ih
    change triangular (a+b)+a = n at h
    cases b with
    | zero =>
      refine ⟨(0,a+1),?_⟩
      change triangular (0+(a+1))+0 = n+1
      rw [Nat.zero_add,triangular]
      simp only [Nat.add_zero] at h ⊢
      omega
    | succ b =>
      refine ⟨(a+1,b),?_⟩
      change triangular (a+1+b)+(a+1) = n+1
      have he : a+1+b = a+(b+1) := by omega
      rw [he]
      omega

noncomputable def pairDecode (n : Nat) : Nat × Nat :=
  Classical.choose (pairCode_surjective n)

theorem code_decode (n : Nat) : pairCode (pairDecode n) = n :=
  Classical.choose_spec (pairCode_surjective n)

theorem decode_code (p : Nat × Nat) : pairDecode (pairCode p) = p :=
  pairCode_injective (code_decode (pairCode p))

def SquareIdeal : Ideal Nat where
  small P := (Fubini FinIdeal FinIdeal).small (Preimage pairCode P)
  empty := (Fubini FinIdeal FinIdeal).empty
  down := fun h he => (Fubini FinIdeal FinIdeal).down h (fun _p hp => he _ hp)
  union := (Fubini FinIdeal FinIdeal).union
  proper := (Fubini FinIdeal FinIdeal).proper

theorem square_not_le_fin : ¬ Katetov SquareIdeal FinIdeal := by
  rintro ⟨f,hf⟩
  apply fubini_fin_not_le_fin
  refine ⟨fun n => pairDecode (f n),fun P hp => ?_⟩
  have hsmall : SquareIdeal.small (Preimage pairDecode P) := by
    change (Fubini FinIdeal FinIdeal).small (fun p => P (pairDecode (pairCode p)))
    simpa only [decode_code] using hp
  exact hf _ hsmall

theorem extends_map {X Y : Type} {f : X → Y} {b : BranchOn X} {s : List X}
    (h : Extends b s) : Extends (fun n => f (b n)) (s.map f) := by
  induction s generalizing b with
  | nil => trivial
  | cons a s ih => exact ⟨congrArg f h.1,ih h.2⟩

theorem extends_map_iff {X Y : Type} {f : X → Y} (hf : Chromatic.Injective f)
    {b : BranchOn X} {s : List X} :
    Extends (fun n => f (b n)) (s.map f) ↔ Extends b s := by
  constructor
  · intro h
    induction s generalizing b with
    | nil => trivial
    | cons a s ih => exact ⟨hf h.1,ih h.2⟩
  · exact extends_map

theorem map_pair_inverse (p : List (Nat × Nat)) : (p.map pairCode).map pairDecode = p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [decode_code,ih]

theorem map_nat_inverse (p : List Nat) : (p.map pairDecode).map pairCode = p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [code_decode,ih]

noncomputable def codedBlock (e : Nat → BranchOn Nat) : Nat → BranchOn Nat :=
  fun i n => pairCode (BlockBranch (e i) n)

theorem coded_block_full_small (e : Nat → BranchOn Nat) (P : Pred Nat) :
    FullSmall SquareIdeal (codedBlock e) P ↔ FullSmall FinIdeal e P := by
  rw [← block_full_small FinIdeal e P]
  unfold FullSmall
  apply not_congr
  constructor
  · intro h
    have hs : ∀ s, Trace (codedBlock e) P s →
        Trace (fun i => BlockBranch (e i)) P (MapNode pairDecode s) := by
      intro s ht n
      obtain ⟨i,hi,hp,he⟩ := ht n
      have h := extends_map (f := pairDecode) he
      exact ⟨i,hi,hp,by simpa only [codedBlock,decode_code,MapNode] using h⟩
    have hf : ∀ P : Pred (Nat × Nat), (Fubini FinIdeal FinIdeal).small P →
      SquareIdeal.small (Preimage pairDecode P) := by
      intro P hP
      change (Fubini FinIdeal FinIdeal).small (fun p => P (pairDecode (pairCode p)))
      simpa only [decode_code] using hP
    exact core_simulation hf hs [] h
  · intro h
    have hs : ∀ s, Trace (fun i => BlockBranch (e i)) P s →
        Trace (codedBlock e) P (MapNode pairCode s) := by
      intro s ht n
      obtain ⟨i,hi,hp,he⟩ := ht n
      exact ⟨i,hi,hp,extends_map he⟩
    exact core_simulation (J := SquareIdeal) (K := Fubini FinIdeal FinIdeal)
      (f := pairCode) (fun _ h => h) hs [] h

theorem coded_block_dense {e : Nat → BranchOn Nat} (he : DenseDictionary e) :
    DenseDictionary (codedBlock e) := by
  intro s n
  obtain ⟨i,hi,h⟩ := block_dense he (s.map pairDecode) n
  have h' := extends_map (f := pairCode) h
  rw [map_nat_inverse] at h'
  exact ⟨i,hi,h'⟩

-- Directly on two dense dictionaries for the same countable point set,
-- the full trace ideals are isomorphic by the identity, whereas the
-- original ideals are not Katetov comparable in that direction.
theorem full_reflection_counterexample {e : Nat → BranchOn Nat} (he : DenseDictionary e) :
    DenseDictionary (codedBlock e) ∧
    (∀ P, FullSmall SquareIdeal (codedBlock e) P ↔ FullSmall FinIdeal e P) ∧
    ¬ Katetov SquareIdeal FinIdeal :=
  ⟨coded_block_dense he,coded_block_full_small e,square_not_le_fin⟩

#print axioms full_reflection_counterexample
end IdealHierarchy
