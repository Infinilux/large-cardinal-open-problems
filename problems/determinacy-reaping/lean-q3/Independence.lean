import Std

/-!
# Bahrke–Trang, Question 3

Finite Boolean combinations may list the same requirement more than once.
Lengths therefore bound the number of prescribed coordinates from above.
A cylinder of length n still occupies at least the fraction 2^(-n).
-/
namespace BT
universe u v
variable {A : Type u} {X : Type v}
abbrev Pattern (A : Type u) := List (A × Bool)
def Holds (p : Pattern A) (f : A → Bool) : Prop := ∀ d ∈ p, f d.1 = d.2
def OK (p : Pattern A) : Prop := ∃ f, Holds p f
def Clash (p q : Pattern A) : Prop := ∀ f, Holds p f → Holds q f → False
def Fits (p : Pattern A) (f : A → Bool) := p.all fun d => f d.1 == d.2

@[simp] theorem fits (p : Pattern A) (f : A → Bool) : Fits p f = true ↔ Holds p f := by
  simp [Fits, List.all_eq_true, Holds]

private theorem monotone {Y : Type u} (l : List Y) {p q : Y → Bool}
    (h : ∀ x, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    have := h y
    simp only [List.countP_cons]
    split <;> split <;> first | omega | contradiction | grind

variable [DecidableEq A]
def put (a : A) (b : Bool) (f : A → Bool) (x : A) := if x = a then b else f x

def table : List A → List (A → Bool)
  | [] => [fun _ => false]
  | a :: s => (table s).map (put a false) ++ (table s).map (put a true)

private theorem size (s : List A) : (table s).length = 2 ^ s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [table, List.length_append, List.length_map, ih, List.length_cons, Nat.pow_succ]
    omega

def Covers (s : List A) (p : Pattern A) := ∀ d ∈ p, d.1 ∈ s

/-- Duplicating coordinates in the support list just repeats rows of the table. -/
theorem cylinder (s : List A) (p : Pattern A) (live : OK p) (cov : Covers s p) :
    2 ^ s.length ≤ 2 ^ p.length * (table s).countP (Fits p) := by
  induction s generalizing p with
  | nil =>
    cases p with
    | nil => exact Nat.le_refl 1
    | cons d p => exact absurd (cov d (by simp)) (by simp)
  | cons a s ih =>
    obtain ⟨g, hg⟩ := live
    let q := p.filter fun d => decide (d.1 ≠ a)
    have sub (d) (m : d ∈ q) : d ∈ p ∧ d.1 ≠ a := by simpa [q] using m
    have cq : Covers s q := by
      intro d m
      exact (List.mem_cons.mp (cov d (sub d m).1)).resolve_left (sub d m).2
    have low := ih q ⟨g, fun d m => hg d (sub d m).1⟩ cq
    have lift (b) (hb : ∀ d ∈ p, d.1 = a → b = d.2) :
        (table s).countP (Fits q) ≤ (table s).countP (Fits p ∘ put a b) := by
      apply monotone
      intro f m
      apply (fits _ _).mpr
      intro d hd
      by_cases e : d.1 = a
      · exact (ite_eq_left e).trans (hb d hd e)
      · exact (ite_eq_right e).trans ((fits _ _).mp m d (by simp [q, hd, e]))
    rw [List.length_cons, Nat.pow_succ, table, List.countP_append, List.countP_map,
        List.countP_map, Nat.mul_add]
    by_cases e : a ∈ p.map Prod.fst
    · obtain ⟨d, hd, ed⟩ := List.mem_map.mp e
      have strict : q.length < p.length := by
        have mm : d ∉ q := fun m => (sub d m).2 ed
        have sl : q.Sublist p := List.filter_sublist
        have ne : q ≠ p := fun eq => mm (eq.symm ▸ hd)
        exact Nat.lt_of_le_of_ne sl.length_le (fun eq => ne (sl.eq_of_length eq))
      have across := lift (g a) (fun r hr e => e ▸ hg r hr)
      have pp := Nat.pow_le_pow_right (n := 2) (by decide) strict
      rw [Nat.pow_succ] at pp
      have step := Nat.mul_le_mul pp across
      rw [Nat.mul_right_comm] at step
      cases bit : g a <;> rw [bit] at step <;> omega
    · have ent (b) := lift b (fun d hd e' => (e (List.mem_map.mpr ⟨d, hd, e'⟩)).elim)
      have pp := Nat.pow_le_pow_right (n := 2) (by decide) (show q.length ≤ p.length from
        List.length_filter_le _ _)
      have z := Nat.mul_le_mul pp (ent false)
      have o := Nat.mul_le_mul pp (ent true)
      omega


def mass : List (Pattern A) → List (A → Bool) → Nat
  | [], _ => 0
  | p :: ps, l => l.countP (Fits p) + mass ps l

omit [DecidableEq A] in
private theorem no_mass (ps : List (Pattern A)) (f : A → Bool)
    (miss : ∀ p ∈ ps, ¬ Holds p f) : mass ps [f] = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h : Fits p f = false := Bool.eq_false_iff.mpr fun e =>
      miss p (by simp) ((fits p f).mp e)
    simp [mass, h, ih (fun q m => miss q (by simp [m]))]

omit [DecidableEq A] in
private theorem one_row (ps : List (Pattern A)) (dis : ps.Pairwise Clash) (f : A → Bool) :
    mass ps [f] ≤ 1 := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    obtain ⟨cross, rest⟩ := List.pairwise_cons.mp dis
    cases h : Fits p f with
    | false => simpa [mass, List.countP_cons, h] using ih rest
    | true =>
      have z := no_mass ps f (fun q m => cross q m f ((fits p f).mp h))
      simp [mass, h, z]

omit [DecidableEq A] in
private theorem pack (ps : List (Pattern A)) (dis : ps.Pairwise Clash) (rows : List (A → Bool)) :
    mass ps rows ≤ rows.length := by
  have add (l r : List (A → Bool)) : mass ps (l ++ r) = mass ps l + mass ps r := by
    clear dis
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [mass, List.countP_append, ih]
      omega
  induction rows with
  | nil =>
    have := add [] []
    simp only [List.nil_append] at this
    simp only [List.length_nil]
    omega
  | cons f l ih =>
    rw [show f :: l = [f] ++ l from rfl, add, List.length_append]
    exact Nat.add_le_add (one_row ps dis f) ih

/-- The only pigeonhole estimate needed in the proof. No witnesses
are selected outside the finite list ps. -/
theorem finite_bound (ps : List (Pattern A)) (n : Nat) (dis : ps.Pairwise Clash)
    (live : ∀ p ∈ ps, OK p ∧ p.length ≤ n) : ps.length ≤ 2 ^ n := by
  let s := ps.flatMap fun p => p.map Prod.fst
  have lower (l : List (Pattern A)) (sub : l ⊆ ps) :
      l.length * 2 ^ s.length ≤ 2 ^ n * mass l (table s) := by
    induction l with
    | nil => simp [mass]
    | cons p l ih =>
      have mem := sub (List.mem_cons_self (a := p) (l := l))
      have cov : Covers s p := fun d hd =>
        List.mem_flatMap.mpr ⟨p, mem, List.mem_map.mpr ⟨d, hd, rfl⟩⟩
      have cu := cylinder s p (live p mem).1 cov
      have pw := Nat.pow_le_pow_right (n := 2) (by decide) (live p mem).2
      have one := Nat.le_trans cu (Nat.mul_le_mul_right _ pw)
      rw [List.length_cons, Nat.succ_mul, mass, Nat.mul_add, Nat.add_comm]
      exact Nat.add_le_add one (ih fun _ h => sub (List.mem_cons_of_mem _ h))
  have hi := pack ps dis (table s)
  rw [size] at hi
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (lower ps (fun _ h => h))
    (Nat.mul_le_mul_left _ hi)) (Nat.pow_pos (by decide))

abbrev Branch := Nat → Nat

def Hit (W : Branch → Pattern A → Prop) (n i : Nat) : Prop :=
  ∃ z p, z n = i ∧ p.length ≤ n ∧ W z p

/-- Only a finite list of different values at n is used at a time.
We carry the projected coordinate with each witness through the induction. -/
theorem projection (W : Branch → Pattern A → Prop)
    (live : ∀ z p, W z p → OK p)
    (apart : ∀ z y p q, z ≠ y → W z p → W y q → Clash p q)
    (n : Nat) (l : List Nat) (unique : l.Nodup) (all : ∀ i ∈ l, Hit W n i) :
    l.length ≤ 2 ^ n := by
  have selectFinite (r : List Nat) (nodup : r.Nodup) (inl : r ⊆ l) :
      ∃ ps : List (Pattern A), ps.length = r.length ∧ ps.Pairwise Clash ∧
        ∀ p ∈ ps, p.length ≤ n ∧ ∃ z, z n ∈ r ∧ W z p := by
    induction r with
    | nil => exact ⟨[], rfl, .nil, fun _ m => (List.not_mem_nil m).elim⟩
    | cons i r ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
      obtain ⟨z, p, zi, sz, wz⟩ := all i (inl (by simp))
      obtain ⟨ps, len, dis, mem⟩ := ih tail (fun _ h => inl (List.mem_cons_of_mem _ h))
      refine ⟨p :: ps, by simp [len], List.pairwise_cons.mpr ⟨?_, dis⟩, ?_⟩
      · intro q hq
        obtain ⟨y, ym, wy⟩ := (mem q hq).2
        apply apart z y p q _ wz wy
        intro e
        subst y
        exact fresh (zi ▸ ym)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨sz, z, by simp [zi], wz⟩
        · obtain ⟨b, y, ym, wy⟩ := mem q hq
          exact ⟨b, y, List.mem_cons_of_mem _ ym, wy⟩
  obtain ⟨ps, len, dis, mem⟩ := selectFinite l unique (fun _ h => h)
  rw [← len]
  apply finite_bound ps n dis
  intro p hp
  obtain ⟨b, z, _, wz⟩ := mem p hp
  exact ⟨live z p wz, b⟩

private def digits : Nat → List Nat
  | 0 => []
  | n+1 => n :: digits n

private theorem digits_spec (n : Nat) :
    (digits n).Nodup ∧ (digits n).length = n ∧ ∀ i ∈ digits n, i < n := by
  induction n with
  | zero => exact ⟨.nil,rfl,fun _ m => (List.not_mem_nil m).elim⟩
  | succ n ih =>
    rw [digits]
    refine ⟨List.nodup_cons.mpr ⟨fun e => Nat.lt_irrefl _ (ih.2.2 n e),ih.1⟩,
      congrArg Nat.succ ih.2.1, ?_⟩
    intro i h
    rcases List.mem_cons.mp h with rfl | m
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih.2.2 i m)

/-- A direct diagonal proof, avoiding a simultaneous choice of patterns.
The only tests are classical truth values of individual propositions.
At coordinate n take the first omitted in decreasing order value from 0,...,2^n. -/
theorem diagonal (W : Branch → Pattern A → Prop)
    (live : ∀ z p, W z p → OK p)
    (apart : ∀ z y p q, z ≠ y → W z p → W y q → Clash p q)
    (test : ∀ n i, Decidable (Hit W n i)) : ∃ z, ∀ p, ¬ W z p := by
  let missing (n i : Nat) : Bool := @decide _ (test n i) |>.not
  let search (n : Nat) := (digits (2 ^ n + 1)).find? (missing n)
  let z (n : Nat) := (search n).getD 0
  have spec (n i : Nat) : missing n i = true ↔ ¬ Hit W n i := by
    unfold missing
    cases test n i with
    | isTrue h => simp [h]
    | isFalse h => simp [h]
  have gap (n : Nat) : ¬ Hit W n (z n) := by
    unfold z
    cases h : search n with
    | some i => exact (spec n i).mp (List.find?_some h)
    | none =>
      have bad := List.find?_eq_none.mp h
      have total (i) (hi : i ∈ digits (2 ^ n + 1)) : Hit W n i := by
        cases test n i with
        | isTrue e => exact e
        | isFalse e => exact (bad i hi ((spec n i).mpr e)).elim
      have bound := projection W live apart n _ (digits_spec _).1 total
      rw [(digits_spec _).2.1] at bound
      exact (Nat.not_succ_le_self _ bound).elim
  exact ⟨z, fun p h => gap p.length ⟨z,p,rfl,Nat.le_refl _,h⟩⟩


abbrev Real := Nat → Bool
def flip (t : Real) : Real := fun i => !t i
def row (F : A → X → Bool) (x : X) (a : A) := F a x
def Independent (I : (X → Prop) → Prop) (F : A → X → Bool) :=
  ∀ p, OK p → ¬ I (fun x => Holds p (row F x))

/-- Only the finite-union and downward closure properties are used. -/
structure Ideal (I : (X → Prop) → Prop) : Prop where
  empty : I (fun _ => False)
  cover : ∀ {B C D}, I B → I C → (∀ x, D x → B x ∨ C x) → I D

/-- The countable subfamily and enumeration of the signatures realized
on the ordinal. An enumeration can repeat signatures. -/
structure Fibers (F : A → X → Bool) where
  seq : Nat → A
  inj : Function.Injective seq
  index : X → Nat
  sig : Nat → Real
  readBit : ∀ x m, F (seq m) x = sig (index x) m

variable {F : A → X → Bool} {I : (X → Prop) → Prop}
variable (S : Fibers F)

omit [DecidableEq A] in
private theorem fresh (em : ∀ P : Prop, P ∨ ¬ P) (l : List A) :
    ∃ k, ∀ m, k ≤ m → S.seq m ∉ l := by
  induction l with
  | nil => exact ⟨0,fun _ _ => List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨k, h⟩ := ih
    cases em (∃ i, S.seq i = a) with
    | inr no =>
      exact ⟨k,fun m hm e => (List.mem_cons.mp e).elim (fun eq => no ⟨m,eq⟩) (h m hm)⟩
    | inl yes =>
      obtain ⟨i, hi⟩ := yes
      refine ⟨k+i+1, fun m hm e => ?_⟩
      rcases List.mem_cons.mp e with me | mem
      · have := S.inj (me.trans hi.symm)
        omega
      · exact h m (by omega) mem

theorem avoid (em : ∀ P : Prop, P ∨ ¬ P) (p : Pattern A) (hp : OK p) (k : Nat) :
    ∃ q, OK q ∧ ∀ x, Holds q (row F x) → Holds p (row F x) ∧ k ≤ S.index x := by
  induction k with
  | zero => exact ⟨p,hp,fun _ h => ⟨h,Nat.zero_le _⟩⟩
  | succ k ih =>
    obtain ⟨q, ⟨g, hg⟩, hq⟩ := ih
    obtain ⟨m, unused⟩ := fresh S em (q.map Prod.fst)
    let b := !(S.sig k m)
    refine ⟨(S.seq m,b) :: q, ⟨put (S.seq m) b g, ?_⟩, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · simp [put]
      · have ne : d.1 ≠ S.seq m := fun e =>
          unused m (Nat.le_refl _) (List.mem_map.mpr ⟨d,hd,e⟩)
        exact (ite_eq_right ne).trans (hg d hd)
    · intro x h
      obtain ⟨hold, lower⟩ := hq x (fun d hd => h d (List.mem_cons_of_mem _ hd))
      have bit : F (S.seq m) x = !(S.sig k m) := h _ List.mem_cons_self
      rw [S.readBit] at bit
      have ne : S.index x ≠ k := by
        intro e
        rw [e] at bit
        cases hh : S.sig k m <;> simp [hh] at bit
      exact ⟨hold, by omega⟩

def Witness (I : (X → Prop) → Prop) (F : A → X → Bool) (idx : X → Nat)
    (t : Real) (p : Pattern A) := OK p ∧ I (fun x => Holds p (row F x) ∧ t (idx x) = false)

def Good (I : (X → Prop) → Prop) (F : A → X → Bool) (idx : X → Nat) (t : Real) :=
  ∃ p, Witness I F idx t p

def ADPair (t u : Real) := ∃ k, ∀ i, k ≤ i → t i = true → u i = false

/-- Any two witnesses at almost-disjoint reals clash. -/
theorem incompatible (em : ∀ P : Prop, P ∨ ¬ P) (id : Ideal I) (ind : Independent I F)
    {t u : Real} {p q : Pattern A} (ad : ADPair t u)
    (wp : Witness I F S.index t p) (wq : Witness I F S.index u q) : Clash p q := by
  intro f pf qf
  obtain ⟨k, dis⟩ := ad
  have live : OK (p ++ q) := ⟨f, fun d hd => (List.mem_append.mp hd).elim (pf d) (qf d)⟩
  obtain ⟨r, ok, spec⟩ := avoid S em (p ++ q) live k
  apply ind r ok
  apply id.cover wp.2 wq.2
  intro x h
  obtain ⟨both, low⟩ := spec x h
  cases e : t (S.index x) with
  | false => exact Or.inl ⟨fun d hd => both d (List.mem_append.mpr (.inl hd)), rfl⟩
  | true => exact Or.inr ⟨fun d hd => both d (List.mem_append.mpr (.inr hd)), dis _ low e⟩



/-- The local category facts for this one set of reals. The second
clause uses the Baire property and Miller's perfect almost-disjoint
family lemma. Its branches can be indexed by Baire space. -/
structure Category (G : Real → Prop) where
  meager : Prop
  avoidBoth : meager → ∃ t, ¬ G t ∧ ¬ G (flip t)
  miller : ¬ meager → ∃ P : Branch → Real, (∀ z, G (P z)) ∧
    ∀ z y, z ≠ y → ADPair (P z) (P y)

/-- Classical truth values. No operation selects an element of a
nonempty set. In particular this is not a choice function for W. -/
structure Logic where
  value : ∀ P : Prop, Decidable P

theorem Logic.cases (L : Logic) (P : Prop) : P ∨ ¬ P := by
  cases L.value P with
  | isTrue h => exact Or.inl h
  | isFalse h => exact Or.inr h

omit [DecidableEq A] in
theorem splitter (L : Logic) (id : Ideal I) (ind : Independent I F)
    (cat : Category (Good I F S.index)) :
    ∃ U : X → Bool, ∀ p, OK p → ∀ b, ¬ I (fun x => Holds p (row F x) ∧ U x = b) := by
  letI : DecidableEq A := fun a b => L.value (a = b)
  have m : cat.meager := by
    rcases L.cases cat.meager with h | non
    · exact h
    obtain ⟨P, good, ad⟩ := cat.miller non
    let W (z) := Witness I F S.index (P z)
    have clash (z y : Branch) (p q : Pattern A) (ne : z ≠ y) (w : W z p) (v : W y q) :
        Clash p q := incompatible S L.cases id ind (ad z y ne) w v
    obtain ⟨z, no⟩ := diagonal W (fun _ _ w => w.1) clash (fun n i => L.value (Hit W n i))
    obtain ⟨p, w⟩ := good z
    exact (no p w).elim
  obtain ⟨t, a, b⟩ := cat.avoidBoth m
  refine ⟨fun x => t (S.index x), fun p ok bit bad => ?_⟩
  cases bit with
  | false => exact a ⟨p, ok, bad⟩
  | true =>
    apply b
    refine ⟨p, ok, id.cover bad bad ?_⟩
    intro x hx
    exact Or.inl ⟨hx.1, by simpa [flip] using hx.2⟩

def add (F : A → X → Bool) (U : X → Bool) : Option A → X → Bool
  | none => U
  | some a => F a

private def old : Pattern (Option A) → Pattern A
  | [] => []
  | (none, _) :: p => old p
  | (some a,b) :: p => (a,b) :: old p

omit [DecidableEq A] in
private theorem restrict (p : Pattern (Option A)) (f : Option A → Bool)
    (h : Holds p f) : Holds (old p) (fun a => f (some a)) := by
  induction p with
  | nil => exact fun _ m => (List.not_mem_nil m).elim
  | cons d p ih =>
    have ht := ih (fun a m => h a (List.mem_cons_of_mem _ m))
    rcases d with ⟨_|a,b⟩
    · exact ht
    · intro e m
      rcases List.mem_cons.mp (show e ∈ (a,b) :: old p from m) with rfl | m
      · exact h _ List.mem_cons_self
      · exact ht e m

omit [DecidableEq A] in
private theorem insert (p : Pattern (Option A)) (g f : Option A → Bool)
    (h : Holds p g) (k : Holds (old p) (fun a => f (some a))) (e : f none = g none) :
    Holds p f := by
  induction p with
  | nil => exact fun _ m => (List.not_mem_nil m).elim
  | cons d p ih =>
    have ht := ih (fun a m => h a (List.mem_cons_of_mem _ m))
    rcases d with ⟨_|a,b⟩
    · intro r m
      rcases List.mem_cons.mp m with rfl | m
      · exact e.trans (h _ List.mem_cons_self)
      · exact ht k r m
    · rw [old] at k
      intro r m
      rcases List.mem_cons.mp m with rfl | m
      · exact k _ List.mem_cons_self
      · exact ht (fun d md => k d (List.mem_cons_of_mem _ md)) r m

omit [DecidableEq A] in
/-- A strict independent extension, for arbitrary proper ideals under
the stated countable-signature and local category inputs. -/
theorem q3 (L : Logic) (id : Ideal I) (ind : Independent I F)
    (cat : Category (Good I F S.index)) :
    ∃ U, (∀ a, U ≠ F a) ∧ Independent I (add F U) := by
  obtain ⟨U, split⟩ := splitter S L id ind cat
  refine ⟨U, ?_, ?_⟩
  · intro a e
    have ok : OK [(a,true)] := ⟨fun _ => true, fun d m => by
      have eq := List.mem_singleton.mp m
      rw [eq]⟩
    apply split _ ok false
    apply id.cover id.empty id.empty
    intro x hx
    have pos : F a x = true := hx.1 _ List.mem_cons_self
    have neg : U x = false := hx.2
    rw [e, pos] at neg
    contradiction
  · intro p ok bad
    obtain ⟨g,h⟩ := ok
    apply split (old p) ⟨_, restrict p g h⟩ (g none)
    apply id.cover bad bad
    intro x hx
    exact Or.inl (insert p g (row (add F U) x) h hx.1 hx.2)

#print axioms finite_bound
#print axioms projection
#print axioms diagonal
#print axioms incompatible
#print axioms splitter
#print axioms q3
end BT
