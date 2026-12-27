import Lean

set_option autoImplicit false
namespace ParityTorus

/-- Vertex 3*i+j is row j, column i. Both cycle factors have three vertices. -/
def adjacent (u v : Nat) : Bool :=
  ((u / 3 == v / 3) && !(u % 3 == v % 3)) ||
  ((u % 3 == v % 3) && !(u / 3 == v / 3))

def vertices : List Nat := List.range 9

def oddAt (pattern : List Bool) (v : Nat) : Bool := pattern.getD v false

def legal (pattern : List Bool) (earlier : List Nat) (v : Nat) : Bool :=
  ((earlier.countP (adjacent v) % 2 == 1) == oddAt pattern v)

def OrderLegal (p : List Bool) (earlier : List Nat) : List Nat → Prop
  | [] => True
  | v :: tail => legal p earlier v = true ∧ OrderLegal p (v :: earlier) tail

/-- Search only legal next choices; fuel bounds the remaining length. -/
def search (p : List Bool) (fuel : Nat) (earlier rem : List Nat) : Bool :=
  match fuel with
  | 0 => rem.isEmpty
  | n+1 => rem.isEmpty ||
    rem.any (fun v => legal p earlier v && search p n (v :: earlier) (rem.erase v))

theorem search_iff {p : List Bool} {n : Nat} {prev rem : List Nat}
    (h : rem.length ≤ n) :
    search p n prev rem = true ↔ ∃ l, l.Perm rem ∧ OrderLegal p prev l := by
  induction n generalizing prev rem with
  | zero =>
    cases rem with
    | nil => simp [search, OrderLegal]
    | cons x xs => simp at h
  | succ n ih =>
    constructor
    · intro hs
      simp only [search, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, Bool.and_eq_true] at hs
      rcases hs with hr | ⟨v, hv, hl, ht⟩
      · subst rem
        exact ⟨[], .refl _, trivial⟩
      · have hlen : (rem.erase v).length ≤ n := by
          rw [List.length_erase_of_mem hv]
          omega
        obtain ⟨l, hp, hh⟩ := (ih hlen).mp ht
        exact ⟨v :: l, (hp.cons v).trans (List.perm_cons_erase hv).symm, hl, hh⟩
    · rintro ⟨l, hp, hl⟩
      simp only [search, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, Bool.and_eq_true]
      cases l with
      | nil => exact Or.inl hp.nil_eq.symm
      | cons v tail =>
        have hv : v ∈ rem := hp.mem_iff.mp (by simp)
        have hlen : (rem.erase v).length ≤ n := by
          rw [List.length_erase_of_mem hv]
          omega
        have ht : tail.Perm (rem.erase v) := by
          simpa only [List.erase_cons_head] using hp.erase v
        exact Or.inr ⟨v,hv,hl.1,(ih hlen).mpr ⟨tail,ht,hl.2⟩⟩

def evenVertices (p : List Bool) : List Nat := vertices.filter (fun v => ! oddAt p v)

def lineTriples : List (List Nat) :=
  [[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8]]

def criterion (p : List Bool) : Bool :=
  (p.countP id % 2 == 0) &&
  decide (2 ≤ (evenVertices p).length) &&
  !(lineTriples.contains (evenVertices p))

theorem adjacent_symm (u v : Nat) : adjacent u v = adjacent v u := by
  simp only [adjacent, Bool.beq_comm (a := u / 3) (b := v / 3),
    Bool.beq_comm (a := u % 3) (b := v % 3)]

def totalIndeg (prev : List Nat) : List Nat → Nat
  | [] => 0
  | v :: tail => prev.countP (adjacent v) + totalIndeg (v::prev) tail

theorem totalIndeg_preperm {l x y : List Nat} (h : x.Perm y) :
    totalIndeg x l = totalIndeg y l := by
  induction l generalizing x y with
  | nil => rfl
  | cons a as ih => simp only [totalIndeg, h.countP_eq, ih (h.cons a)]

theorem totalIndeg_perm {l r : List Nat} (h : l.Perm r) (prev : List Nat) :
    totalIndeg prev l = totalIndeg prev r := by
  induction h generalizing prev with
  | nil => rfl
  | cons a h ih => simp only [totalIndeg, ih]
  | swap a b tail =>
    have ht : totalIndeg (a :: b :: prev) tail = totalIndeg (b :: a :: prev) tail :=
      totalIndeg_preperm (List.Perm.swap b a prev)
    simp only [totalIndeg, List.countP_cons, ht, adjacent_symm a b]
    omega
  | trans hl hr il ir => exact (il prev).trans (ir prev)

theorem legal_parity {p : List Bool} {prev l : List Nat} (h : OrderLegal p prev l) :
    totalIndeg prev l % 2 = l.countP (oddAt p) % 2 := by
  induction l generalizing prev with
  | nil => rfl
  | cons v tail ih =>
    have hv := h.1
    have ht := ih h.2
    simp only [totalIndeg, List.countP_cons]
    unfold legal at hv
    have he : ((prev.countP (adjacent v) % 2) == 1) = oddAt p v := beq_iff_eq.mp hv
    by_cases hh : oddAt p v = true
    · have h1 : prev.countP (adjacent v) % 2 = 1 := by simpa [hh] using he
      simp only [hh, ite_true]
      omega
    · have h1 : (prev.countP (adjacent v) % 2) ≠ 1 := by
        intro hh'
        apply hh
        simp [hh'] at he
        exact he
      simp only [hh, Bool.false_eq_true, ite_false]
      omega

theorem pattern_lookup (p : List Bool) :
    (List.range p.length).map (oddAt p) = p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      oddAt, List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
    exact congrArg (List.cons b) ih

theorem odd_count_even {p : List Bool} (h : p.length = 9) {l : List Nat}
    (hp : l.Perm vertices) (hl : OrderLegal p [] l) : p.countP id % 2 = 0 := by
  have he : totalIndeg [] vertices % 2 = 0 := by decide +kernel
  have hm := legal_parity hl
  rw [totalIndeg_perm hp [], he, hp.countP_eq] at hm
  have hmap := pattern_lookup p
  rw [h, ← show vertices = List.range 9 from rfl] at hmap
  have hc := congrArg (List.countP id) hmap
  rw [List.countP_map] at hc
  change vertices.countP (oddAt p) = p.countP id at hc
  rw [hc] at hm
  exact hm.symm

def agrees (p : List Bool) : Bool :=
  if p.countP id % 2 = 0 then search p 9 [] vertices == criterion p else true

/-- Check each pref block separately so the trusted checks do not hold
the entire search tree in memory at once. -/
def checkExt (pref : List Bool) : Nat → Bool
  | 0 => agrees pref
  | n+1 => checkExt (false :: pref) n && checkExt (true :: pref) n

theorem checkExt_step {pref : List Bool} {n : Nat}
    (hf : checkExt (false :: pref) n = true)
    (ht : checkExt (true :: pref) n = true) :
    checkExt pref (n+1) = true := by simp [checkExt,hf,ht]

theorem checkExt_sound {pref tail : List Bool} {n : Nat}
    (h : checkExt pref n = true) (ht : tail.length = n) :
    agrees (tail.reverse ++ pref) = true := by
  induction n generalizing pref tail with
  | zero =>
    have he : tail = [] := by simpa using ht
    subst tail
    simpa [checkExt] using h
  | succ n ih =>
    cases tail with
    | nil => simp at ht
    | cons b tail =>
      have hn : tail.length = n := Nat.succ.inj ht
      simp only [checkExt, Bool.and_eq_true] at h
      cases b
      · simpa [List.reverse_cons, List.append_assoc] using ih h.1 hn
      · simpa [List.reverse_cons, List.append_assoc] using ih h.2 hn

private theorem block_0000000 : checkExt [false, false, false, false, false, false, false] 2 = true := by decide +kernel
private theorem block_0000001 : checkExt [true, false, false, false, false, false, false] 2 = true := by decide +kernel
private theorem block_0000010 : checkExt [false, true, false, false, false, false, false] 2 = true := by decide +kernel
private theorem block_0000011 : checkExt [true, true, false, false, false, false, false] 2 = true := by decide +kernel
private theorem block_0000100 : checkExt [false, false, true, false, false, false, false] 2 = true := by decide +kernel
private theorem block_0000101 : checkExt [true, false, true, false, false, false, false] 2 = true := by decide +kernel
private theorem block_0000110 : checkExt [false, true, true, false, false, false, false] 2 = true := by decide +kernel
private theorem block_0000111 : checkExt [true, true, true, false, false, false, false] 2 = true := by decide +kernel
private theorem block_0001000 : checkExt [false, false, false, true, false, false, false] 2 = true := by decide +kernel
private theorem block_0001001 : checkExt [true, false, false, true, false, false, false] 2 = true := by decide +kernel
private theorem block_0001010 : checkExt [false, true, false, true, false, false, false] 2 = true := by decide +kernel
private theorem block_0001011 : checkExt [true, true, false, true, false, false, false] 2 = true := by decide +kernel
private theorem block_0001100 : checkExt [false, false, true, true, false, false, false] 2 = true := by decide +kernel
private theorem block_0001101 : checkExt [true, false, true, true, false, false, false] 2 = true := by decide +kernel
private theorem block_0001110 : checkExt [false, true, true, true, false, false, false] 2 = true := by decide +kernel
private theorem block_0001111 : checkExt [true, true, true, true, false, false, false] 2 = true := by decide +kernel
private theorem block_0010000 : checkExt [false, false, false, false, true, false, false] 2 = true := by decide +kernel
private theorem block_0010001 : checkExt [true, false, false, false, true, false, false] 2 = true := by decide +kernel
private theorem block_0010010 : checkExt [false, true, false, false, true, false, false] 2 = true := by decide +kernel
private theorem block_0010011 : checkExt [true, true, false, false, true, false, false] 2 = true := by decide +kernel
private theorem block_0010100 : checkExt [false, false, true, false, true, false, false] 2 = true := by decide +kernel
private theorem block_0010101 : checkExt [true, false, true, false, true, false, false] 2 = true := by decide +kernel
private theorem block_0010110 : checkExt [false, true, true, false, true, false, false] 2 = true := by decide +kernel
private theorem block_0010111 : checkExt [true, true, true, false, true, false, false] 2 = true := by decide +kernel
private theorem block_0011000 : checkExt [false, false, false, true, true, false, false] 2 = true := by decide +kernel
private theorem block_0011001 : checkExt [true, false, false, true, true, false, false] 2 = true := by decide +kernel
private theorem block_0011010 : checkExt [false, true, false, true, true, false, false] 2 = true := by decide +kernel
private theorem block_0011011 : checkExt [true, true, false, true, true, false, false] 2 = true := by decide +kernel
private theorem block_0011100 : checkExt [false, false, true, true, true, false, false] 2 = true := by decide +kernel
private theorem block_0011101 : checkExt [true, false, true, true, true, false, false] 2 = true := by decide +kernel
private theorem block_0011110 : checkExt [false, true, true, true, true, false, false] 2 = true := by decide +kernel
private theorem block_0011111 : checkExt [true, true, true, true, true, false, false] 2 = true := by decide +kernel
private theorem block_0100000 : checkExt [false, false, false, false, false, true, false] 2 = true := by decide +kernel
private theorem block_0100001 : checkExt [true, false, false, false, false, true, false] 2 = true := by decide +kernel
private theorem block_0100010 : checkExt [false, true, false, false, false, true, false] 2 = true := by decide +kernel
private theorem block_0100011 : checkExt [true, true, false, false, false, true, false] 2 = true := by decide +kernel
private theorem block_0100100 : checkExt [false, false, true, false, false, true, false] 2 = true := by decide +kernel
private theorem block_0100101 : checkExt [true, false, true, false, false, true, false] 2 = true := by decide +kernel
private theorem block_0100110 : checkExt [false, true, true, false, false, true, false] 2 = true := by decide +kernel
private theorem block_0100111 : checkExt [true, true, true, false, false, true, false] 2 = true := by decide +kernel
private theorem block_0101000 : checkExt [false, false, false, true, false, true, false] 2 = true := by decide +kernel
private theorem block_0101001 : checkExt [true, false, false, true, false, true, false] 2 = true := by decide +kernel
private theorem block_0101010 : checkExt [false, true, false, true, false, true, false] 2 = true := by decide +kernel
private theorem block_0101011 : checkExt [true, true, false, true, false, true, false] 2 = true := by decide +kernel
private theorem block_0101100 : checkExt [false, false, true, true, false, true, false] 2 = true := by decide +kernel
private theorem block_0101101 : checkExt [true, false, true, true, false, true, false] 2 = true := by decide +kernel
private theorem block_0101110 : checkExt [false, true, true, true, false, true, false] 2 = true := by decide +kernel
private theorem block_0101111 : checkExt [true, true, true, true, false, true, false] 2 = true := by decide +kernel
private theorem block_0110000 : checkExt [false, false, false, false, true, true, false] 2 = true := by decide +kernel
private theorem block_0110001 : checkExt [true, false, false, false, true, true, false] 2 = true := by decide +kernel
private theorem block_0110010 : checkExt [false, true, false, false, true, true, false] 2 = true := by decide +kernel
private theorem block_0110011 : checkExt [true, true, false, false, true, true, false] 2 = true := by decide +kernel
private theorem block_0110100 : checkExt [false, false, true, false, true, true, false] 2 = true := by decide +kernel
private theorem block_0110101 : checkExt [true, false, true, false, true, true, false] 2 = true := by decide +kernel
private theorem block_0110110 : checkExt [false, true, true, false, true, true, false] 2 = true := by decide +kernel
private theorem block_0110111 : checkExt [true, true, true, false, true, true, false] 2 = true := by decide +kernel
private theorem block_0111000 : checkExt [false, false, false, true, true, true, false] 2 = true := by decide +kernel
private theorem block_0111001 : checkExt [true, false, false, true, true, true, false] 2 = true := by decide +kernel
private theorem block_0111010 : checkExt [false, true, false, true, true, true, false] 2 = true := by decide +kernel
private theorem block_0111011 : checkExt [true, true, false, true, true, true, false] 2 = true := by decide +kernel
private theorem block_0111100 : checkExt [false, false, true, true, true, true, false] 2 = true := by decide +kernel
private theorem block_0111101 : checkExt [true, false, true, true, true, true, false] 2 = true := by decide +kernel
private theorem block_0111110 : checkExt [false, true, true, true, true, true, false] 2 = true := by decide +kernel
private theorem block_0111111 : checkExt [true, true, true, true, true, true, false] 2 = true := by decide +kernel
private theorem block_1000000 : checkExt [false, false, false, false, false, false, true] 2 = true := by decide +kernel
private theorem block_1000001 : checkExt [true, false, false, false, false, false, true] 2 = true := by decide +kernel
private theorem block_1000010 : checkExt [false, true, false, false, false, false, true] 2 = true := by decide +kernel
private theorem block_1000011 : checkExt [true, true, false, false, false, false, true] 2 = true := by decide +kernel
private theorem block_1000100 : checkExt [false, false, true, false, false, false, true] 2 = true := by decide +kernel
private theorem block_1000101 : checkExt [true, false, true, false, false, false, true] 2 = true := by decide +kernel
private theorem block_1000110 : checkExt [false, true, true, false, false, false, true] 2 = true := by decide +kernel
private theorem block_1000111 : checkExt [true, true, true, false, false, false, true] 2 = true := by decide +kernel
private theorem block_1001000 : checkExt [false, false, false, true, false, false, true] 2 = true := by decide +kernel
private theorem block_1001001 : checkExt [true, false, false, true, false, false, true] 2 = true := by decide +kernel
private theorem block_1001010 : checkExt [false, true, false, true, false, false, true] 2 = true := by decide +kernel
private theorem block_1001011 : checkExt [true, true, false, true, false, false, true] 2 = true := by decide +kernel
private theorem block_1001100 : checkExt [false, false, true, true, false, false, true] 2 = true := by decide +kernel
private theorem block_1001101 : checkExt [true, false, true, true, false, false, true] 2 = true := by decide +kernel
private theorem block_1001110 : checkExt [false, true, true, true, false, false, true] 2 = true := by decide +kernel
private theorem block_1001111 : checkExt [true, true, true, true, false, false, true] 2 = true := by decide +kernel
private theorem block_1010000 : checkExt [false, false, false, false, true, false, true] 2 = true := by decide +kernel
private theorem block_1010001 : checkExt [true, false, false, false, true, false, true] 2 = true := by decide +kernel
private theorem block_1010010 : checkExt [false, true, false, false, true, false, true] 2 = true := by decide +kernel
private theorem block_1010011 : checkExt [true, true, false, false, true, false, true] 2 = true := by decide +kernel
private theorem block_1010100 : checkExt [false, false, true, false, true, false, true] 2 = true := by decide +kernel
private theorem block_1010101 : checkExt [true, false, true, false, true, false, true] 2 = true := by decide +kernel
private theorem block_1010110 : checkExt [false, true, true, false, true, false, true] 2 = true := by decide +kernel
private theorem block_1010111 : checkExt [true, true, true, false, true, false, true] 2 = true := by decide +kernel
private theorem block_1011000 : checkExt [false, false, false, true, true, false, true] 2 = true := by decide +kernel
private theorem block_1011001 : checkExt [true, false, false, true, true, false, true] 2 = true := by decide +kernel
private theorem block_1011010 : checkExt [false, true, false, true, true, false, true] 2 = true := by decide +kernel
private theorem block_1011011 : checkExt [true, true, false, true, true, false, true] 2 = true := by decide +kernel
private theorem block_1011100 : checkExt [false, false, true, true, true, false, true] 2 = true := by decide +kernel
private theorem block_1011101 : checkExt [true, false, true, true, true, false, true] 2 = true := by decide +kernel
private theorem block_1011110 : checkExt [false, true, true, true, true, false, true] 2 = true := by decide +kernel
private theorem block_1011111 : checkExt [true, true, true, true, true, false, true] 2 = true := by decide +kernel
private theorem block_1100000 : checkExt [false, false, false, false, false, true, true] 2 = true := by decide +kernel
private theorem block_1100001 : checkExt [true, false, false, false, false, true, true] 2 = true := by decide +kernel
private theorem block_1100010 : checkExt [false, true, false, false, false, true, true] 2 = true := by decide +kernel
private theorem block_1100011 : checkExt [true, true, false, false, false, true, true] 2 = true := by decide +kernel
private theorem block_1100100 : checkExt [false, false, true, false, false, true, true] 2 = true := by decide +kernel
private theorem block_1100101 : checkExt [true, false, true, false, false, true, true] 2 = true := by decide +kernel
private theorem block_1100110 : checkExt [false, true, true, false, false, true, true] 2 = true := by decide +kernel
private theorem block_1100111 : checkExt [true, true, true, false, false, true, true] 2 = true := by decide +kernel
private theorem block_1101000 : checkExt [false, false, false, true, false, true, true] 2 = true := by decide +kernel
private theorem block_1101001 : checkExt [true, false, false, true, false, true, true] 2 = true := by decide +kernel
private theorem block_1101010 : checkExt [false, true, false, true, false, true, true] 2 = true := by decide +kernel
private theorem block_1101011 : checkExt [true, true, false, true, false, true, true] 2 = true := by decide +kernel
private theorem block_1101100 : checkExt [false, false, true, true, false, true, true] 2 = true := by decide +kernel
private theorem block_1101101 : checkExt [true, false, true, true, false, true, true] 2 = true := by decide +kernel
private theorem block_1101110 : checkExt [false, true, true, true, false, true, true] 2 = true := by decide +kernel
private theorem block_1101111 : checkExt [true, true, true, true, false, true, true] 2 = true := by decide +kernel
private theorem block_1110000 : checkExt [false, false, false, false, true, true, true] 2 = true := by decide +kernel
private theorem block_1110001 : checkExt [true, false, false, false, true, true, true] 2 = true := by decide +kernel
private theorem block_1110010 : checkExt [false, true, false, false, true, true, true] 2 = true := by decide +kernel
private theorem block_1110011 : checkExt [true, true, false, false, true, true, true] 2 = true := by decide +kernel
private theorem block_1110100 : checkExt [false, false, true, false, true, true, true] 2 = true := by decide +kernel
private theorem block_1110101 : checkExt [true, false, true, false, true, true, true] 2 = true := by decide +kernel
private theorem block_1110110 : checkExt [false, true, true, false, true, true, true] 2 = true := by decide +kernel
private theorem block_1110111 : checkExt [true, true, true, false, true, true, true] 2 = true := by decide +kernel
private theorem block_1111000 : checkExt [false, false, false, true, true, true, true] 2 = true := by decide +kernel
private theorem block_1111001 : checkExt [true, false, false, true, true, true, true] 2 = true := by decide +kernel
private theorem block_1111010 : checkExt [false, true, false, true, true, true, true] 2 = true := by decide +kernel
private theorem block_1111011 : checkExt [true, true, false, true, true, true, true] 2 = true := by decide +kernel
private theorem block_1111100 : checkExt [false, false, true, true, true, true, true] 2 = true := by decide +kernel
private theorem block_1111101 : checkExt [true, false, true, true, true, true, true] 2 = true := by decide +kernel
private theorem block_1111110 : checkExt [false, true, true, true, true, true, true] 2 = true := by decide +kernel
private theorem block_1111111 : checkExt [true, true, true, true, true, true, true] 2 = true := by decide +kernel

private theorem checkAll : checkExt [] 9 = true := by
  exact (checkExt_step
      (checkExt_step
        (checkExt_step
          (checkExt_step
            (checkExt_step
              (checkExt_step
                (checkExt_step block_0000000 block_0000001)
                (checkExt_step block_0000010 block_0000011))
              (checkExt_step
                (checkExt_step block_0000100 block_0000101)
                (checkExt_step block_0000110 block_0000111)))
            (checkExt_step
              (checkExt_step
                (checkExt_step block_0001000 block_0001001)
                (checkExt_step block_0001010 block_0001011))
              (checkExt_step
                (checkExt_step block_0001100 block_0001101)
                (checkExt_step block_0001110 block_0001111))))
          (checkExt_step
            (checkExt_step
              (checkExt_step
                (checkExt_step block_0010000 block_0010001)
                (checkExt_step block_0010010 block_0010011))
              (checkExt_step
                (checkExt_step block_0010100 block_0010101)
                (checkExt_step block_0010110 block_0010111)))
            (checkExt_step
              (checkExt_step
                (checkExt_step block_0011000 block_0011001)
                (checkExt_step block_0011010 block_0011011))
              (checkExt_step
                (checkExt_step block_0011100 block_0011101)
                (checkExt_step block_0011110 block_0011111)))))
        (checkExt_step
          (checkExt_step
            (checkExt_step
              (checkExt_step
                (checkExt_step block_0100000 block_0100001)
                (checkExt_step block_0100010 block_0100011))
              (checkExt_step
                (checkExt_step block_0100100 block_0100101)
                (checkExt_step block_0100110 block_0100111)))
            (checkExt_step
              (checkExt_step
                (checkExt_step block_0101000 block_0101001)
                (checkExt_step block_0101010 block_0101011))
              (checkExt_step
                (checkExt_step block_0101100 block_0101101)
                (checkExt_step block_0101110 block_0101111))))
          (checkExt_step
            (checkExt_step
              (checkExt_step
                (checkExt_step block_0110000 block_0110001)
                (checkExt_step block_0110010 block_0110011))
              (checkExt_step
                (checkExt_step block_0110100 block_0110101)
                (checkExt_step block_0110110 block_0110111)))
            (checkExt_step
              (checkExt_step
                (checkExt_step block_0111000 block_0111001)
                (checkExt_step block_0111010 block_0111011))
              (checkExt_step
                (checkExt_step block_0111100 block_0111101)
                (checkExt_step block_0111110 block_0111111))))))
      (checkExt_step
        (checkExt_step
          (checkExt_step
            (checkExt_step
              (checkExt_step
                (checkExt_step block_1000000 block_1000001)
                (checkExt_step block_1000010 block_1000011))
              (checkExt_step
                (checkExt_step block_1000100 block_1000101)
                (checkExt_step block_1000110 block_1000111)))
            (checkExt_step
              (checkExt_step
                (checkExt_step block_1001000 block_1001001)
                (checkExt_step block_1001010 block_1001011))
              (checkExt_step
                (checkExt_step block_1001100 block_1001101)
                (checkExt_step block_1001110 block_1001111))))
          (checkExt_step
            (checkExt_step
              (checkExt_step
                (checkExt_step block_1010000 block_1010001)
                (checkExt_step block_1010010 block_1010011))
              (checkExt_step
                (checkExt_step block_1010100 block_1010101)
                (checkExt_step block_1010110 block_1010111)))
            (checkExt_step
              (checkExt_step
                (checkExt_step block_1011000 block_1011001)
                (checkExt_step block_1011010 block_1011011))
              (checkExt_step
                (checkExt_step block_1011100 block_1011101)
                (checkExt_step block_1011110 block_1011111)))))
        (checkExt_step
          (checkExt_step
            (checkExt_step
              (checkExt_step
                (checkExt_step block_1100000 block_1100001)
                (checkExt_step block_1100010 block_1100011))
              (checkExt_step
                (checkExt_step block_1100100 block_1100101)
                (checkExt_step block_1100110 block_1100111)))
            (checkExt_step
              (checkExt_step
                (checkExt_step block_1101000 block_1101001)
                (checkExt_step block_1101010 block_1101011))
              (checkExt_step
                (checkExt_step block_1101100 block_1101101)
                (checkExt_step block_1101110 block_1101111))))
          (checkExt_step
            (checkExt_step
              (checkExt_step
                (checkExt_step block_1110000 block_1110001)
                (checkExt_step block_1110010 block_1110011))
              (checkExt_step
                (checkExt_step block_1110100 block_1110101)
                (checkExt_step block_1110110 block_1110111)))
            (checkExt_step
              (checkExt_step
                (checkExt_step block_1111000 block_1111001)
                (checkExt_step block_1111010 block_1111011))
              (checkExt_step
                (checkExt_step block_1111100 block_1111101)
                (checkExt_step block_1111110 block_1111111)))))))

/-- Exact small-torus classification, including all six exceptional triples.
An order orients each edge from its earlier endpoint to its later endpoint. -/
theorem torus_three_iff (p : List Bool) (hlen : p.length = 9) :
    (∃ l, l.Perm vertices ∧ OrderLegal p [] l) ↔
      p.countP id % 2 = 0 ∧ 2 ≤ (evenVertices p).length ∧ evenVertices p ∉ lineTriples := by
  by_cases heven : p.countP id % 2 = 0
  · have hrev : p.reverse.length = 9 := by simpa using hlen
    have hh : agrees p = true := by simpa using checkExt_sound checkAll hrev
    have h : (search p 9 [] vertices == criterion p) = true := by
      simpa [agrees, heven] using hh
    have he : search p 9 [] vertices = criterion p := beq_iff_eq.mp h
    rw [← search_iff (show vertices.length ≤ 9 by decide +kernel),he]
    simp [criterion, and_assoc]
  · constructor
    · rintro ⟨l, hp, hl⟩
      exact (heven (odd_count_even hlen hp hl)).elim
    · intro h
      exact (heven h.1).elim

/-- Once the order is chosen, vertices can be indexed by their positions.
The edge relation below is an actual directed relation on those vertices. -/
def Arc (order : List Nat) (i j : Fin order.length) : Prop :=
  i < j ∧ adjacent (order.get i) (order.get j) = true

theorem orients_edge (order : List Nat) (i j : Fin order.length) :
    adjacent (order.get i) (order.get j) = true ↔ Arc order i j ∨ Arc order j i := by
  have hne : adjacent (order.get i) (order.get i) = false := by simp [adjacent]
  constructor
  · intro h
    have hij : i ≠ j := by intro he; subst j; rw [hne] at h; contradiction
    by_cases hil : i < j
    · exact Or.inl ⟨hil,h⟩
    · have hjl : j < i := by omega
      exact Or.inr ⟨hjl, (adjacent_symm _ _).symm.trans h⟩
  · rintro (h | h)
    · exact h.2
    · exact (adjacent_symm _ _).trans h.2

inductive NonemptyPath (order : List Nat) : Fin order.length → Fin order.length → Prop
  | edge {a b} : Arc order a b → NonemptyPath order a b
  | step {a b c} : Arc order a b → NonemptyPath order b c → NonemptyPath order a c

theorem NonemptyPath.strict {order : List Nat} {i j : Fin order.length}
    (h : NonemptyPath order i j) : i < j := by
  induction h with
  | edge h => exact h.1
  | step h _ ih => exact Fin.lt_trans h.1 ih

theorem no_directed_cycle (order : List Nat) (i : Fin order.length) :
    ¬ NonemptyPath order i i := fun h => (Fin.lt_irrefl i) h.strict


/-- The prefix is exactly the list of predecessors of this order position. -/
def indegree (order : List Nat) (i : Fin order.length) : Nat :=
  (order.take i.val).countP (adjacent (order.get i))

theorem OrderLegal.at_index {p : List Bool} {prev l : List Nat}
    (h : OrderLegal p prev l) (i : Fin l.length) :
    legal p ((l.take i.val).reverse ++ prev) (l.get i) = true := by
  induction l generalizing prev with
  | nil => exact Fin.elim0 i
  | cons a tail ih =>
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => exact h.1
    | succ i =>
      have h' := ih h.2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using h'

theorem orderParity {p : List Bool} {l : List Nat} (h : OrderLegal p [] l) (i : Fin l.length) :
    (indegree l i % 2 == 1) = oddAt p (l.get i) := by
  have hi := h.at_index i
  simpa [legal, indegree] using (beq_iff_eq.mp hi)

def incomingCount (order : List Nat) (i : Fin order.length) : Nat :=
  (List.finRange order.length).countP fun j =>
    decide (j < i) && adjacent (order.get i) (order.get j)

theorem incoming_eq_indegree (l : List Nat) (i : Fin l.length) :
    incomingCount l i = indegree l i := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a tail ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero =>
      unfold incomingCount indegree
      simp
    | succ i =>
      have ht : i < tail.length := Nat.lt_of_succ_lt_succ hi
      have he := ih ⟨i,ht⟩
      unfold incomingCount indegree at he ⊢
      simp only [List.length_cons, List.finRange_succ, List.countP_cons, List.countP_map,
        List.take_succ_cons, Function.comp_def]
      have hx : (List.finRange tail.length).countP (fun j =>
          decide (j.succ < (⟨i+1,hi⟩ : Fin (a::tail).length)) &&
            adjacent ((a::tail).get ⟨i+1,hi⟩) ((a::tail).get j.succ))
          = (tail.take i).countP (adjacent (tail.get ⟨i,ht⟩)) := he
      rw [hx]
      rfl

theorem incomingParity {p : List Bool} {l : List Nat} (h : OrderLegal p [] l)
    (i : Fin l.length) : (incomingCount l i % 2 == 1) = oddAt p (l.get i) := by
  rw [incoming_eq_indegree]
  exact orderParity h i

theorem legal_of_index_checks {p : List Bool} {prev l : List Nat}
    (h : ∀ i : Fin l.length, legal p ((l.take i.val).reverse ++ prev) (l.get i) = true) :
    OrderLegal p prev l := by
  induction l generalizing prev with
  | nil => trivial
  | cons a tail ih =>
    refine ⟨h ⟨0,Nat.zero_lt_succ _⟩, ih ?_⟩
    intro i
    simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using h i.succ

theorem legal_iff_incoming {p : List Bool} {l : List Nat} :
    OrderLegal p [] l ↔
      ∀ i : Fin l.length, (incomingCount l i % 2 == 1) = oddAt p (l.get i) := by
  constructor
  · exact incomingParity
  · intro h
    apply legal_of_index_checks
    intro i
    have hp := h i
    rw [incoming_eq_indegree] at hp
    simpa [legal, indegree] using hp

/-- Classification phrased in terms of actual incoming arcs of the
order-induced orientation. The order orients each edge, and the resulting
digraph has no nonempty directed cycle. -/
theorem orientation_three_iff (p : List Bool) (hlen : p.length = 9) :
    (∃ l, l.Perm vertices ∧
      (∀ i : Fin l.length, ¬ NonemptyPath l i i) ∧
      (∀ i : Fin l.length, (incomingCount l i % 2 == 1) = oddAt p (l.get i))) ↔
      p.countP id % 2 = 0 ∧ 2 ≤ (evenVertices p).length ∧ evenVertices p ∉ lineTriples := by
  rw [← torus_three_iff p hlen]
  constructor
  · rintro ⟨l, hl, _, h⟩
    exact ⟨l, hl, legal_iff_incoming.mpr h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨l, hl, no_directed_cycle l, legal_iff_incoming.mp h⟩

#print axioms orientation_three_iff
#print axioms no_directed_cycle

#print axioms torus_three_iff
end ParityTorus
