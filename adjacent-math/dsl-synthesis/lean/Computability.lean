import Polynomial

namespace ParseTreeSize

/-- Concrete finite-register program syntax (unbounded natural registers).
Halting instructions carry Boolean outputs; invalid jumps diverge. -/
inductive Instr where
  | inc (reg next : Nat)
  | dec (reg onZero onSucc : Nat)
  | halt (output : Bool)
  deriving DecidableEq

abbrev Program := List Instr
abbrev Registers := Nat → Nat

def writeReg (rs : Registers) (i x : Nat) : Registers :=
  fun j => if j=i then x else rs j

/-- Bounded execution is an actual executable recursive function. -/
def run : Nat → Program → Nat → Registers → Option Bool
  | 0, _, _, _ => none
  | fuel+1, p, pc, rs =>
    match p[pc]? with
    | none => none
    | some (.halt b) => some b
    | some (.inc r j) => run fuel p j (writeReg rs r (rs r+1))
    | some (.dec r j k) =>
      if rs r=0 then run fuel p j rs
      else run fuel p k (writeReg rs r (rs r-1))

def exec (fuel : Nat) (p : Program) (n : Nat) : Option Bool :=
  run fuel p 0 (fun r => if r=0 then n else 0)

def Instr.flip : Instr → Instr
  | .halt b => .halt (!b)
  | i => i

def Program.flip (p : Program) := p.map Instr.flip

theorem run_flip (fuel : Nat) (p : Program) (pc : Nat) (rs : Registers) :
    run fuel p.flip pc rs = (run fuel p pc rs).map not := by
  induction fuel generalizing pc rs with
  | zero => rfl
  | succ f ih =>
    simp only [run,Program.flip,List.getElem?_map]
    cases h : p[pc]? with
    | none => rfl
    | some i =>
      cases i with
      | halt b => rfl
      | inc r j => exact ih j _
      | dec r j k =>
        simp only [Option.map_some,Instr.flip]
        by_cases hz : rs r = 0
        · simpa [hz,Program.flip] using ih j rs
        · simpa [hz,Program.flip] using ih k (writeReg rs r (rs r-1))

theorem exec_flip (fuel : Nat) (p : Program) (n : Nat) :
    exec fuel p.flip n = (exec fuel p n).map not :=
  run_flip fuel p 0 _

theorem run_stable {f : Nat} (p : Program) (pc : Nat) (rs : Registers) {b : Bool}
    (h : run f p pc rs = some b) (g : Nat) :
    run (f+g) p pc rs = some b := by
  induction f generalizing pc rs with
  | zero => simp [run] at h
  | succ f ih =>
    rw [Nat.succ_add]
    simp only [run] at h ⊢
    cases hi : p[pc]? with
    | none => simp [hi] at h
    | some i =>
      rw [hi] at h
      cases i with
      | halt o => exact h
      | inc r j => exact ih j _ h
      | dec r j k =>
        by_cases hz : rs r = 0
        · simp [hz] at h ⊢; exact ih j rs h
        · simp [hz] at h ⊢; exact ih k _ h

theorem exec_deterministic {p : Program} {n f g : Nat} {a b : Bool}
    (ha : exec f p n = some a) (hb : exec g p n = some b) : a=b := by
  have h₁ := run_stable p 0 (fun r => if r=0 then n else 0) ha g
  have h₂ := run_stable p 0 (fun r => if r=0 then n else 0) hb f
  rw [Nat.add_comm g f,h₁] at h₂
  exact Option.some.inj h₂

/-- A simple injective number pairing: successive sums use disjoint
intervals from s² to s²+s. -/
def numPair (a b : Nat) := (a+b)*(a+b)+a

theorem numPair_injective {a b c d : Nat} (h : numPair a b = numPair c d) :
    a=c ∧ b=d := by
  unfold numPair at h
  have sep : ∀ x y u w : Nat, x+y<u+w → (x+y)*(x+y)+x < (u+w)*(u+w)+u := by
    intro x y u w hs
    let s := x+y
    let t := u+w
    have hh : s+1 ≤ t := by dsimp [s,t]; omega
    have hn := Nat.mul_self_le_mul_self hh
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at hn
    change s*s+x < t*t+u
    have hx : x ≤ s := by dsimp [s]; omega
    omega
  have he : a+b=c+d := by
    by_cases hlt : a+b<c+d
    · have := sep a b c d hlt; omega
    · by_cases hgt : c+d<a+b
      · have := sep c d a b hgt; omega
      · omega
  rw [he] at h
  omega

theorem numPair_bounds (a b : Nat) : a ≤ numPair a b ∧ b ≤ numPair a b := by
  unfold numPair
  have hs : a+b ≤ (a+b)*(a+b) := by
    cases h : a+b with
    | zero => simp
    | succ k =>
      have hf := Nat.mul_le_mul_left (k+1) (show 1 ≤ k+1 by omega)
      simp only [Nat.mul_one] at hf
      omega
  omega

def Instr.code : Instr → Nat
  | .halt false => 0
  | .halt true => 1
  | .inc r j => numPair r j * 2 + 2
  | .dec r j k => numPair r (numPair j k) * 2 + 3

theorem Instr.code_injective {i j : Instr} (h : i.code = j.code) : i=j := by
  cases i with
  | inc r k =>
    cases j with
    | inc r' k' =>
      simp only [Instr.code] at h
      have e : numPair r k = numPair r' k' := by omega
      obtain ⟨rfl,rfl⟩ := numPair_injective e
      rfl
    | dec r' j' k' => simp only [Instr.code] at h; omega
    | halt b => cases b <;> simp only [Instr.code] at h <;> omega
  | dec r z k =>
    cases j with
    | inc r' k' => simp only [Instr.code] at h; omega
    | dec r' j' k' =>
      simp only [Instr.code] at h
      have e : numPair r (numPair z k) = numPair r' (numPair j' k') := by omega
      obtain ⟨rfl,h'⟩ := numPair_injective e
      obtain ⟨rfl,rfl⟩ := numPair_injective h'
      rfl
    | halt b => cases b <;> simp only [Instr.code] at h <;> omega
  | halt b =>
    cases j with
    | inc r k => cases b <;> simp only [Instr.code] at h <;> omega
    | dec r j k => cases b <;> simp only [Instr.code] at h <;> omega
    | halt b' => cases b <;> cases b' <;> simp_all [Instr.code]

def Program.code : Program → Nat
  | [] => 0
  | i::p => numPair i.code (Program.code p)+1

theorem Program.code_injective {p q : Program} (h : p.code = q.code) : p=q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons i q => simp [Program.code] at h
  | cons i p ih =>
    cases q with
    | nil => simp [Program.code] at h
    | cons j q =>
      simp only [Program.code,Nat.add_right_cancel_iff] at h
      obtain ⟨hi,hp⟩ := numPair_injective h
      rw [Instr.code_injective hi,ih hp]

/-- All instructions whose register and jump indices are smaller than k. -/
def instructions (k : Nat) : List Instr :=
  [.halt false,.halt true] ++
  (List.range k).flatMap (fun r => (List.range k).map (Instr.inc r)) ++
  (List.range k).flatMap (fun r =>
    (List.range k).flatMap (fun j => (List.range k).map (Instr.dec r j)))

/-- All programs of length at most k with indices < bound. -/
def programs (bound : Nat) : Nat → List Program
  | 0 => [[]]
  | k+1 => [] :: (instructions bound).flatMap (fun i => (programs bound k).map (List.cons i))

theorem instruction_mem {k : Nat} {i : Instr} (h : i.code < k) : i ∈ instructions k := by
  cases i with
  | halt b => cases b <;> simp [instructions]
  | inc r j =>
    have hh := numPair_bounds r j
    simp only [Instr.code] at h
    have hr : r < k := by omega
    have hj : j < k := by omega
    simp [instructions,List.mem_flatMap,List.mem_map,List.mem_range,hr,hj]
  | dec r j l =>
    have h₁ := numPair_bounds r (numPair j l)
    have h₂ := numPair_bounds j l
    simp only [Instr.code] at h
    have hr : r < k := by omega
    have hj : j < k := by omega
    have hl : l < k := by omega
    simp only [instructions,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range]
    exact Or.inr ⟨r,hr,j,hj,l,hl,rfl⟩

theorem program_mem {bound k : Nat} {p : Program}
    (hl : p.length ≤ k) (hi : ∀ i ∈ p, i.code < bound) : p ∈ programs bound k := by
  induction k generalizing p with
  | zero => have hp : p = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega); subst p; simp [programs]
  | succ k ih =>
    cases p with
    | nil => simp [programs]
    | cons i p =>
      simp only [programs,List.mem_cons,List.mem_flatMap,List.mem_map]
      right
      refine ⟨i,instruction_mem (hi i (by simp)),p,ih (by simp at hl; omega)
        (fun j hj => hi j (by simp [hj])),rfl⟩

theorem program_code_bound (p : Program) :
    p.length ≤ p.code ∧ ∀ i ∈ p, i.code ≤ p.code := by
  induction p with
  | nil => simp [Program.code]
  | cons i p ih =>
    have hn := numPair_bounds i.code (Program.code p)
    constructor
    · simp [Program.code]; omega
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simp [Program.code]; omega
      · have := ih.2 j hj
        simp [Program.code]; omega

/-- A finite, executable stage predicate for acceptance of one's own code.
Enumeration is bounded by the input code, and simulation by the stage. -/
def selfAcceptStage (n fuel : Nat) : Bool :=
  (programs (n+1) n).any fun p => decide (p.code = n) && decide (exec fuel p n = some true)

def selfAccept (n : Nat) : Prop := ∃ fuel, selfAcceptStage n fuel = true

theorem selfAccept_code (p : Program) :
    selfAccept p.code ↔ ∃ f, exec f p p.code = some true := by
  constructor
  · rintro ⟨f,hf⟩
    simp only [selfAcceptStage,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hf
    obtain ⟨q,_,hq,he⟩ := hf
    exact ⟨f,by rwa [Program.code_injective hq] at he⟩
  · rintro ⟨f,hf⟩
    refine ⟨f,?_⟩
    have hb := program_code_bound p
    simp only [selfAcceptStage,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨p,program_mem hb.1 (fun i hi => by have := hb.2 i hi; omega),rfl,hf⟩

/-- Total decision in the concrete finite-register machine model. -/
def MachineDecides (s : Nat → Prop) : Prop :=
  ∃ p : Program, ∀ n, ∃ f b, exec f p n = some b ∧ (b=true ↔ s n)

/-- Diagonal theorem; no undecidability premise or custom axiom. -/
theorem selfAccept_undecidable : ¬ MachineDecides selfAccept := by
  rintro ⟨p,hp⟩
  let q : Program := p.flip
  let n := q.code
  obtain ⟨f,b,he,hb⟩ := hp n
  have hq : exec f q n = some (!b) := by
    change exec f p.flip n = some (!b)
    rw [exec_flip,he]; rfl
  cases b with
  | false =>
    have h : selfAccept n := (selfAccept_code q).mpr ⟨f,hq⟩
    have := hb.mpr h
    contradiction
  | true =>
    have h : selfAccept n := hb.mp rfl
    obtain ⟨g,hg⟩ := (selfAccept_code q).mp h
    have := exec_deterministic hq hg
    contradiction

#print axioms selfAccept_code
#print axioms selfAccept_undecidable

end ParseTreeSize
