import RigidLattice

namespace RigidQuotient

theorem Z3.add_assoc (a b c : Z3) : (a.add b).add c=a.add (b.add c) := by
  cases a; cases b; cases c; simp [Z3.add]; congr 1 <;> omega
theorem Z3.add_comm (a b : Z3) : a.add b=b.add a := by
  cases a; cases b; simp [Z3.add]; congr 1 <;> omega
theorem Z3.add_zero (a : Z3) : a.add Z3.zero=a := by cases a; simp [Z3.add,Z3.zero]
theorem Z3.zero_add (a : Z3) : Z3.zero.add a=a := by cases a; simp [Z3.add,Z3.zero]
theorem Z3.add_neg (a : Z3) : a.add a.neg=Z3.zero := by cases a; simp [Z3.add,Z3.neg,Z3.zero]; omega
theorem Z3.neg_add (a : Z3) : a.neg.add a=Z3.zero := by rw [Z3.add_comm,Z3.add_neg]

theorem Blocks.add_assoc (a b c : Blocks) : (a.add b).add c=a.add (b.add c) := by
  cases a; cases b; cases c; simp [Blocks.add,Z3.add_assoc]
theorem Blocks.add_comm (a b : Blocks) : a.add b=b.add a := by
  cases a; cases b; simp only [Blocks.add,Blocks.mk.injEq]; exact ⟨Z3.add_comm _ _,Z3.add_comm _ _,Z3.add_comm _ _⟩
theorem Blocks.add_zero (a : Blocks) : a.add Blocks.zero=a := by cases a; simp [Blocks.add,Blocks.zero,Z3.add_zero]
theorem Blocks.zero_add (a : Blocks) : Blocks.zero.add a=a := by rw [Blocks.add_comm,Blocks.add_zero]
theorem Blocks.add_neg (a : Blocks) : a.add a.neg=Blocks.zero := by cases a; simp [Blocks.add,Blocks.neg,Blocks.zero,Z3.add_neg]
theorem Blocks.neg_add (a : Blocks) : a.neg.add a=Blocks.zero := by rw [Blocks.add_comm,Blocks.add_neg]

theorem Coeff.add_zero (a : Coeff) : a.add Coeff.zero=a := by cases a; simp [Coeff.add,Coeff.zero]
theorem Coeff.zero_add (a : Coeff) : Coeff.zero.add a=a := by cases a; simp [Coeff.add,Coeff.zero]

inductive Pos where | zero | one | two
  deriving DecidableEq, Repr

def Pos.next : Pos → Pos | .zero => .one | .one => .two | .two => .zero
def Pos.prev : Pos → Pos | .zero => .two | .one => .zero | .two => .one

def Pos.add (p q : Pos) : Pos := match q with
  | .zero => p | .one => p.next | .two => p.prev

inductive Letter where | a | b | c | ai | bi | ci
  deriving DecidableEq, Repr
abbrev Word := List Letter

def Letter.inv : Letter → Letter
  | .a => .ai | .b => .bi | .c => .ci | .ai => .a | .bi => .b | .ci => .c

def wordInv (w : Word) : Word := w.reverse.map Letter.inv

def root (p : Pos) (l : Letter) : Pos := match l with
  | .b => p.next | .bi => p.prev | _ => p

def rootWord (p : Pos) : Word → Pos
  | [] => p
  | l::w => rootWord (root p l) w

def Stabilizes (w : Word) : Prop := rootWord .zero w=.zero

def e1 : Z3 := ⟨1,0,0⟩
def e2 : Z3 := ⟨0,1,0⟩
def e3 : Z3 := ⟨0,0,1⟩

def exponent : Letter → Z3
  | .a => e1 | .b => e2 | .c => e3
  | .ai => e1.neg | .bi => e2.neg | .ci => e3.neg

def exponents : Word → Z3
  | [] => Z3.zero
  | l::w => (exponent l).add (exponents w)

theorem exponent_append (u v : Word) : exponents (u++v)=(exponents u).add (exponents v) := by
  induction u with
  | nil => simp [exponents,Z3.zero_add]
  | cons l u ih => simp [exponents,ih,Z3.add_assoc]

/-- Actual first-level sections of the six letters, obtained by
inverting the three stated wreath recursions. Right action convention:
the next letter is read at the current image of the input vertex. -/
def letterSection : Letter → Pos → Word
  | .a,.zero => [.a] | .a,.one => [.b] | .a,.two => []
  | .b,.zero => [] | .b,.one => [.b] | .b,.two => [.c]
  | .c,.zero => [.a] | .c,.one => [] | .c,.two => [.c]
  | .ai,.zero => [.ai] | .ai,.one => [.bi] | .ai,.two => []
  | .bi,.zero => [.ci] | .bi,.one => [] | .bi,.two => [.bi]
  | .ci,.zero => [.ai] | .ci,.one => [] | .ci,.two => [.ci]

/-- For arbitrary words, sections are obtained by following the root
permutation before reading the next letter. -/
def sect (p : Pos) : Word → Word
  | [] => []
  | l::w => letterSection l p ++ sect (root p l) w

theorem rootWord_append (p : Pos) (u v : Word) :
    rootWord p (u++v)=rootWord (rootWord p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons l u ih => exact ih (root p l)

theorem section_append (p : Pos) (u v : Word) :
    sect p (u++v)=sect p u++sect (rootWord p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons l u ih => simp [sect,rootWord,ih,List.append_assoc]

theorem root_add (p q : Pos) (l : Letter) : root (p.add q) l=p.add (root q l) := by
  cases p <;> cases q <;> cases l <;> rfl

theorem rootWord_add (p q : Pos) (w : Word) : rootWord (p.add q) w=p.add (rootWord q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons l w ih => simp only [rootWord,root_add,ih]

theorem stabilizes_all {w : Word} (h : Stabilizes w) (p : Pos) : rootWord p w=p := by
  have he := rootWord_add p .zero w
  change rootWord p w=p.add (rootWord .zero w) at he
  rw [h] at he
  exact he

def sectionBlocks (w : Word) : Blocks :=
  ⟨exponents (sect .zero w),exponents (sect .one w),exponents (sect .two w)⟩

theorem blocks_append {u v : Word} (hu : Stabilizes u) :
    sectionBlocks (u++v)=(sectionBlocks u).add (sectionBlocks v) := by
  simp [sectionBlocks,Blocks.add,section_append,stabilizes_all hu,exponent_append]

theorem stabilizes_append {u v : Word} (hu : Stabilizes u) (hv : Stabilizes v) :
    Stabilizes (u++v) := by
  unfold Stabilizes at *
  rw [rootWord_append,hu,hv]

/-- Coefficient basis of the seven Schreier generators. -/
def A0 : Coeff := ⟨1,0,0,0,0,0,0⟩
def A1 : Coeff := ⟨0,1,0,0,0,0,0⟩
def A2 : Coeff := ⟨0,0,1,0,0,0,0⟩
def C0 : Coeff := ⟨0,0,0,1,0,0,0⟩
def C1 : Coeff := ⟨0,0,0,0,1,0,0⟩
def C2 : Coeff := ⟨0,0,0,0,0,1,0⟩
def B : Coeff := ⟨0,0,0,0,0,0,1⟩

def pA : Pos → Coeff | .zero => A0 | .one => A2 | .two => A1
def pC : Pos → Coeff | .zero => C0 | .one => C2 | .two => C1

def schreierStep (p : Pos) (l : Letter) : Coeff := match l with
  | .a => pA p | .ai => (pA p).neg
  | .c => pC p | .ci => (pC p).neg
  | .b => if p=.two then B else Coeff.zero
  | .bi => if p=.zero then B.neg else Coeff.zero

def schreier (p : Pos) : Word → Coeff
  | [] => Coeff.zero
  | l::w => (schreierStep p l).add (schreier (root p l) w)

def atState (p : Pos) (w : Word) : Blocks :=
  ⟨exponents (sect p w),exponents (sect (Pos.one.add p) w),exponents (sect (Pos.two.add p) w)⟩

def rep : Pos → Word | .zero => [] | .one => [.b] | .two => [.b,.b]

def potential (p : Pos) : Blocks := sectionBlocks (rep p)

theorem atState_cons (p : Pos) (l : Letter) (w : Word) :
    atState p (l::w)=(atState p [l]).add (atState (root p l) w) := by
  simp only [atState,sect,exponent_append,Blocks.add,← root_add,exponents,Z3.add_zero]

/-- The finite Schreier correction table is computed from the actual
wreath recursions, not assumed. -/
theorem schreier_table (p : Pos) (l : Letter) :
    (potential p).add (atState p [l])=
      (matrix (schreierStep p l)).add (potential (root p l)) := by
  cases p <;> cases l <;> decide

theorem schreier_telescopes (p : Pos) (w : Word) :
    (potential p).add (atState p w) =
      (matrix (schreier p w)).add (potential (rootWord p w)) := by
  induction w generalizing p with
  | nil => change (potential p).add Blocks.zero=Blocks.zero.add (potential p); rw [Blocks.add_zero,Blocks.zero_add]
  | cons l w ih =>
    rw [atState_cons,← Blocks.add_assoc,schreier_table,Blocks.add_assoc,ih]
    simp only [schreier,rootWord,matrix_add,Blocks.add_assoc]

theorem stabilizer_image {w : Word} (hw : Stabilizes w) : Lattice (sectionBlocks w) := by
  refine ⟨schreier .zero w,?_⟩
  have h := schreier_telescopes .zero w
  change (potential .zero).add (sectionBlocks w)=_ at h
  rw [hw] at h
  change Blocks.zero.add (sectionBlocks w)=(matrix (schreier .zero w)).add Blocks.zero at h
  rw [Blocks.zero_add,Blocks.add_zero] at h
  exact h.symm

/-- Seven actual positive and negative closed stabilizer words. -/
def wordA0 : Word := [.a]
def wordA1 : Word := [.bi,.a,.b]
def wordA2 : Word := [.b,.a,.bi]
def wordC0 : Word := [.c]
def wordC1 : Word := [.bi,.c,.b]
def wordC2 : Word := [.b,.c,.bi]
def wordB : Word := [.b,.b,.b]

theorem basis_words :
    Stabilizes wordA0 ∧ sectionBlocks wordA0=matrix A0 ∧
    Stabilizes wordA1 ∧ sectionBlocks wordA1=matrix A1 ∧
    Stabilizes wordA2 ∧ sectionBlocks wordA2=matrix A2 ∧
    Stabilizes wordC0 ∧ sectionBlocks wordC0=matrix C0 ∧
    Stabilizes wordC1 ∧ sectionBlocks wordC1=matrix C1 ∧
    Stabilizes wordC2 ∧ sectionBlocks wordC2=matrix C2 ∧
    Stabilizes wordB ∧ sectionBlocks wordB=matrix B := by unfold Stabilizes; decide

theorem inverse_basis_words :
    Stabilizes (wordInv wordA0) ∧ sectionBlocks (wordInv wordA0)=matrix A0.neg ∧
    Stabilizes (wordInv wordA1) ∧ sectionBlocks (wordInv wordA1)=matrix A1.neg ∧
    Stabilizes (wordInv wordA2) ∧ sectionBlocks (wordInv wordA2)=matrix A2.neg ∧
    Stabilizes (wordInv wordC0) ∧ sectionBlocks (wordInv wordC0)=matrix C0.neg ∧
    Stabilizes (wordInv wordC1) ∧ sectionBlocks (wordInv wordC1)=matrix C1.neg ∧
    Stabilizes (wordInv wordC2) ∧ sectionBlocks (wordInv wordC2)=matrix C2.neg ∧
    Stabilizes (wordInv wordB) ∧ sectionBlocks (wordInv wordB)=matrix B.neg := by unfold Stabilizes; decide

def repeatWord (w : Word) : Nat → Word
  | 0 => [] | n+1 => w++repeatWord w n

theorem matrix_scale (n : Int) (a : Coeff) :
    matrix (Coeff.scale n a)=(matrix a).scale n := by
  cases a
  simp only [matrix,Coeff.scale,Blocks.scale,Z3.scale,Int.mul_add]

theorem scale_succ (n : Nat) (a : Blocks) :
    a.scale (Int.ofNat (n+1))=a.add (a.scale n) := by
  cases a with
  | mk a b c =>
    cases a; cases b; cases c
    simp [Blocks.scale,Blocks.add,Z3.scale,Z3.add,Int.add_mul]
    omega

theorem repeat_spec (w : Word) (h : Stabilizes w) (n : Nat) :
    Stabilizes (repeatWord w n) ∧ sectionBlocks (repeatWord w n)=(sectionBlocks w).scale n := by
  induction n with
  | zero => cases hh : sectionBlocks w; simp [repeatWord,Stabilizes,rootWord,sectionBlocks,sect,exponents,Blocks.scale,Z3.scale,Z3.zero]
  | succ n ih =>
    refine ⟨stabilizes_append h ih.1,?_⟩
    rw [repeatWord,blocks_append h,ih.2]
    exact (scale_succ n (sectionBlocks w)).symm

/-- All integer multiples, not just positive sums, have genuine words. -/
def signedWord (w : Word) (n : Int) : Word :=
  if n≥0 then repeatWord w n.toNat else repeatWord (wordInv w) n.natAbs

theorem signed_spec (w : Word) (a : Coeff) (h : Stabilizes w)
    (he : sectionBlocks w=matrix a)
    (h' : Stabilizes (wordInv w)) (he' : sectionBlocks (wordInv w)=matrix a.neg)
    (n : Int) :
    Stabilizes (signedWord w n) ∧ sectionBlocks (signedWord w n)=matrix (Coeff.scale n a) := by
  unfold signedWord
  split <;> rename_i hn
  · obtain ⟨hs,hh⟩ := repeat_spec w h n.toNat
    refine ⟨hs,?_⟩
    rw [hh,he,matrix_scale,Int.toNat_of_nonneg hn]
  · obtain ⟨hs,hh⟩ := repeat_spec (wordInv w) h' n.natAbs
    refine ⟨hs,?_⟩
    rw [hh,he',matrix_scale,matrix_neg]
    have hneg : (n.natAbs:Int) = -n := by cases n <;> simp_all
    rw [hneg]
    cases matrix a with
    | mk a b c =>
      cases a; cases b; cases c
      simp [Blocks.scale,Blocks.neg,Z3.scale,Z3.neg,Int.neg_mul,Int.mul_neg]

/-- The exact stabilizer image is the seven-dimensional sect lattice.
The reverse inclusion constructs a closed word using the seven witnesses. -/
theorem lattice_realized (a : Coeff) :
    ∃ w : Word,Stabilizes w ∧ sectionBlocks w=matrix a := by
  have ⟨h0,e0,h1,e1,h2,e2,h3,e3,h4,e4,h5,e5,h6,e6⟩ := basis_words
  have ⟨k0,f0,k1,f1,k2,f2,k3,f3,k4,f4,k5,f5,k6,f6⟩ := inverse_basis_words
  let w0 := signedWord wordA0 a.a0
  let w1 := signedWord wordA1 a.a1
  let w2 := signedWord wordA2 a.a2
  let w3 := signedWord wordC0 a.c0
  let w4 := signedWord wordC1 a.c1
  let w5 := signedWord wordC2 a.c2
  let w6 := signedWord wordB a.b
  have s0 := signed_spec _ _ h0 e0 k0 f0 a.a0
  have s1 := signed_spec _ _ h1 e1 k1 f1 a.a1
  have s2 := signed_spec _ _ h2 e2 k2 f2 a.a2
  have s3 := signed_spec _ _ h3 e3 k3 f3 a.c0
  have s4 := signed_spec _ _ h4 e4 k4 f4 a.c1
  have s5 := signed_spec _ _ h5 e5 k5 f5 a.c2
  have s6 := signed_spec _ _ h6 e6 k6 f6 a.b
  refine ⟨w0++w1++w2++w3++w4++w5++w6,?_,?_⟩
  · exact stabilizes_append (stabilizes_append (stabilizes_append (stabilizes_append
      (stabilizes_append (stabilizes_append s0.1 s1.1) s2.1) s3.1) s4.1) s5.1) s6.1
  · simp only [List.append_assoc]
    dsimp only [w0,w1,w2,w3,w4,w5,w6]
    simp only [blocks_append s0.1,blocks_append s1.1,blocks_append s2.1,
      blocks_append s3.1,blocks_append s4.1,blocks_append s5.1,
      s0.2,s1.2,s2.2,s3.2,s4.2,s5.2,s6.2,← matrix_add]
    congr 1
    cases a
    simp [Coeff.add,Coeff.scale,A0,A1,A2,C0,C1,C2,B]

theorem image_iff (x : Blocks) :
    (∃ w,Stabilizes w ∧ sectionBlocks w=x) ↔ Lattice x := by
  constructor
  · rintro ⟨w,h,rfl⟩; exact stabilizer_image h
  · rintro ⟨a,rfl⟩; exact lattice_realized a

#print axioms schreier_table
#print axioms image_iff
end RigidQuotient
