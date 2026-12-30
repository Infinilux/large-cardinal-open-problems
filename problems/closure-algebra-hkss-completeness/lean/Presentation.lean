import Coding

namespace HKSS

/-- Bounded search of a Boolean predicate for its first true index. If
there is no hit it returns the bound (which need not satisfy the test). -/
def firstHit (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => let k := firstHit p n; if p k then k else n+1

theorem firstHit_le (p : Nat → Bool) (n : Nat) : firstHit p n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change (if p (firstHit p n) then firstHit p n else n+1) ≤ n+1
    split <;> omega

theorem firstHit_correct (p : Nat → Bool) {i n : Nat} (hi : i≤n) (hp : p i=true) :
    p (firstHit p n)=true ∧ firstHit p n≤i := by
  induction n with
  | zero =>
    have : i=0 := by omega
    subst i; exact ⟨hp,Nat.le_refl _⟩
  | succ n ih =>
    unfold firstHit
    by_cases hk : p (firstHit p n)=true
    · simp only [hk,ite_true]
      exact ⟨trivial,by
        by_cases h : i≤n
        · exact (ih h).2
        · have := firstHit_le p n; omega⟩
    · have he : i=n+1 := by
        by_cases h : i≤n
        · exact False.elim (hk (ih h).1)
        · omega
      subst i
      simp [hk,hp]

namespace Heyting

variable (A : Heyting Nat) [DecidableRel A.le]

/-- Least code representing a Boolean term, computed by bounded search.
The bound is its own known code. -/
def normalize (t : BTerm Nat) : Nat :=
  firstHit (fun n => A.equalBool t (decodeTerm n)) t.code

theorem normalize_sound (t : BTerm Nat) :
    A.ofTerm (decodeTerm (A.normalize t))=A.ofTerm t := by
  have hh : A.equalBool t (decodeTerm t.code)=true := by
    rw [decode_code,A.equalBool_iff id (fun x => ⟨x,rfl⟩)]
  have h := (firstHit_correct (fun n => A.equalBool t (decodeTerm n)) (Nat.le_refl _) hh).1
  exact ((A.equalBool_iff id (fun x => ⟨x,rfl⟩) _ _).mp h).symm

theorem normalize_min (t : BTerm Nat) (n : Nat)
    (h : A.ofTerm (decodeTerm n)=A.ofTerm t) : A.normalize t≤n := by
  by_cases hn : n≤t.code
  · have he := (A.equalBool_iff id (fun x => ⟨x,rfl⟩) t (decodeTerm n)).mpr h.symm
    exact (firstHit_correct _ hn he).2
  · have := firstHit_le (fun n => A.equalBool t (decodeTerm n)) t.code
    exact Nat.le_trans this (by omega)

theorem normalize_iff (s t : BTerm Nat) :
    A.normalize s=A.normalize t ↔ A.ofTerm s=A.ofTerm t := by
  constructor
  · intro h
    rw [← A.normalize_sound s,h,A.normalize_sound]
  · intro h
    apply Nat.le_antisymm
    · exact A.normalize_min s _ ((A.normalize_sound t).trans h.symm)
    · exact A.normalize_min t _ ((A.normalize_sound s).trans h)

theorem normalize_idem (t : BTerm Nat) :
    A.normalize (decodeTerm (A.normalize t))=A.normalize t :=
  (A.normalize_iff _ _).mpr (A.normalize_sound t)

/-- Decidable subset of Nat carrying the canonical Boolean envelope.
This is a presentation with actual executable operations, not merely a
quotient with a noncomputable representative. -/
def CanonCode := {n : Nat // A.normalize (decodeTerm n)=n}

def canon (t : BTerm Nat) : A.CanonCode :=
  ⟨A.normalize t,A.normalize_idem t⟩

def codeValue (n : A.CanonCode) : A.Envelope := A.ofTerm (decodeTerm n.val)

theorem canon_value (t : BTerm Nat) : A.codeValue (A.canon t)=A.ofTerm t :=
  A.normalize_sound t

theorem codeValue_inj : Function.Injective A.codeValue := by
  intro i j h
  apply Subtype.ext
  have hh := (A.normalize_iff (decodeTerm i.val) (decodeTerm j.val)).mpr h
  simpa only [i.property,j.property] using hh

theorem codeValue_surj : Function.Surjective A.codeValue := by
  intro x
  obtain ⟨t,ht⟩ := x.property
  exact ⟨A.canon t,(A.canon_value t).trans (Subtype.ext ht.symm)⟩

theorem canon_of_code (n : A.CanonCode) : A.canon (decodeTerm n.val)=n :=
  Subtype.ext n.property

def codeBot : A.CanonCode := A.canon .bot
def codeTop : A.CanonCode := A.canon .top
def codeNeg (n : A.CanonCode) : A.CanonCode := A.canon (.neg (decodeTerm n.val))
def codeMeet (m n : A.CanonCode) : A.CanonCode :=
  A.canon (.meet (decodeTerm m.val) (decodeTerm n.val))
def codeJoin (m n : A.CanonCode) : A.CanonCode :=
  A.canon (.join (decodeTerm m.val) (decodeTerm n.val))
def codeEmbed (a : Nat) : A.CanonCode := A.canon (.atom a)
def codeInterior (x : A.CanonCode) : A.CanonCode :=
  A.codeEmbed (A.interiorTerm (decodeTerm x.val))
def codeClosure (x : A.CanonCode) : A.CanonCode :=
  A.codeNeg (A.codeInterior (A.codeNeg x))

theorem codeBot_value : A.codeValue A.codeBot=A.envBot := A.canon_value _
theorem codeTop_value : A.codeValue A.codeTop=A.envTop := A.canon_value _
theorem codeNeg_value (x : A.CanonCode) :
    A.codeValue (A.codeNeg x)=A.envNeg (A.codeValue x) := A.canon_value _
theorem codeMeet_value (x y : A.CanonCode) :
    A.codeValue (A.codeMeet x y)=A.envMeet (A.codeValue x) (A.codeValue y) := A.canon_value _
theorem codeJoin_value (x y : A.CanonCode) :
    A.codeValue (A.codeJoin x y)=A.envJoin (A.codeValue x) (A.codeValue y) := A.canon_value _
theorem codeEmbed_value (a : Nat) : A.codeValue (A.codeEmbed a)=A.embed a := A.canon_value _

theorem codeEmbed_inj : Function.Injective A.codeEmbed := by
  intro a b h
  apply A.embed_injective id (fun x => ⟨x,rfl⟩)
  rw [← A.codeEmbed_value,← A.codeEmbed_value,h]

theorem codeInterior_value (x : A.CanonCode) :
    A.codeValue (A.codeInterior x)=A.interior (A.codeValue x) := by
  rw [codeInterior,A.codeEmbed_value]
  exact (A.interior_term id (fun x => ⟨x,rfl⟩) _).symm

theorem codeClosure_value (x : A.CanonCode) :
    A.codeValue (A.codeClosure x)=A.closure (A.codeValue x) := by
  unfold codeClosure Heyting.closure
  rw [A.codeNeg_value,A.codeInterior_value,A.codeNeg_value]

def codeOpen (x : A.CanonCode) : Bool := decide ((A.codeInterior x).val=x.val)

theorem codeOpen_iff (x : A.CanonCode) :
    A.codeOpen x=true ↔ A.interior (A.codeValue x)=A.codeValue x := by
  unfold codeOpen
  rw [decide_eq_true_eq,← A.codeInterior_value]
  exact ⟨fun h => congrArg A.codeValue (Subtype.ext h),
    fun h => congrArg Subtype.val (A.codeValue_inj h)⟩

def codeDecode (x : A.CanonCode) : Nat := A.interiorTerm (decodeTerm x.val)

theorem codeDecode_open (x : A.CanonCode) (h : A.codeOpen x=true) :
    A.codeEmbed (A.codeDecode x)=x := by
  apply A.codeValue_inj
  change A.codeValue (A.codeInterior x)=A.codeValue x
  rw [A.codeInterior_value]
  exact (A.codeOpen_iff x).mp h

theorem embed_open (a : Nat) : A.codeOpen (A.codeEmbed a)=true := by
  rw [A.codeOpen_iff,A.codeEmbed_value,A.interior_embed id (fun x => ⟨x,rfl⟩)]

theorem codeDecode_embed (a : Nat) : A.codeDecode (A.codeEmbed a)=a :=
  A.codeEmbed_inj (A.codeDecode_open _ (A.embed_open a))

/-- The isomorphism-on-terms map is an executable operation on canonical
codes relative to the given source isomorphism on Nat. -/
def codeMap (B : Heyting Nat) [DecidableRel B.le] (f : Nat → Nat) (x : A.CanonCode) :
    B.CanonCode := B.canon ((decodeTerm x.val).map f)

theorem codeMap_value (B : Heyting Nat) [DecidableRel B.le] (f : HeytingHom A B) (x : A.CanonCode) :
    B.codeValue (A.codeMap B f.fn x)=f.envMap (A.codeValue x) := by
  rw [codeMap,B.canon_value,← f.map_term]
  rfl

theorem codeMap_left (B : Heyting Nat) [DecidableRel B.le] (f : HeytingIso A B) (x : A.CanonCode) :
    B.codeMap A f.fromHom.fn (A.codeMap B f.toHom.fn x)=x := by
  apply A.codeValue_inj
  rw [B.codeMap_value,A.codeMap_value,f.map_left]

theorem codeMap_right (B : Heyting Nat) [DecidableRel B.le] (f : HeytingIso A B) (x : B.CanonCode) :
    A.codeMap B f.toHom.fn (B.codeMap A f.fromHom.fn x)=x :=
  B.codeMap_left A f.symm x

#print axioms normalize_iff
#print axioms codeClosure_value
#print axioms codeDecode_embed
#print axioms codeMap_left

end Heyting
end HKSS
