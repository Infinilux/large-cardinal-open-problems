import PS1CCodingIteration

/-!
# PS1C §2: discharge the three counting interfaces by explicit codes

Run in one directory, with Lean 4.36:
```
lean -o PS1CCodingIteration.olean PS1CCodingIteration.lean
LEAN_PATH=. lean PS1CNameCounts.lean
```
We work with the *ordinal antichain presentations* in the manuscript.
Only actual ground incidence sets may be counted by ground cardinalities.
Each ground-membership hypothesis below is about an explicit code, not
about its number of possibilities. In particular, no identification of
a ground power set with the power set of an extension is used.

We first code the entire history of a prefix condition by triples of
ordinals, thus avoiding any implicit induction hypothesis that names for
each coordinate have already been counted. A second induction bounds the
width of the prefixes at active stages, including inaccessible stages
where there need not be one bound on all earlier endpoints.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PS1CCodingIteration.NameCounts
open Std
universe u

variable {C : Type u} [LE C] [LT C] (R : Ranks C)

/-- Ordinary coding operations at an infinite cardinal. The first map
codes earlier infinite cardinals as ordinals below z. The other maps
are ordinal inclusions, pairing at z, and adjoining one extra value. -/
structure Coding (R : Ranks C) where
  idx : ∀ z, Prior z → R.U z
  idx_inj : ∀ z, Inj (idx z)
  up : ∀ {a b}, a ≤ b → R.U a → R.U b
  up_inj : ∀ {a b} (h : a ≤ b), Inj (up h)
  pair : ∀ z, (R.U z × R.U z) → R.U z
  pair_inj : ∀ z, Inj (pair z)
  extra : ∀ z, Option (R.U z) → R.U z
  extra_inj : ∀ z, Inj (extra z)

def Gaps (A : C → C → Prop) : Prop :=
  (∀ s t, A s t → s < t) ∧ (∀ s t t', A s t → A s t' → t = t') ∧ Separated A

/-- A condition at cut a is represented by a collection of entries
(s,t,q,v): a decision q from the dense presentation immediately before
the s-stage specifies the ordinal v < t. The empty entry at a stage
means it is off the support. Since C indexes *infinite* cardinals,
a finite or countable presentation (e.g. the empty prefix) may use the
least infinite cardinal as a padded size bound. In the other case,
discard duplicate full records to make the presentation extensional. -/
structure Histories (R : Ranks C) (A : C → C → Prop) (size : C → C) where
  entry : ∀ a, R.U (size a) → ∀ s t, R.U (size s) → R.U t → Prop
  legal : ∀ a p s t q v, entry a p s t q v → s < a ∧ A s t
  presentation : ∀ a, (∀ z, size a ≤ z) ∨ Inj (entry a)
  easton : ∀ a t, A a t → ∀ p, ∃ y, y < a ∧
    ∀ s z q v, entry a p s z q v → s ≤ y

variable (D : Coding R) {A : C → C → Prop} {size : C → C}
  (H : Histories R A size) [IsLinearOrder C] [LawfulOrderLT C]

section History
variable (K : Scale R) {W : State R}

/-- At cut a, code the entries that fit under z into a subset of z.
The endpoint t is determined by s and need not itself be encoded. -/
def packed (z a : C) (p : R.U (size a)) : Sub R z := fun k =>
  ∃ (s t : C) (q : R.U (size s)) (v : R.U t)
    (hs : s < z) (hq : size s ≤ z) (hv : t ≤ z),
    H.entry a p s t q v ∧ k = D.pair z
      (D.idx z ⟨s,hs⟩,D.pair z (D.up hq q,D.up hv v))

def Fits (z a : C) (p : R.U (size a)) : Prop :=
  ∀ s t q v, H.entry a p s t q v → t ≤ z

def Smaller (a : C) : Prop := ∀ s t, s < a → A s t → size s ≤ s

def InGround (X : State R) : Prop := ∀ z a p, X.sets z (packed R D H z a p)

variable (gaps : Gaps A)

include gaps in
theorem recover_entry {a z : C} {p p' : R.U (size a)}
    (short : Smaller (A := A) (size := size) a)
    (fits : Fits R H z a p) (eq : packed R D H z a p = packed R D H z a p')
    {s t : C} {q : R.U (size s)} {v : R.U t} (h : H.entry a p s t q v) :
    H.entry a p' s t q v := by
  obtain ⟨hsa,hA⟩ := H.legal _ _ _ _ _ _ h
  have hv := fits _ _ _ _ h
  have hs : s < z := lt_of_lt_of_le (gaps.1 _ _ hA) hv
  have hq : size s ≤ z := le_trans (short s t hsa hA) (le_of_lt hs)
  let k := D.pair z (D.idx z ⟨s,hs⟩,D.pair z (D.up hq q,D.up hv v))
  have hk : packed R D H z a p k := ⟨s,t,q,v,hs,hq,hv,h,rfl⟩
  rw [eq] at hk
  obtain ⟨s',t',q',v',hs',hq',hv',h',he⟩ := hk
  have hh := Prod.mk.inj (D.pair_inj z _ _ he)
  have ss := congrArg Subtype.val (D.idx_inj z _ _ hh.1)
  change s = s' at ss
  subst s'
  have tt := gaps.2.1 _ _ _ hA (H.legal _ _ _ _ _ _ h').2
  subst t'
  have hpair := Prod.mk.inj (D.pair_inj z _ _ hh.2)
  have qq := D.up_inj hq _ _ hpair.1
  have vv := D.up_inj hv _ _ hpair.2
  subst q'; subst v'; exact h'

include gaps in
theorem recover {a z : C} {p p' : R.U (size a)}
    (short : Smaller (A := A) (size := size) a)
    (fits : Fits R H z a p) (fits' : Fits R H z a p')
    (eq : packed R D H z a p = packed R D H z a p') (ext : Inj (H.entry a)) : p = p' := by
  apply ext
  funext s t q v
  exact propext ⟨fun h => recover_entry R D H gaps short fits eq h,
    fun h => recover_entry R D H gaps short fits' eq.symm h⟩

/- Restricting the support below a regular a bounds active *indices*.
To bound the endpoints too, take the one supported interval whose
endpoint exceeds the support bound, if there is one. Disjointness
prevents a second such interval; otherwise keep the support bound.
The proof below needs no cardinal-cofinality arithmetic. -/
include gaps in
theorem fits_at_active {a t : C} (h : A a t) (p : R.U (size a)) :
    ∃ z, z < a ∧ Fits R H z a p := by
  classical
  obtain ⟨y,hy,small⟩ := H.easton a t h p
  by_cases ht : ∃ s z q v, H.entry a p s z q v ∧ y < z
  · obtain ⟨s,z,q,v,he,hyz⟩ := ht
    obtain ⟨hsa,hA⟩ := H.legal _ _ _ _ _ _ he
    refine ⟨z,gaps.2.2 hA h hsa,?_⟩
    intro b k j w hb
    have hB := (H.legal _ _ _ _ _ _ hb).2
    rcases lt_trichotomy b s with hbs | hbs | hbs
    · exact le_of_lt (lt_trans (gaps.2.2 hB hA hbs) (gaps.1 _ _ hA))
    · subst b; exact le_of_eq (gaps.2.1 _ _ _ hB hA)
    · exact (not_le_of_gt (lt_trans hyz (gaps.2.2 hA hB hbs)) (small _ _ _ _ hb)).elim
  · exact ⟨y,hy,fun s z q v he => not_lt.mp (fun hzy => ht ⟨s,z,q,v,he,hzy⟩)⟩

/-- A cofinal supply of suitable bounds suffices. In a block, we may
pad a support bound below b to b; this avoids using GCH below the block. -/
def Envelope (X : State R) (A : C → C → Prop) : Prop :=
  ∀ a t, A a t → ∀ z, z < a → ∃ y, z ≤ y ∧ y < a ∧ X.cont y ≤ a

variable (ground : InGround R D H W) (below : Envelope R W A)

include gaps K ground below in
theorem active_size (a t : C) (ha : A a t) : size a ≤ a := by
  induction a using R.wf.induction generalizing t with
  | h a ih =>
    rcases H.presentation a with small | ext
    · exact small a
    have short : Smaller (A := A) (size := size) a := fun s t hs h => ih s hs t h
    have obtain_cut (p : R.U (size a)) :
        ∃ z, z < a ∧ Fits R H z a p ∧ W.cont z ≤ a := by
      obtain ⟨x,hx,hfit⟩ := fits_at_active R H gaps ha p
      obtain ⟨y,hxy,hy,hsize⟩ := below a t ha x hx
      exact ⟨y,hy,fun _ _ _ _ h => le_trans (hfit _ _ _ _ h) hxy,hsize⟩
    let z (p : R.U (size a)) := Classical.choose (obtain_cut p)
    have hz (p) : z p < a ∧ Fits R H (z p) a p ∧ W.cont (z p) ≤ a :=
      Classical.choose_spec (obtain_cut p)
    have hex p := (W.complete _ _).mp (ground (z p) a p)
    let num p := Classical.choose (hex p)
    have hn p : W.list (z p) (num p) = packed R D H (z p) a p :=
      Classical.choose_spec (hex p)
    let up p := (hz p).2.2
    let f (p : R.U (size a)) := D.pair a
      (D.idx a ⟨z p,(hz p).1⟩,D.up (up p) (num p))
    have drop {z z' : C} (he : z = z') {u : R.U (W.cont z)} {v : R.U (W.cont z')}
        {b : W.cont z ≤ a} {b' : W.cont z' ≤ a}
        (eq : D.up b u = D.up b' v) {p q : R.U (size a)}
        (hp : Fits R H z a p) (hq : Fits R H z' a q)
        (hu : W.list z u = packed R D H z a p)
        (hv : W.list z' v = packed R D H z' a q) : p = q := by
      subst z'
      exact recover R D H gaps short hp hq
        (hu.symm.trans ((congrArg (W.list z) (D.up_inj b _ _ eq)).trans hv)) ext
    refine (K.compare _ _).mpr ⟨f,?_⟩
    intro p q he
    have pairEq := Prod.mk.inj (D.pair_inj a _ _ he)
    have hez : z p = z q := congrArg Subtype.val (D.idx_inj a _ _ pairEq.1)
    exact drop hez pairEq.2 (hz p).2.1 (hz q).2.1 (hn p) (hn q)

include gaps K ground below in
theorem bounded_size (a z : C) (sup : ∀ s t, s < a → A s t → t ≤ z) :
    size a ≤ W.cont z := by
  rcases H.presentation a with small | ext
  · exact small _
  have short : Smaller (A := A) (size := size) a :=
    fun s t _ h => active_size R D H K gaps ground below s t h
  have fits (p) : Fits R H z a p := by
    intro s t q v h
    obtain ⟨hsa,hs⟩ := H.legal _ _ _ _ _ _ h
    exact sup s t hsa hs
  exact lower_bound R K W _ (ground z a)
    (fun p q he => recover R D H gaps short (fits p) (fits q) he ext)

end History

/-! ### Nice names on a dense presentation -/

variable (K : Scale R) {W V : State R}

/-- An ordinary nice name for a subset of n is a relation indexed by
n and a dense set of conditions of size p. -/
def niceCode {p n m : C} (hn : n ≤ m) (hp : p ≤ m)
    (f : R.U n → R.U p → Prop) : Sub R m :=
  fun k => ∃ i q, f i q ∧ k = D.pair m (D.up hn i,D.up hp q)

theorem nice_read {p n m : C} (hn : n ≤ m) (hp : p ≤ m)
    (f : R.U n → R.U p → Prop) (i : R.U n) (q : R.U p) :
    niceCode R D hn hp f (D.pair m (D.up hn i,D.up hp q)) ↔ f i q := by
  constructor
  · rintro ⟨j,u,h,he⟩
    have hij := Prod.mk.inj (D.pair_inj _ _ _ he)
    have e1 := D.up_inj hn _ _ hij.1
    have e2 := D.up_inj hp _ _ hij.2
    subst j; subst u; exact h
  · exact fun h => ⟨_,_,h,rfl⟩

structure Nice (X Y : State R) (p n : C) where
  G : R.U p → Prop
  name : R.U (Y.cont n) → R.U n → R.U p → Prop
  value : ∀ i k, Y.list n i k ↔ ∃ q, G q ∧ name i k q
  ground : ∀ m (hn : n ≤ m) (hp : p ≤ m) i, X.sets m (niceCode R D hn hp (name i))

include K in
theorem count_nice {p n m : C} (N : Nice R D W V p n) (hn : n ≤ m) (hp : p ≤ m) :
    V.cont n ≤ W.cont m := by
  refine lower_bound R K W _ (N.ground m hn hp) ?_
  intro i j he
  apply V.unique n
  dsimp only at he
  have names_eq : N.name i = N.name j := by
    funext k q; apply propext
    rw [← nice_read R D hn hp (N.name i) k q,he,nice_read]
  funext k; apply propext
  rw [N.value,N.value,names_eq]

/-- If n ≤ r⁺, encode a list of ≤ r deciding conditions at each k<n
as a ternary relation on r⁺. Each padded condition at k is an ordinal
below r⁺⁺, hence a subset of r⁺ via the *pre-stage* GCH bijection.
Only this code, not a family of arbitrary new subsets, is counted. -/
def thinCode (X : State R) {n r : C}
    (hn : n ≤ R.succ r) (hg : plus R r 2 ≤ X.cont (R.succ r))
    (f : R.U n → R.U r → Option (R.U (plus R r 2))) : Sub R (R.succ r) :=
  fun k => ∃ i q z,
    X.list (R.succ r) (D.up hg (D.extra _ (f i q))) z ∧
      k = D.pair (R.succ r) (D.up hn i,
        D.pair (R.succ r) (D.up (le_of_lt (R.advance r)) q,z))

theorem thin_read (X : State R) {n r : C}
    (hn : n ≤ R.succ r) (hg : plus R r 2 ≤ X.cont (R.succ r))
    (f : R.U n → R.U r → Option (R.U (plus R r 2)))
    (i : R.U n) (q : R.U r) (z : R.U (R.succ r)) :
    thinCode R D X hn hg f (D.pair (R.succ r) (D.up hn i,
      D.pair (R.succ r) (D.up (le_of_lt (R.advance r)) q,z))) ↔
        X.list (R.succ r) (D.up hg (D.extra _ (f i q))) z := by
  constructor
  · rintro ⟨j,v,w,h,he⟩
    have hij := Prod.mk.inj (D.pair_inj _ _ _ he)
    have hvw := Prod.mk.inj (D.pair_inj _ _ _ hij.2)
    have e1 := D.up_inj hn _ _ hij.1
    have e2 := D.up_inj (le_of_lt (R.advance r)) _ _ hvw.1
    have e3 := hvw.2
    subst j; subst v; subst w; exact h
  · exact fun h => ⟨i,q,z,h,rfl⟩

theorem thin_inj (X : State R) {n r : C}
    (hn : n ≤ R.succ r) (hg : plus R r 2 ≤ X.cont (R.succ r)) :
    Inj (thinCode R D X hn hg) := by
  intro f g he
  funext i q
  apply D.extra_inj
  apply D.up_inj hg
  apply X.unique (R.succ r)
  funext z; apply propext
  rw [← thin_read R D X hn hg f i q z,he,thin_read]

/-- The r⁺-chain condition supplies ≤ r entries (padded with none)
in every deciding antichain. -/
structure Thin (X Y : State R) (r n : C) where
  G : R.U (plus R r 2) → Prop
  name : R.U (Y.cont n) → R.U n → R.U r → Option (R.U (plus R r 2))
  value : ∀ i k, Y.list n i k ↔ ∃ j q, G q ∧ name i k j = some q
  ground : ∀ (hn : n ≤ R.succ r) (hg : plus R r 2 ≤ X.cont (R.succ r)) i,
    X.sets (R.succ r) (thinCode R D X hn hg (name i))

include K in
theorem count_thin {r n : C} (N : Thin R D W V r n)
    (hn : n ≤ R.succ r) (hg : plus R r 2 ≤ W.cont (R.succ r)) :
    V.cont n ≤ W.cont (R.succ r) := by
  refine lower_bound R K W _ (N.ground hn hg) ?_
  intro i j he
  have h := thin_inj R D W hn hg _ _ he
  apply V.unique n
  funext k; apply propext
  rw [N.value,N.value,h]

/-- No cardinal estimates in this single-stage input. -/
structure CohenNames (X Y : State R) (r : C) where
  generic : Cohen.Reading (R.U (plus R r 2)) (R.U r)
  evaluated : ∀ i, Y.sets r (Cohen.row generic i)
  closed : ∀ n, n < r → Y.sets n = X.sets n
  thin : ∀ n, r ≤ n → n ≤ R.succ r → Thin R D X Y r n
  wide : ∀ n, plus R r 2 ≤ n → Nice R D X Y (plus R r 2) n

def toAdd {r : C} (N : CohenNames R D W V r) (h : GCH R W (R.succ r)) :
    AddFacts R W V r where
  generic := N.generic
  evaluated := N.evaluated
  closed := N.closed
  nice := by
    intro n hr hn
    have eq : W.cont (R.succ r) = plus R r 2 := h
    rw [← eq,W.expPower hn]
    exact count_thin R D K (N.thin n hr hn) hn (le_of_eq eq.symm)
  small := fun n hn => count_nice R D K (N.wide n hn) (le_refl _) hn

/-! ### Connect the actual codes to the integrated proof -/

/-- This is `Track` with the two cardinal estimates *removed*.
The remaining forcing inputs are extensional dense histories, nice
representations of subsets, the trivial case and closed factorization. -/
structure Coded (X Y : State R) (A : C → C → Prop) where
  atCut : C → State R
  size : C → C
  histories : Histories R A size
  ground : InGround R D histories X
  nice : ∀ a n, Nice R D X (atCut a) (size a) n
  trivial : ∀ a, (∀ s t, s < a → ¬ A s t) → atCut a = X
  closed : ∀ a b n, a ≤ b → (∀ s t, a ≤ s → s < b → A s t → n < s) →
    (atCut b).sets n = (atCut a).sets n
  tail : ∀ a n, (∀ s t, a ≤ s → A s t → n < s) → Y.sets n = (atCut a).sets n

def toTrack (T : Coded R D W V A) (gaps : Gaps A) (env : Envelope R W A) :
    Track R W V A where
  atCut := T.atCut
  size := T.size
  bounded := bounded_size R D T.histories K gaps T.ground env
  names := fun a n _ hn hp => count_nice R D K (T.nice a n) hn hp
  trivial := T.trivial
  closed := T.closed
  tail := T.tail

variable (S : Suprema R) (P : Plan R)

theorem live_gaps : Gaps (Live R S P) := by
  refine ⟨?_,?_,live_separated R S P⟩
  · rintro _ _ ⟨t,h,rfl⟩
    exact lt_of_le_of_lt (starts_early R S P h) (width R S t)
  · rintro _ _ _ ⟨k,hk,rfl⟩ ⟨t,ht,rfl⟩
    exact congrArg (stopAt R S) (active_unique R S P hk ht)

theorem slot_gaps {l : C} (d : Bits R l) : Gaps (Slots R S l d) := by
  refine ⟨?_,?_,slots_separated R S d⟩
  · rintro _ _ ⟨_,_,rfl⟩; exact below_plus R _ (m := 2) (by decide)
  · rintro _ _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩; rfl

theorem live_envelope (h : ∀ n, GCH R W n) : Envelope R W (Live R S P) :=
  fun _ _ _ z hz => ⟨z,le_refl _,hz,le_trans (le_of_eq (h z)) (R.least hz)⟩

theorem slot_envelope {l : C} (d : Bits R l)
    (h : ∀ n, beginAt R S l ≤ n → GCH R W n) : Envelope R W (Slots R S l d) := by
  intro a _ ha z hz
  rcases le_total (a := beginAt R S l) (b := z) with hb | hb
  · exact ⟨z,le_refl _,hz,le_trans (le_of_eq (h z hb)) (R.least hz)⟩
  · have hba := slots_above R S d ha
    exact ⟨_,hb,hba,le_trans (le_of_eq (h _ (le_refl _))) (R.least hba)⟩

def SlotNames {l : C} (d : Bits R l) (T : Coded R D W V (Slots R S l d)) : Prop :=
  ∀ i : Bit R l, let r := slot R S l i (d i)
                  let X := T.atCut r
                  GCH R X (predSlot R S l i (d i)) →
                  GCH R X r → GCH R X (R.succ r) →
                  Nonempty (CohenNames R D X (T.atCut (R.succ r)) r)

structure Recipe (T : Coded R D W V (Live R S P)) : Prop where
  ordinary : ∀ l, Active R S P (beginAt R S l) l →
    (∀ n, beginAt R S l ≤ n → GCH R (T.atCut (beginAt R S l)) n) →
    (∃ d, Rows R (T.atCut (beginAt R S l)) l d) →
    ∃ d, Rows R (T.atCut (beginAt R S l)) l d ∧
      ∃ U : Coded R D (T.atCut (beginAt R S l)) (T.atCut (R.succ (beginAt R S l)))
        (Slots R S l d), SlotNames R D S d U
  prep : ∀ a t, Active R S P a t → P.pick a = some t →
    Passes R S (T.atCut a) (T.atCut (R.succ a)) a t

variable (T : Coded R D W V (Live R S P)) (ground : ∀ n, GCH R W n)
    (E : Recipe R D S P T)

include E in
theorem toExecution : Execution R S P
    (toTrack R D K T (live_gaps R S P) (live_envelope R S P ground)) := by
  refine ⟨?_,E.prep⟩
  intro l ha hh hr
  obtain ⟨d,hd,U,hU⟩ := E.ordinary l ha hh hr
  refine ⟨d,hd,toTrack R D K U (slot_gaps R S d) (slot_envelope R S d hh),?_⟩
  intro i r X hpred hr hg
  obtain ⟨N⟩ := hU i hpred hr hg
  exact ⟨toAdd R D K N hg⟩

/- All cardinal estimates for both levels are now consequences of
the coded presentations and ground facts, rather than additional inputs. -/
include K T ground E in
theorem from_name_codes :
    B R V ∧ (∀ l, Correct R S V l) ∧
    (∀ l X, Accept R S V l X ↔ X = V.sets l) := by
  let U := toTrack R D K T (live_gaps R S P) (live_envelope R S P ground)
  have run : Execution R S P U := toExecution R D K S P T ground E
  have all := integrated_coding R S P K U ground run
  exact ⟨all.1,all.2,integrated_reader R S P K U ground run⟩

#print axioms recover
#print axioms fits_at_active
#print axioms active_size
#print axioms bounded_size
#print axioms count_nice
#print axioms count_thin
#print axioms toExecution
#print axioms from_name_codes
end PS1CCodingIteration.NameCounts
