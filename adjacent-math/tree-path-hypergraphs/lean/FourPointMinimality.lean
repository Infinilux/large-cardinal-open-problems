import Std

namespace TreePathHypergraphs.FourPoint
abbrev Vertex := Fin 4
abbrev Edge := Fin 16
abbrev Graph := BitVec 6
abbrev Fam := BitVec 15

def Sub (x y : Fam) : Prop := x &&& y = x
instance (x y : Fam) : Decidable (Sub x y) := inferInstanceAs (Decidable (x &&& y = x))
private theorem subIff (x y : Fam) :
    Sub x y ↔ ∀ i, i < 15 → x.getLsbD i = true → y.getLsbD i = true := by
  simp only [Sub, BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_and, Bool.and_eq_left_iff_imp]

private theorem subOrLeft (x y : Fam) : Sub x (x ||| y) := by
  rw [subIff]; intro i _ hx; simp [hx]
private theorem subOrRight (x y : Fam) : Sub y (x ||| y) := by
  rw [subIff]; intro i _ hy; simp [hy]

private theorem subTrans {x y z : Fam} (h : Sub x y) (k : Sub y z) : Sub x z := by
  rw [subIff] at *; exact fun i hi hx => k i hi (h i hi hx)
def bit (s : Edge) : Fam := if s = 0 then 0 else (1 : Fam) <<< (s.val - 1)
def Has (f : Fam) (s : Edge) : Prop := s ≠ 0 ∧ Sub (bit s) f
instance (f : Fam) (s : Edge) : Decidable (Has f s) := by unfold Has; infer_instance

def inside (s : Edge) (v : Vertex) : Bool := Nat.testBit s.val v.val
def meet (s t : Edge) : Bool := (List.finRange 4).any fun v => inside s v && inside t v

def family : List Edge → Fam
  | [] => 0
  | s :: ss => bit s ||| family ss

theorem memberBits {s : Edge} {ss : List Edge} (hs : s ∈ ss) : Sub (bit s) (family ss) := by
  induction hs with
  | head ss => exact subOrLeft _ _
  | tail a _ ih => exact subTrans ih (subOrRight _ _)

def trees : List (Graph × Fam) := [(7, 5599), (13, 17903), (14, 20987), (19, 18143), (22, 22427), (25, 9967), (26, 25339), (28, 26539), (35, 22751), (37, 23951), (41, 26863), (42, 14587), (44, 31147), (49, 28303), (50, 31387), (52, 16267)]
def orders : List (List Vertex) := [
  [0, 1, 2, 3],
  [0, 1, 3, 2],
  [0, 2, 1, 3],
  [0, 2, 3, 1],
  [0, 3, 1, 2],
  [0, 3, 2, 1],
  [1, 0, 2, 3],
  [1, 0, 3, 2],
  [1, 2, 0, 3],
  [1, 2, 3, 0],
  [1, 3, 0, 2],
  [1, 3, 2, 0],
  [2, 0, 1, 3],
  [2, 0, 3, 1],
  [2, 1, 0, 3],
  [2, 1, 3, 0],
  [2, 3, 0, 1],
  [2, 3, 1, 0],
  [3, 0, 1, 2],
  [3, 0, 2, 1],
  [3, 1, 0, 2],
  [3, 1, 2, 0],
  [3, 2, 0, 1],
  [3, 2, 1, 0]
]
def hellyObs : List (Fam × List Edge) := [
  (52, [6, 5, 3]),
  (772, [10, 9, 3]),
  (832, [7, 10, 9]),
  (1072, [11, 6, 5]),
  (2320, [12, 9, 5]),
  (2368, [7, 12, 9]),
  (2592, [12, 10, 6]),
  (2624, [7, 12, 10]),
  (3088, [11, 12, 5]),
  (3104, [11, 12, 6]),
  (3136, [11, 7, 12]),
  (4132, [13, 6, 3]),
  (4612, [13, 10, 3]),
  (4640, [13, 10, 6]),
  (4672, [13, 7, 10]),
  (5152, [13, 11, 6]),
  (8212, [14, 5, 3]),
  (8452, [14, 9, 3]),
  (8464, [14, 9, 5]),
  (8512, [14, 7, 9]),
  (9232, [14, 11, 5]),
  (12292, [14, 13, 3]),
  (13376, [14, 13, 11, 7])
]
def chordObs : List (Fam × List Edge) := [
  (816, [10, 6, 5, 9]),
  (2340, [12, 6, 3, 9]),
  (2580, [12, 5, 3, 10])
]
def localObs : List (Fam × List Edge) := [
  (16660, [9, 5, 3, 15]),
  (16932, [10, 6, 3, 15]),
  (17744, [9, 11, 5, 7, 15]),
  (18016, [10, 11, 6, 7, 15]),
  (18480, [12, 6, 5, 15]),
  (19200, [12, 10, 9, 15]),
  (20804, [9, 13, 3, 7, 15]),
  (21524, [5, 13, 3, 11, 15]),
  (21568, [13, 11, 7, 15]),
  (22624, [12, 13, 6, 7, 15]),
  (24064, [12, 13, 10, 11, 15]),
  (25156, [10, 14, 3, 7, 15]),
  (25636, [6, 14, 3, 11, 15]),
  (25664, [14, 11, 7, 15]),
  (26704, [12, 14, 5, 7, 15]),
  (27904, [12, 14, 9, 11, 15]),
  (28720, [6, 14, 5, 13, 15]),
  (28736, [14, 13, 7, 15]),
  (29440, [10, 14, 9, 13, 15]),
  (29696, [14, 13, 11, 15])
]

def intervals (ss : List Edge) (p : List Vertex) : Bool :=
  ss.all fun s => (List.finRange 4).all fun a => (List.finRange 4).all fun b =>
    (List.finRange 4).all fun c =>
      !(inside s a && inside s c &&
        decide (p.idxOf a ≤ p.idxOf b) && decide (p.idxOf b ≤ p.idxOf c)) || inside s b

def Helly (f : Fam) : Prop :=
  ∀ ss : List Edge, (∀ s ∈ ss, Has f s) → (∀ s ∈ ss, ∀ t ∈ ss, meet s t = true) →
    ∃ a : Vertex, ∀ s ∈ ss, inside s a = true

def ChordalNecessary (f : Fam) : Prop :=
  ∀ a b c d : Edge, Has f a → Has f b → Has f c → Has f d →
    meet a b = true → meet b c = true → meet c d = true → meet d a = true →
    meet a c = true ∨ meet b d = true

/-- Only the local interval test on the entire ground set is needed. -/
def GroundIntervals (f : Fam) : Prop :=
  Has f 15 → ∃ p : List Vertex, p ∈ orders ∧
    ∀ a b c : Vertex, ∀ s : Edge, Has f s →
      inside s a = true → inside s c = true →
      p.idxOf a ≤ p.idxOf b → p.idxOf b ≤ p.idxOf c → inside s b = true

def adj (g : Graph) (a b : Vertex) : Bool :=
  match a.val, b.val with
  | 0, 1 | 1, 0 => g[0]
  | 0, 2 | 2, 0 => g[1]
  | 0, 3 | 3, 0 => g[2]
  | 1, 2 | 2, 1 => g[3]
  | 1, 3 | 3, 1 => g[4]
  | 2, 3 | 3, 2 => g[5]
  | _, _ => false

def follows (g : Graph) : List Vertex → Bool
  | [] | [_] => true
  | a :: b :: tl => adj g a b && follows g (b :: tl)

def simplePath (g : Graph) (s : Edge) (p : List Vertex) : Prop :=
  p.Nodup ∧ (∀ v, inside s v = true ↔ v ∈ p) ∧ follows g p = true
instance (g : Graph) (s : Edge) (p : List Vertex) : Decidable (simplePath g s p) := by
  unfold simplePath
  infer_instance

def cycle (g : Graph) (p : List Vertex) : Bool :=
  match p with
  | a :: b :: c :: tl => follows g ([a,b,c] ++ tl ++ [a])
  | _ => false

def connected (g : Graph) : Prop :=
  ∀ a b : Vertex, ∃ p ∈ orders.flatMap (fun p => (List.range 4).flatMap
      (fun start => (List.range 4).map (fun n => (p.drop start).take (n + 1)))),
    p.head? = some a ∧ p.getLast? = some b ∧ follows g p = true
instance (g : Graph) : Decidable (connected g) := by unfold connected; infer_instance

def noCycle (g : Graph) : Prop :=
  ∀ p ∈ orders, cycle g p = false ∧ cycle g (p.take 3) = false
instance (g : Graph) : Decidable (noCycle g) := by unfold noCycle; infer_instance

def isTree (g : Graph) : Prop := connected g ∧ noCycle g
instance (g : Graph) : Decidable (isTree g) := by unfold isTree; infer_instance

def supportOK (g : Graph) (f : Fam) : Prop :=
  isTree g ∧ ∀ s : Edge, Has f s → ∃ p ∈ orders, simplePath g s (p.filter (inside s))
instance (g : Graph) (f : Fam) : Decidable (supportOK g f) := by unfold supportOK; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem treesVerified : ∀ r ∈ trees, supportOK r.1 r.2 := by
  decide +kernel

private theorem certPath {f g : Fam} {t : Graph} (h : supportOK t g) (hf : Sub f g) :
    supportOK t f :=
  ⟨h.1, fun s m => h.2 s ⟨m.1, subTrans m.2 hf⟩⟩

def covering (possible required : Fam) : Bool :=
  trees.any (fun r => decide (Sub possible r.2)) ||
  (hellyObs ++ chordObs ++ localObs).any (fun r => decide (Sub r.1 required))

def cert : Nat → Fam → Fam → Bool
  | 0, p, r => covering p r
  | n + 1, p, r =>
      covering p r ||
      (cert n (p &&& ~~~(BitVec.twoPow 15 n)) r &&
       cert n p (r ||| (BitVec.twoPow 15 n)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem covers : cert 15 (~~~(0 : Fam)) 0 = true := by
  decide +kernel


private def HellyBad (ss : List Edge) : Prop :=
  (∀ s ∈ ss, s ≠ 0) ∧ (∀ s ∈ ss, ∀ t ∈ ss, meet s t = true) ∧
  ∀ a : Vertex, ss.any (fun s => !inside s a) = true
instance (ss : List Edge) : Decidable (HellyBad ss) := by unfold HellyBad; infer_instance

private def ChordBad : List Edge → Prop
  | [a,b,c,d] => (∀ s ∈ [a,b,c,d], s ≠ 0) ∧ meet a b = true ∧ meet b c = true ∧
      meet c d = true ∧ meet d a = true ∧ meet a c = false ∧ meet b d = false
  | _ => False
instance (ss : List Edge) : Decidable (ChordBad ss) := by
  rcases ss with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,ss⟩⟩⟩⟩⟩ <;>
    simp only [ChordBad] <;> infer_instance

private def IntervalBad (ss : List Edge) : Prop :=
  15 ∈ ss ∧ (∀ s ∈ ss, s ≠ 0) ∧ ∀ p ∈ orders, intervals ss p = false
instance (ss : List Edge) : Decidable (IntervalBad ss) := by unfold IntervalBad; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem hellyVerified : ∀ r ∈ hellyObs, r.1 = family r.2 ∧ HellyBad r.2 := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem chordVerified : ∀ r ∈ chordObs, r.1 = family r.2 ∧ ChordBad r.2 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem localVerified : ∀ r ∈ localObs, r.1 = family r.2 ∧ IntervalBad r.2 := by
  decide +kernel

private theorem hasOfWitness {f : Fam} {ss : List Edge} {s : Edge} (h : Sub (family ss) f)
    (hs : s ∈ ss) (hz : s ≠ 0) : Has f s := ⟨hz, subTrans (memberBits hs) h⟩

private theorem rejectHelly {f : Fam} (h : Helly f) {ss : List Edge}
    (hs : Sub (family ss) f) (hw : HellyBad ss) : False := by
  obtain ⟨a, ha⟩ := h ss (fun s mem => hasOfWitness hs mem (hw.1 s mem)) hw.2.1
  obtain ⟨s, hm, hn⟩ := List.any_eq_true.mp (hw.2.2 a)
  simp only [Bool.not_eq_true'] at hn
  have he := ha s hm
  rw [hn] at he
  contradiction

private theorem rejectChord {f : Fam} (h : ChordalNecessary f) {ss : List Edge}
    (hs : Sub (family ss) f) (hw : ChordBad ss) : False := by
  rcases ss with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,ss⟩⟩⟩⟩⟩ <;>
    simp only [ChordBad] at hw
  obtain ⟨hz, ab, bc, cd, da, ac, bd⟩ := hw
  have hall : ∀ s ∈ [a,b,c,d], Has f s :=
    fun s hm => hasOfWitness hs hm (hz s hm)
  rcases h a b c d (hall a (by simp)) (hall b (by simp)) (hall c (by simp))
      (hall d (by simp)) ab bc cd da with ya | yb
  · simp [ac] at ya
  · simp [bd] at yb

private theorem rejectInterval {f : Fam} (h : GroundIntervals f) {ss : List Edge}
    (hs : Sub (family ss) f) (hw : IntervalBad ss) : False := by
  obtain ⟨p, hp, hl⟩ := h (hasOfWitness hs hw.1 (by decide))
  have ht : intervals ss p = true := by
    simp only [intervals, List.all_eq_true]
    intro s hs' a _ b _ c _
    have hh := hl a b c s (hasOfWitness hs hs' (hw.2.1 s hs'))
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    cases H : (inside s a && inside s c && decide (p.idxOf a ≤ p.idxOf b) &&
      decide (p.idxOf b ≤ p.idxOf c))
    · exact Or.inl rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at H
      exact Or.inr (hh H.1.1.1 H.1.1.2 H.1.2 H.2)

  simp [hw.2.2 p hp] at ht

private theorem topBound (f : Fam) : Sub f (~~~(0 : Fam)) := by
  rw [subIff]
  intro i hi _
  change (BitVec.allOnes 15).getLsbD i = true
  simp only [BitVec.getLsbD_allOnes, decide_eq_true_eq, hi]
private theorem bottomBound (f : Fam) : Sub 0 f := by
  rw [subIff]
  simp
private theorem clearBound {f p b : Fam} (h : Sub f p) (z : f &&& b = 0) :
    Sub f (p &&& ~~~b) := by
  rw [subIff] at *
  intro i hi hf
  have hz := congrArg (fun q : Fam => q.getLsbD i) z
  simp [hf] at hz
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, hz, Bool.not_false, h i hi hf, Bool.and_self]
private theorem setBound {f r b : Fam} (h : Sub r f) (z : Sub b f) :
    Sub (r ||| b) f := by
  rw [subIff] at *
  intro i hi hor
  simp only [BitVec.getLsbD_or, Bool.or_eq_true] at hor
  rcases hor with hr | hb
  · exact h i hi hr
  · exact z i hi hb

private theorem oneBit (f : Fam) (n : Nat) :
    f &&& (BitVec.twoPow 15 n) = 0 ∨ Sub (BitVec.twoPow 15 n) f := by
  unfold Sub
  rw [BitVec.twoPow_and, BitVec.and_twoPow]
  cases f.getLsbD n <;> simp

private theorem coveringSound {f p r : Fam} (pr : Sub f p) (rr : Sub r f)
    (hf : Helly f) (hc : ChordalNecessary f) (hi : GroundIntervals f)
    (h : covering p r = true) : ∃ g, supportOK g f := by
  unfold covering at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨t, hm, ht⟩ := List.any_eq_true.mp h
    exact ⟨t.1, certPath (treesVerified t hm) (subTrans pr (of_decide_eq_true ht))⟩
  · obtain ⟨t, hm, ht⟩ := List.any_eq_true.mp h
    have hh : Sub t.1 f := subTrans (of_decide_eq_true ht) rr
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · obtain ⟨he, ho⟩ := hellyVerified t hm
      exact (rejectHelly hf (he ▸ hh) ho).elim
    · obtain ⟨he, ho⟩ := chordVerified t hm
      exact (rejectChord hc (he ▸ hh) ho).elim
    · obtain ⟨he, ho⟩ := localVerified t hm
      exact (rejectInterval hi (he ▸ hh) ho).elim

private theorem certSound {f : Fam} (hf : Helly f) (hc : ChordalNecessary f)
    (hi : GroundIntervals f) :
    ∀ n p r, Sub f p → Sub r f → cert n p r = true → ∃ g, supportOK g f
  | 0, _, _, hp, hr, h => coveringSound hp hr hf hc hi h
  | n + 1, p, r, hp, hr, h => by
    simp only [cert, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h0,h1⟩
    · exact coveringSound hp hr hf hc hi h
    rcases oneBit f n with z | z
    · exact certSound hf hc hi n _ _ (clearBound hp z) hr h0
    · exact certSound hf hc hi n _ _ hp (setBound hr z) h1

/-- No four-point family is a counterexample. In fact only induced four-cycles
and the interval test for the whole ground set are needed in this size. -/
theorem fourPointMinimality (f : Fam) (hf : Helly f)
    (hc : ChordalNecessary f) (hi : GroundIntervals f) :
    ∃ g : Graph, supportOK g f :=
  certSound hf hc hi 15 _ _ (topBound f) (bottomBound f) covers

#print axioms fourPointMinimality

/-- A common linear layout for any two prescribed subsets of an arbitrary
finite ground set.  The layout has blocks A\B, A∩B, B\A, and the complement.
The two displayed filters are the consecutive middle blocks of their
respective decompositions. -/
theorem atMostTwoIntervals {α : Type} (vs : List α) (A B : α → Bool) :
    ∃ (p lA rA lB rB : List α), p.Perm vs ∧
      p = lA ++ p.filter A ++ rA ∧ p = lB ++ p.filter B ++ rB := by
  let x := vs.filter A
  let y := vs.filter (fun v => ! A v)
  let a := x.filter (fun v => ! B v)
  let b := x.filter B
  let c := y.filter B
  let d := y.filter (fun v => ! B v)
  let p := a ++ b ++ c ++ d
  have px : (a ++ b).Perm x := by
    exact List.perm_append_comm.trans (List.filter_append_perm B x)
  have py : (c ++ d).Perm y := List.filter_append_perm B y
  have mp : p.Perm vs := by
    unfold p
    rw [List.append_assoc (a ++ b) c d]
    exact (px.append py).trans (List.filter_append_perm A vs)
  have ha : a.filter A = a := by
    dsimp only [a, x]
    simp only [List.filter_filter]
    congr 1
    funext v
    cases A v <;> cases B v <;> rfl
  have hb : b.filter A = b := by
    dsimp only [b, x]
    simp only [List.filter_filter]
    congr 1
    funext v
    cases A v <;> cases B v <;> rfl
  have hc : c.filter A = [] := by
    dsimp only [c, y]
    simp only [List.filter_filter]
    have he : (fun v => A v && (B v && !A v)) = fun _ => false := by
      funext v; cases A v <;> cases B v <;> rfl
    rw [he]
    simp
  have hd : d.filter A = [] := by
    dsimp only [d, y]
    simp only [List.filter_filter]
    have he : (fun v => A v && (!B v && !A v)) = fun _ => false := by
      funext v; cases A v <;> cases B v <;> rfl
    rw [he]
    simp
  have ha' : a.filter B = [] := by
    dsimp only [a, x]
    simp only [List.filter_filter]
    have he : (fun v => B v && (!B v && A v)) = fun _ => false := by
      funext v; cases A v <;> cases B v <;> rfl
    rw [he]
    simp
  have hb' : b.filter B = b := by
    dsimp only [b, x]
    simp only [List.filter_filter]
    congr 1
    funext v
    cases A v <;> cases B v <;> rfl
  have hc' : c.filter B = c := by
    dsimp only [c, y]
    simp only [List.filter_filter]
    congr 1
    funext v
    cases A v <;> cases B v <;> rfl
  have hd' : d.filter B = [] := by
    dsimp only [d, y]
    simp only [List.filter_filter]
    have he : (fun v => B v && (!B v && !A v)) = fun _ => false := by
      funext v; cases A v <;> cases B v <;> rfl
    rw [he]
    simp
  have hA : p.filter A = a ++ b := by
    simp only [p, List.filter_append, ha, hb, hc, hd, List.append_nil]
  have hB : p.filter B = b ++ c := by
    simp only [p, List.filter_append, ha', hb', hc', hd', List.append_nil, List.nil_append]
  refine ⟨p, [], c ++ d, a, d, mp, ?_, ?_⟩
  · rw [hA]
    simp only [p, List.nil_append, List.append_assoc]
  · rw [hB]
    simp only [p, List.append_assoc]

#print axioms atMostTwoIntervals


def active (k : Fin 4) (v : Vertex) : Prop := v.val < k.val
instance (k : Fin 4) (v : Vertex) : Decidable (active k v) := by unfold active; infer_instance

def insideGround (k : Fin 4) (g : Graph) : Prop :=
  ∀ a b : Vertex, adj g a b = true → active k a ∧ active k b
instance (k : Fin 4) (g : Graph) : Decidable (insideGround k g) := by unfold insideGround; infer_instance

def activeConnected (k : Fin 4) (g : Graph) : Prop :=
  ∀ a b : Vertex, active k a → active k b →
    ∃ p ∈ orders.flatMap (fun p => (List.range 4).flatMap
      (fun start => (List.range 4).map (fun n => (p.drop start).take (n + 1)))),
    p.head? = some a ∧ p.getLast? = some b ∧ follows g p = true ∧
    p.all (fun v => decide (active k v)) = true
instance (k : Fin 4) (g : Graph) : Decidable (activeConnected k g) := by unfold activeConnected; infer_instance

def supportsSmall (k : Fin 4) (g : Graph) (f : Fam) : Prop :=
  insideGround k g ∧ activeConnected k g ∧ noCycle g ∧
  ∀ s : Edge, Has f s → ∃ p ∈ orders, simplePath g s (p.filter (inside s))
instance (k : Fin 4) (g : Graph) (f : Fam) : Decidable (supportsSmall k g f) := by
  unfold supportsSmall; infer_instance

def maxFamily (k : Fin 4) : Fam := BitVec.ofNat 15 (2^(2^k.val - 1) - 1)
def smallTrees (k : Fin 4) : List (Graph × Fam) :=
  if k = 3 then [(3,95), (9,111), (10,123)] else if k = 2 then [(1,7)]
  else if k = 1 then [(0,1)] else [(0,0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem smallTreesVerified : ∀ (k : Fin 4) (g) (_ : g ∈ smallTrees k),
    supportsSmall k g.1 g.2 := by
  decide +kernel

private theorem supportsSmallSub {k : Fin 4} {g : Graph} {p f : Fam}
    (hp : supportsSmall k g p) (hs : Sub f p) : supportsSmall k g f :=
  ⟨hp.1, hp.2.1, hp.2.2.1,
    fun s hm => hp.2.2.2 s ⟨hm.1, subTrans hm.2 hs⟩⟩

def smallCover (k : Fin 4) (f : Fam) : Prop :=
  Sub f (maxFamily k) →
    (∃ g ∈ smallTrees k, Sub f g.2) ∨ ∃ r ∈ hellyObs, Sub r.1 f
instance (k : Fin 4) (f : Fam) : Decidable (smallCover k f) := by
  unfold smallCover; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem smallVerified :
    ∀ (k : Fin 4) (f : Fin 128), smallCover k (BitVec.ofNat 15 f.val) := by
  decide +kernel

/-- A hypergraph on the first k points (k < 4) needs only Helly in this size.
The mask bound says precisely that all its nonempty hyperedges use those k points. -/
theorem fewerThanFour (k : Fin 4) (f : Fam) (h : Sub f (maxFamily k)) (hf : Helly f) :
    ∃ g : Graph, supportsSmall k g f := by
  have hc : ∀ k : Fin 4, (maxFamily k).toNat < 128 := by decide +kernel
  have hb : f.toNat < 128 := by
    have he := congrArg BitVec.toNat h
    rw [BitVec.toNat_and] at he
    rw [← he]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (hc k)
  let m : Fin 128 := ⟨f.toNat, hb⟩
  have he : BitVec.ofNat 15 m.val = f := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt f.isLt
  have hs := smallVerified k m
  rw [he] at hs
  rcases hs h with ⟨g, hg, hs⟩ | ⟨r, hr, hm⟩
  · exact ⟨g.1, supportsSmallSub (smallTreesVerified k g hg) hs⟩
  · obtain ⟨he', hw⟩ := hellyVerified r hr
    exact (rejectHelly hf (he' ▸ hm) hw).elim

#print axioms fewerThanFour

private theorem permFourComplete : ∀ (a b c d : Vertex),
    [a,b,c,d].Nodup → [a,b,c,d] ∈ orders := by decide +kernel
private theorem permThreePrefix : ∀ (a b c : Vertex),
    [a,b,c].Nodup → ∃ p ∈ orders, p.take 3 = [a,b,c] := by decide +kernel
private theorem noFiveDistinct : ∀ (a b c d e : Vertex),
    ¬ [a,b,c,d,e].Nodup := by decide +kernel

theorem allWholeOrders (p : List Vertex) (hl : p.length = 4) (hp : p.Nodup) : p ∈ orders := by
  rcases p with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,p⟩⟩⟩⟩⟩ <;>
    simp at hl
  · exact permFourComplete a b c d hp

theorem undirected (g : Graph) (a b : Vertex) : adj g a b = adj g b a := by
  have h : ∀ v : Vertex, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by decide +kernel
  rcases h a with rfl|rfl|rfl|rfl <;> rcases h b with rfl|rfl|rfl|rfl <;> rfl

theorem irreflexive (g : Graph) (a : Vertex) : adj g a a = false := by
  have h : ∀ v : Vertex, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by decide +kernel
  rcases h a with rfl|rfl|rfl|rfl <;> rfl

theorem finiteTreeAcyclic (g : Graph) (h : noCycle g)
    (p : List Vertex) (hp : p.Nodup) : cycle g p = false := by
  rcases p with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,p⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · obtain ⟨q, hq, he⟩ := permThreePrefix a b c hp
    rw [← he]; exact (h q hq).2
  · exact (h [a,b,c,d] (permFourComplete a b c d hp)).1
  · have hPrefix := List.Nodup.sublist (List.take_sublist 5 (a::b::c::d::e::p)) hp
    exact (noFiveDistinct a b c d e hPrefix).elim

def NoInducedFour (f : Fam) : Prop :=
  ∀ a b c d : Edge, Has f a → Has f b → Has f c → Has f d →
    [a,b,c,d].Nodup →
    meet a b = true → meet b c = true → meet c d = true → meet d a = true →
    meet a c = true ∨ meet b d = true

private theorem meetSelf : ∀ a : Edge, a ≠ 0 → meet a a = true := by decide +kernel
private theorem meetSymm : ∀ a b : Edge, meet a b = meet b a := by decide +kernel

theorem chordalFromNoInducedFour (f : Fam) (h : NoInducedFour f) :
    ChordalNecessary f := by
  intro a b c d ha hb hc hd ab bc cd da
  by_cases ac : meet a c = true
  · exact Or.inl ac
  by_cases bd : meet b d = true
  · exact Or.inr bd
  have n₁ : a ≠ b := by
    intro he; exact ac (he.symm ▸ bc)
  have n₂ : a ≠ c := by
    intro he; exact ac (he ▸ meetSelf a ha.1)
  have n₃ : a ≠ d := by
    intro he
    exact bd (he ▸ ((meetSymm b a).trans ab))
  have n₄ : b ≠ c := by
    intro he; exact ac (he ▸ ab)
  have n₅ : b ≠ d := by
    intro he; exact bd (he ▸ meetSelf b hb.1)
  have n₆ : c ≠ d := by
    intro he; exact bd (he ▸ bc)
  have hn : [a,b,c,d].Nodup := by
    simp [List.nodup_cons, n₁,n₂,n₃,n₄,n₅,n₆]
  exact h a b c d ha hb hc hd hn ab bc cd da

theorem fourPointSupportFromLocalConditions (f : Fam)
    (hf : Helly f) (hc : NoInducedFour f)
    (hi : Has f 15 → ∃ p : List Vertex, p.length = 4 ∧ p.Nodup ∧
      ∀ a b c : Vertex, ∀ s : Edge, Has f s →
        inside s a = true → inside s c = true →
        p.idxOf a ≤ p.idxOf b → p.idxOf b ≤ p.idxOf c → inside s b = true) :
    ∃ g : Graph, supportOK g f := by
  apply fourPointMinimality f hf (chordalFromNoInducedFour f hc)
  intro hw
  obtain ⟨p, hl, hn, h⟩ := hi hw
  exact ⟨p, allWholeOrders p hl hn, h⟩

#print axioms finiteTreeAcyclic
#print axioms fourPointSupportFromLocalConditions

end TreePathHypergraphs.FourPoint
