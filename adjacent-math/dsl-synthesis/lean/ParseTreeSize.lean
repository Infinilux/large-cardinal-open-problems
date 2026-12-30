import Std

namespace ParseTreeSize

/-- The fixed ranked alphabet of the construction. -/
inductive Term where
  | a | b
  | f (left right : Term)
  | pair (left right : Term)
  | t (body : Term)
  | l (body : Term)
  | r (body : Term)
  deriving DecidableEq, Repr

def comb : Nat → Term → Term
  | 0, _ => .a
  | n+1, u => .f u (comb n u)

def tag : Nat → Term → Term
  | 0, u => u
  | n+1, u => .t (tag n u)

def nodes : Term → Nat
  | .a | .b => 1
  | .f u v | .pair u v => 1 + nodes u + nodes v
  | .t u | .l u | .r u => 1 + nodes u

theorem nodes_comb (n : Nat) (u : Term) :
    nodes (comb n u) = 1 + n * (1 + nodes u) := by
  induction n with
  | zero => simp [comb, nodes]
  | succ n ih => simp [comb, nodes, ih, Nat.succ_mul]; omega

/-- An explicit finite grammar derivation stores its terminal tree and
number of nonterminal expansions, separately. -/
structure Parse where
  term : Term
  expansions : Nat
  deriving DecidableEq, Repr

def Parse.cost (p : Parse) (α β : Nat) := α * p.expansions + β * nodes p.term

def z : Parse := ⟨.a, 1⟩

def vlo : Parse := ⟨.b, 1⟩

def vhi (n : Nat) : Parse := ⟨comb n .a, 1+n⟩

/-- The two productions V → b | C_n(Z), with all Z leaves expanded. -/
inductive VDeriv (n : Nat) : Parse → Prop where
  | low : VDeriv n vlo
  | high : VDeriv n (vhi n)

/-- Every choice made at the side occurrences of V in C_m(V).
The end leaf is the terminal a, not a Z expansion. -/
inductive Sides (n : Nat) : Nat → Parse → Prop where
  | nil : Sides n 0 ⟨.a, 0⟩
  | cons {m : Nat} {v p : Parse} :
      VDeriv n v → Sides n m p →
        Sides n (m+1) ⟨.f v.term p.term, v.expansions + p.expansions⟩

/-- The sole P production incurs one additional expansion. -/
def PDeriv (n m : Nat) (p : Parse) : Prop :=
  ∃ q, Sides n m q ∧ p = ⟨q.term, q.expansions+1⟩

def sidesLow (m : Nat) : Parse := ⟨comb m .b, m⟩
def sidesHigh (n m : Nat) : Parse := ⟨comb m (comb n .a), m*(1+n)⟩
def plo (m : Nat) : Parse := ⟨comb m .b, m+1⟩
def phi (n m : Nat) : Parse := ⟨comb m (comb n .a), m*(1+n)+1⟩

theorem sidesLow_deriv (n m : Nat) : Sides n m (sidesLow m) := by
  induction m with
  | zero => exact .nil
  | succ m ih =>
    have h := Sides.cons (VDeriv.low (n := n)) ih
    simpa [sidesLow, vlo, comb, Nat.add_comm] using h

theorem sidesHigh_deriv (n m : Nat) : Sides n m (sidesHigh n m) := by
  induction m with
  | zero => simpa [sidesHigh, comb] using (Sides.nil (n := n))
  | succ m ih =>
    have h := Sides.cons (VDeriv.high (n := n)) ih
    simpa [sidesHigh, vhi, comb, Nat.succ_mul, Nat.add_comm] using h

theorem plo_deriv (n m : Nat) : PDeriv n m (plo m) :=
  ⟨sidesLow m, sidesLow_deriv n m, rfl⟩

theorem phi_deriv (n m : Nat) : PDeriv n m (phi n m) :=
  ⟨sidesHigh n m, sidesHigh_deriv n m, rfl⟩

/-- The semantic recognizers used in the paper. -/
def noB : Term → Bool
  | .b => false
  | .a => true
  | .f u v | .pair u v => noB u && noB v
  | .t u | .l u | .r u => noB u

def allLow : Term → Bool
  | .a => true
  | .f .b v => allLow v
  | _ => false

def nonemptyLow : Term → Bool
  | .f .b v => allLow v
  | _ => false

theorem noB_comb (n : Nat) (u : Term) (h : noB u = true) :
    noB (comb n u) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [comb, noB, h, ih]

theorem allLow_comb (m : Nat) : allLow (comb m .b) = true := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [comb, allLow] using ih

theorem v_high_unique {n : Nat} {p : Parse} (h : VDeriv n p) :
    noB p.term = true ↔ p = vhi n := by
  cases h with
  | low =>
    have hb : noB (vhi n).term = true := noB_comb n .a rfl
    constructor
    · simp [vlo, noB]
    · intro e; have := congrArg (fun p => noB p.term) e
      simp [vlo, noB, hb] at this
  | high => simp [vhi, noB_comb n .a rfl]

theorem v_low_unique {n : Nat} {p : Parse} (h : VDeriv n p) :
    p.term = .b ↔ p = vlo := by
  cases h with
  | low => simp [vlo]
  | high =>
    have hb : noB (vhi n).term = true := noB_comb n .a rfl
    constructor
    · intro e; rw [e] at hb; contradiction
    · intro e; exact congrArg Parse.term e

theorem sides_high_unique {n m : Nat} {p : Parse} (h : Sides n m p)
    (hb : noB p.term = true) : p = sidesHigh n m := by
  induction h with
  | nil => simp [sidesHigh, comb]
  | @cons m v p hv hp ih =>
    simp only [noB, Bool.and_eq_true] at hb
    have ev := (v_high_unique hv).mp hb.1
    have ep := ih hb.2
    subst v; subst p
    simp [vhi, sidesHigh, comb, Nat.succ_mul, Nat.add_comm]

theorem sides_low_unique {n m : Nat} {p : Parse} (h : Sides n m p)
    (hb : allLow p.term = true) : p = sidesLow m := by
  induction h with
  | nil => rfl
  | @cons m v p hv hp ih =>
    have h' : v.term = .b ∧ allLow p.term = true := by
      cases v with
      | mk u e => cases u <;> simp_all [allLow]
    have ev := (v_low_unique hv).mp h'.1
    have ep := ih h'.2
    subst v; subst p
    simp [vlo, sidesLow, comb, Nat.add_comm]

theorem p_high_unique {n m : Nat} {p : Parse} (h : PDeriv n m p) :
    noB p.term = true ↔ p = phi n m := by
  obtain ⟨q, hq, rfl⟩ := h
  constructor
  · intro hn
    rw [sides_high_unique hq hn]; rfl
  · intro e
    have he := congrArg Parse.term e
    change q.term = comb m (comb n .a) at he
    change noB q.term = true
    rw [he]
    exact noB_comb m _ (noB_comb n .a rfl)

theorem p_low_unique {n m : Nat} {p : Parse} (h : PDeriv n m p)
    (hm : 0 < m) : nonemptyLow p.term = true ↔ p = plo m := by
  obtain ⟨q, hq, rfl⟩ := h
  constructor
  · intro hb
    have ha : allLow q.term = true := by
      cases q with
      | mk u e =>
        cases u <;> simp_all [nonemptyLow]
        rename_i left right
        cases left <;> simp_all [allLow]

    rw [sides_low_unique hq ha]; rfl
  · intro e
    have he := congrArg Parse.term e
    change q.term = comb m .b at he
    change nonemptyLow q.term = true
    rw [he]
    cases m with
    | zero => omega
    | succ m => exact allLow_comb m

def b₀ (α β : Nat) := α + β
def k (α β : Nat) := α + 2*β

theorem cost_z (α β : Nat) : z.cost α β = b₀ α β := by
  simp [z, Parse.cost, nodes, b₀]

theorem cost_vlo (α β : Nat) : vlo.cost α β = b₀ α β := by
  simp [vlo, Parse.cost, nodes, b₀]

theorem cost_vhi (α β n : Nat) : (vhi n).cost α β = b₀ α β + k α β * n := by
  simp [vhi, Parse.cost, nodes_comb, nodes, b₀, k, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  omega

theorem cost_plo (α β m : Nat) : (plo m).cost α β = b₀ α β + k α β * m := by
  simp [plo, Parse.cost, nodes_comb, nodes, b₀, k, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  omega

theorem cost_phi (α β n m : Nat) :
    (phi n m).cost α β = b₀ α β + k α β * (m*(1+n)) := by
  simp [phi, Parse.cost, nodes_comb, nodes, b₀, k, Nat.mul_add, 
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_two]
  omega


/-- Body productions are fixed wrapper contexts around actual nonterminals. -/
inductive Body where
  | Z
  | V (n : Nat)
  | P (n m : Nat)
  | pair (left right : Body)

def pairParse (p q : Parse) : Parse :=
  ⟨.pair p.term q.term, p.expansions + q.expansions⟩

def Body.derives : Body → Parse → Prop
  | .Z, p => p = z
  | .V n, p => VDeriv n p
  | .P n m, p => PDeriv n m p
  | .pair u v, p => ∃ q r, u.derives q ∧ v.derives r ∧ p = pairParse q r

def Body.high : Body → Parse
  | .Z => z
  | .V n => vhi n
  | .P n m => phi n m
  | .pair u v => pairParse u.high v.high

theorem Body.high_derives (b : Body) : b.derives b.high := by
  induction b with
  | Z => rfl
  | V => exact .high
  | P n m => exact phi_deriv n m
  | pair u v hu hv => exact ⟨u.high, v.high, hu, hv, rfl⟩

theorem Body.high_noB (b : Body) : noB b.high.term = true := by
  induction b with
  | Z => rfl
  | V n => exact noB_comb n .a rfl
  | P n m => exact noB_comb m _ (noB_comb n .a rfl)
  | pair u v hu hv => simp [Body.high, pairParse, noB, hu, hv]

theorem Body.high_unique {b : Body} {p : Parse} (hp : b.derives p) :
    noB p.term = true ↔ p = b.high := by
  constructor
  · induction b generalizing p with
    | Z => exact fun _ => hp
    | V n => exact (v_high_unique hp).mp
    | P n m => exact (p_high_unique hp).mp
    | pair u v hu hv =>
      obtain ⟨q,r,hq,hr,rfl⟩ := hp
      intro hb
      simp only [pairParse, noB, Bool.and_eq_true] at hb
      rw [hu hq hb.1, hv hr hb.2]; rfl
  · rintro rfl; exact b.high_noB

/-- Only all-high bodies and the all-low P body are used in comparisons. -/
inductive Class where
  | high (body : Body)
  | lowP (n m : Nat)

def Class.body : Class → Body
  | .high b => b
  | .lowP n m => .P n m

def Class.accept : Class → Term → Bool
  | .high _, t => noB t
  | .lowP _ _, t => nonemptyLow t

def Class.witness : Class → Parse
  | .high b => b.high
  | .lowP _ m => plo m

def Class.valid : Class → Prop
  | .high _ => True
  | .lowP _ m => 0 < m

theorem Class.exact {c : Class} (hc : c.valid) (p : Parse) :
    c.body.derives p ∧ c.accept p.term = true ↔ p = c.witness := by
  cases c with
  | high b =>
    constructor
    · rintro ⟨hd, ha⟩; exact (Body.high_unique hd).mp ha
    · rintro rfl; exact ⟨b.high_derives, b.high_noB⟩
  | lowP n m =>
    constructor
    · rintro ⟨hd, ha⟩; exact (p_low_unique hd hc).mp ha
    · rintro rfl
      exact ⟨plo_deriv n m, (p_low_unique (plo_deriv n m) hc).mpr rfl⟩

def wrap (j : Nat) (left : Bool) (p : Parse) : Parse :=
  ⟨tag j (if left then .l p.term else .r p.term), p.expansions+1⟩

theorem nodes_tag (j : Nat) (p : Term) : nodes (tag j p) = j + nodes p := by
  induction j with
  | zero => simp [tag]
  | succ j ih => simp [tag, nodes, ih]; omega

theorem cost_wrap (α β j : Nat) (left : Bool) (p : Parse) :
    (wrap j left p).cost α β = p.cost α β + (α+(j+1)*β) := by
  cases left <;>
    simp [wrap, Parse.cost, nodes_tag, nodes, Nat.mul_add,
      Nat.mul_comm] <;> omega

/-- The tag recognizer removes exactly j t nodes, then tests the side. -/
def tagged (j : Nat) (left : Bool) (test : Term → Bool) : Term → Bool :=
  match j with
  | 0 => fun t => match t with
    | .l u => left && test u
    | .r u => !left && test u
    | _ => false
  | j+1 => fun t => match t with
    | .t u => tagged j left test u
    | _ => false

theorem tagged_wrap (i j : Nat) (s t : Bool) (f : Term → Bool) (p : Parse) :
    tagged i s f (wrap j t p).term = (decide (i=j) && (s == t) && f p.term) := by
  induction i generalizing j with
  | zero => cases j <;> cases s <;> cases t <;> simp [tagged, wrap, tag]
  | succ i ih =>
    cases j with
    | zero => cases t <;> simp [tagged, wrap, tag]
    | succ j => simpa [tagged, wrap, tag] using ih j

structure Comparison where
  left : Class
  right : Class

def Comparison.valid (c : Comparison) := c.left.valid ∧ c.right.valid

def Comparison.side (c : Comparison) (s : Bool) := if s then c.left else c.right

/-- S has the two productions for each indexed comparison, sharing all
the body nonterminals. This is a finite acyclic derivation relation. -/
def startDerives (cs : List Comparison) (p : Parse) : Prop :=
  ∃ (i : Fin cs.length) (s : Bool) (q : Parse),
    ((cs.get i).side s).body.derives q ∧ p = wrap i.val s q

def test (cs : List Comparison) (i : Fin cs.length) (s : Bool) :=
  tagged i.val s ((cs.get i).side s).accept

def train (cs : List Comparison) (i : Fin cs.length) (p : Term) :=
  test cs i true p || test cs i false p

theorem exact_test (cs : List Comparison) (i : Fin cs.length) (s : Bool)
    (h : (cs.get i).valid) (p : Parse) :
    startDerives cs p ∧ test cs i s p.term = true ↔
      p = wrap i.val s ((cs.get i).side s).witness := by
  have hc : ((cs.get i).side s).valid := by
    cases s
    · exact h.2
    · exact h.1
  constructor
  · rintro ⟨⟨j,t,q,hq,rfl⟩,ht⟩
    simp only [test, tagged_wrap, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    have e : i = j := Fin.ext ht.1.1
    subst j
    have et := ht.1.2
    subst t
    rw [(Class.exact hc q).mp ⟨hq,ht.2⟩]
  · rintro rfl
    obtain ⟨hd,ht⟩ := (Class.exact hc _).mpr rfl
    exact ⟨⟨i,s,_,hd,rfl⟩, by simpa only [test, tagged_wrap, decide_true, beq_self_eq_true, Bool.true_and] using ht⟩

/-- The source's minimum-complexity learning condition, with ties allowed. -/
def solved (α β : Nat) (cs : List Comparison) (i : Fin cs.length) (s : Bool) : Prop :=
  ∃ p, startDerives cs p ∧ train cs i p.term = true ∧ test cs i s p.term = true ∧
    ∀ q, startDerives cs q → train cs i q.term = true →
      test cs i s q.term = false → p.cost α β ≤ q.cost α β

theorem solved_iff (α β : Nat) (cs : List Comparison) (i : Fin cs.length) (s : Bool)
    (h : (cs.get i).valid) :
    solved α β cs i s ↔
      ((cs.get i).side s).witness.cost α β ≤ ((cs.get i).side (!s)).witness.cost α β := by
  let p := wrap i.val s ((cs.get i).side s).witness
  let q := wrap i.val (!s) ((cs.get i).side (!s)).witness
  obtain ⟨dp,tp⟩ := (exact_test cs i s h p).mpr rfl
  obtain ⟨dq,tq⟩ := (exact_test cs i (!s) h q).mpr rfl
  have hp : train cs i p.term = true := by cases s <;> simp_all [train]
  have hq : train cs i q.term = true := by cases s <;> simp_all [train]
  have hn : test cs i s q.term = false := by
    cases s <;> simp [q,test,tagged_wrap]
  constructor
  · rintro ⟨u,du,_,tu,hu⟩
    have e := (exact_test cs i s h u).mp ⟨du,tu⟩
    change u = p at e
    subst u
    have hc := hu q dq hq hn
    simp only [p,q,cost_wrap] at hc
    omega
  · intro hc
    refine ⟨p,dp,hp,tp,?_⟩
    intro u du tu nu
    have te : test cs i (!s) u.term = true := by
      cases s <;> simp_all [train]
    have e := (exact_test cs i (!s) h u).mp ⟨du,te⟩
    change u = q at e
    subst u
    simp only [p,q,cost_wrap]
    omega

theorem both_solved_iff (α β : Nat) (cs : List Comparison) (i : Fin cs.length)
    (h : (cs.get i).valid) :
    solved α β cs i true ∧ solved α β cs i false ↔
      (cs.get i).left.witness.cost α β = (cs.get i).right.witness.cost α β := by
  rw [solved_iff α β cs i true h, solved_iff α β cs i false h]
  simp [Comparison.side, Nat.le_antisymm_iff]


theorem cost_pair (α β : Nat) (p q : Parse) :
    (pairParse p q).cost α β = β + p.cost α β + q.cost α β := by
  simp [pairParse, Parse.cost, nodes, Nat.mul_add]
  omega

theorem k_pos {α β : Nat} (hα : 0 < α) : 0 < k α β := by
  simp [k]; omega

def eqCmp (x y : Nat) : Comparison := ⟨.high (.V x), .high (.V y)⟩
def addCmp (x y z : Nat) : Comparison :=
  ⟨.high (.pair (.V x) (.V y)), .high (.pair (.V z) .Z)⟩
def mulCmp1 (x y m : Nat) : Comparison := ⟨.lowP y m, .high (.V x)⟩
def mulCmp2 (x y z m : Nat) : Comparison :=
  ⟨.high (.pair (.P y m) .Z), .high (.pair (.V x) (.V z))⟩

def equalCost (α β : Nat) (c : Comparison) :=
  c.left.witness.cost α β = c.right.witness.cost α β

theorem eqCmp_iff {α β : Nat} (ha : 0 < α) (x y : Nat) :
    equalCost α β (eqCmp x y) ↔ x = y := by
  change (vhi x).cost α β = (vhi y).cost α β ↔ _
  rw [cost_vhi, cost_vhi]
  exact ⟨fun h => Nat.mul_left_cancel (k_pos ha) (Nat.add_left_cancel h),
    fun h => by rw [h]⟩

theorem addCmp_iff {α β : Nat} (ha : 0 < α) (x y z' : Nat) :
    equalCost α β (addCmp x y z') ↔ x+y=z' := by
  change (pairParse (vhi x) (vhi y)).cost α β =
    (pairParse (vhi z') z).cost α β ↔ _
  simp only [cost_pair, cost_vhi, cost_z]
  constructor
  · intro h
    apply Nat.mul_left_cancel (k_pos (β := β) ha)
    rw [Nat.mul_add]; omega
  · intro h
    subst z'
    rw [Nat.mul_add]; omega

theorem mulCmp1_iff {α β : Nat} (ha : 0 < α) (x y m : Nat) :
    equalCost α β (mulCmp1 x y m) ↔ m=x := by
  change (plo m).cost α β = (vhi x).cost α β ↔ _
  rw [cost_plo, cost_vhi]
  exact ⟨fun h => Nat.mul_left_cancel (k_pos ha) (Nat.add_left_cancel h),
    fun h => by rw [h]⟩

theorem mulCmp2_iff {α β : Nat} (ha : 0 < α) (x y z' m : Nat) :
    equalCost α β (mulCmp2 x y z' m) ↔ m*(1+y)=x+z' := by
  change (pairParse (phi y m) z).cost α β =
    (pairParse (vhi x) (vhi z')).cost α β ↔ _
  simp only [cost_pair, cost_phi, cost_vhi, cost_z]
  constructor
  · intro h
    apply Nat.mul_left_cancel (k_pos (β := β) ha)
    rw [Nat.mul_add (k α β) x z']; omega
  · intro h
    rw [h, Nat.mul_add]; omega

theorem mulCmp_iff {α β : Nat} (ha : 0 < α) (x y z' m : Nat) :
    equalCost α β (mulCmp1 x y m) ∧ equalCost α β (mulCmp2 x y z' m)
      ↔ m=x ∧ x*y=z' := by
  rw [mulCmp1_iff ha, mulCmp2_iff ha]
  constructor
  · rintro ⟨rfl,h⟩; rw [Nat.mul_add, Nat.mul_one] at h; exact ⟨rfl, by omega⟩
  · rintro ⟨rfl,h⟩; simp [Nat.mul_add,h]

/-- Arithmetic circuit equations, with arbitrary finite variable set.
Each multiplication receives its own independent meta-chosen length. -/
inductive Equation (v : Nat) where
  | eq (x y : Fin v)
  | const (x : Fin v) (c : Nat)
  | add (x y z : Fin v)
  | mul (x y z : Fin v)

def Equation.holds {v : Nat} (a : Fin v → Nat) : Equation v → Prop
  | .eq x y => a x = a y
  | .const x c => a x = c
  | .add x y z => a x + a y = a z
  | .mul x y z => a x * a y = a z

def Equation.comparisons {v : Nat} (a : Fin v → Nat) (m : Nat) :
    Equation v → List Comparison
  | .eq x y => [eqCmp (a x) (a y)]
  | .const x c => [eqCmp (a x) c]
  | .add x y z => [addCmp (a x) (a y) (a z)]
  | .mul x y z => [mulCmp1 (a x) (a y) m, mulCmp2 (a x) (a y) (a z) m]

theorem Equation.comparisons_valid {v : Nat} (a : Fin v → Nat) {m : Nat}
    (hm : 0 < m) (e : Equation v) :
    ∀ c ∈ e.comparisons a m, c.valid := by
  cases e <;> simp_all [Equation.comparisons, eqCmp, addCmp,
    mulCmp1, mulCmp2, Comparison.valid, Class.valid]

theorem Equation.comparisons_sound {v : Nat} (a : Fin v → Nat) (m : Nat)
    (e : Equation v) {α β : Nat} (ha : 0 < α) :
    (∀ c ∈ e.comparisons a m, equalCost α β c) → e.holds a := by
  cases e <;> simp [Equation.comparisons, Equation.holds,
    eqCmp_iff ha, addCmp_iff ha, mulCmp_iff ha]

def Equation.aux {v : Nat} (a : Fin v → Nat) : Equation v → Nat
  | .mul x _ _ => a x
  | _ => 1

theorem Equation.aux_pos {v : Nat} {a : Fin v → Nat} (ha : ∀ x, 0 < a x)
    (e : Equation v) : 0 < e.aux a := by
  cases e <;> simp [Equation.aux, ha]

theorem Equation.comparisons_complete {v : Nat} (a : Fin v → Nat)
    (e : Equation v) {α β : Nat} (ha : 0 < α) (he : e.holds a) :
    ∀ c ∈ e.comparisons a (e.aux a), equalCost α β c := by
  cases e <;> simp_all [Equation.comparisons, Equation.holds, Equation.aux,
    eqCmp_iff ha, addCmp_iff ha, mulCmp_iff ha]

/-- One grammar with independent auxiliary lengths for each listed equation. -/
def grammarComparisons {v : Nat} (es : List (Equation v))
    (a : Fin v → Nat) (m : Fin es.length → Nat) : List Comparison :=
  (List.ofFn fun i => (es.get i).comparisons a (m i)).flatten

theorem mem_grammarComparisons {v : Nat} (es : List (Equation v))
    (a : Fin v → Nat) (m : Fin es.length → Nat) (c : Comparison) :
    c ∈ grammarComparisons es a m ↔
      ∃ i : Fin es.length, c ∈ (es.get i).comparisons a (m i) := by
  simp only [grammarComparisons, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨l, ⟨i,rfl⟩,hl⟩; exact ⟨i,hl⟩
  · rintro ⟨i,hi⟩; exact ⟨_,⟨i,rfl⟩,hi⟩

def positiveSatisfiable {v : Nat} (es : List (Equation v)) : Prop :=
  ∃ a : Fin v → Nat, (∀ x, 0 < a x) ∧ ∀ e ∈ es, e.holds a

def synthSatisfiable {v : Nat} (α β : Nat) (es : List (Equation v)) : Prop :=
  ∃ (a : Fin v → Nat) (m : Fin es.length → Nat),
    (∀ x, 0 < a x) ∧ (∀ i, 0 < m i) ∧
    let cs := grammarComparisons es a m
    ∀ (i : Fin cs.length) (s : Bool), solved α β cs i s

/-- Exact reduction of positive arithmetic circuit satisfiability to
parse-tree-size learning on the specified finite acyclic DSL family. -/
theorem synthesis_iff_arithmetic {v : Nat} {α β : Nat} (ha : 0 < α)
    (es : List (Equation v)) :
    synthSatisfiable α β es ↔ positiveSatisfiable es := by
  constructor
  · rintro ⟨a,m,ap,mp,hs⟩
    refine ⟨a,ap,?_⟩
    intro e he
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp he
    apply Equation.comparisons_sound a (m j) _ ha
    intro c hc
    have hm := (mem_grammarComparisons es a m c).mpr ⟨j,hc⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
    apply (both_solved_iff α β _ i (Equation.comparisons_valid a (mp j) _ _ hc)).mp
    exact ⟨hs i true, hs i false⟩
  · rintro ⟨a,ap,hs⟩
    let m := fun i : Fin es.length => (es.get i).aux a
    refine ⟨a,m,ap,fun i => Equation.aux_pos ap _, ?_⟩
    dsimp only
    intro i s
    have hm := List.get_mem (grammarComparisons es a m) i
    obtain ⟨j,hj⟩ := (mem_grammarComparisons es a m _).mp hm
    have hv := Equation.comparisons_valid a (Equation.aux_pos ap (es.get j)) _ _ hj
    have he := Equation.comparisons_complete a (es.get j) (β := β) ha (hs _ (List.get_mem es j)) _ hj
    have hh := (both_solved_iff α β _ i hv).mpr he
    cases s
    · exact hh.2
    · exact hh.1

end ParseTreeSize
