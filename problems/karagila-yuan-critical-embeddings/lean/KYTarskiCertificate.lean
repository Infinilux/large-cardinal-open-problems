import KYGroundOrbitReplacement

/-! A single pure membership Tarski certificate for satisfaction on
coded set structures. The certificate checks *all* supplied formula
nodes and environments at once, not a bound on formula complexity. -/

namespace KYGroundModel.TarskiCertificate

open GroundDischarge GroundHS GroundOrbit KaragilaYuan.InternalLos
open scoped Classical
universe u w

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def tripleAt {n : ℕ} (r a b c : Fin n) : Formula n :=
  .ex (.and (pairAt 0 b.succ c.succ) (pairMemAt r.succ a.succ 0))

include M in
theorem realize_tripleAt {n : ℕ} (r a b c : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (tripleAt r a b c) ρ ↔
      ZFSet.pair (ρ a).val (ZFSet.pair (ρ b).val (ρ c).val) ∈ (ρ r).val := by
  simp only [tripleAt,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
  change (∃ x : GroundType C, x.val = ZFSet.pair (ρ b).val (ρ c).val ∧
    ZFSet.pair (ρ a).val x.val ∈ (ρ r).val) ↔ _
  exact ⟨fun ⟨x,hx,hm⟩ => hx ▸ hm,fun h =>
    ⟨⟨_,rawPair_ground C M (ρ b).property (ρ c).property⟩,rfl,h⟩⟩

/- Parameter slots are domain, environments, lookup, push, marked, eq,
mem, neg, conj and exists. Each node/parameter table uses literal
Kuratowski pairs, nesting pairs on the right for three entries. -/
def atomRule (m : Bool) : Formula 10 :=
  Axioms.all (Axioms.all (Axioms.all (Axioms.all
    (Axioms.imp (.and (tripleAt (if m then 10 else 9) 3 2 1) (.mem 0 5))
      (Axioms.equiv (pairMemAt 8 3 0) (.ex (.ex
        (.and (tripleAt 8 2 4 1) (.and (tripleAt 8 2 3 0)
          (if m then .mem 1 0 else .eq 1 0))))))))))

def notRule : Formula 10 :=
  Axioms.all (Axioms.all (Axioms.all
    (Axioms.imp (.and (pairMemAt 10 2 1) (.mem 0 4))
      (Axioms.equiv (pairMemAt 7 2 0) (.not (pairMemAt 7 1 0))))))

def andRule : Formula 10 :=
  Axioms.all (Axioms.all (Axioms.all (Axioms.all
    (Axioms.imp (.and (tripleAt 12 3 2 1) (.mem 0 5))
      (Axioms.equiv (pairMemAt 8 3 0)
        (.and (pairMemAt 8 2 0) (pairMemAt 8 1 0)))))))

def exRule : Formula 10 :=
  Axioms.all (Axioms.all (Axioms.all
    (Axioms.imp (.and (pairMemAt 12 2 1) (.mem 0 4))
      (Axioms.equiv (pairMemAt 7 2 0) (.ex (.ex
        (.and (.mem 1 5) (.and (.mem 0 6) (.and (tripleAt 8 2 1 0) (pairMemAt 9 3 0))))))))))

/-- Uniform pure formula for the Tarski recurrence on the supplied
syntax and assignment tables. -/
def tarski : Formula 10 :=
  .and (atomRule false) (.and (atomRule true) (.and notRule (.and andRule exRule)))

def Pair (F a b : GroundType C) : Prop := ZFSet.pair a.val b.val∈F.val

def Triple (F a b c : GroundType C) : Prop :=
  ZFSet.pair a.val (ZFSet.pair b.val c.val)∈F.val

structure Rules (S : Fin 10 → GroundType C) : Prop where
  eqRule : ∀ f i j r : GroundType C, Triple C (S 5) f i j → r.val∈(S 1).val →
    (Pair C (S 4) f r ↔ ∃ a b : GroundType C,
      Triple C (S 2) r i a ∧ Triple C (S 2) r j b ∧ a=b)
  memRule : ∀ f i j r : GroundType C, Triple C (S 6) f i j → r.val∈(S 1).val →
    (Pair C (S 4) f r ↔ ∃ a b : GroundType C,
      Triple C (S 2) r i a ∧ Triple C (S 2) r j b ∧ a.val∈b.val)
  notRule : ∀ f a r : GroundType C, Pair C (S 7) f a → r.val∈(S 1).val →
    (Pair C (S 4) f r ↔ ¬ Pair C (S 4) a r)
  andRule : ∀ f a b r : GroundType C, Triple C (S 8) f a b → r.val∈(S 1).val →
    (Pair C (S 4) f r ↔ Pair C (S 4) a r ∧ Pair C (S 4) b r)
  exRule : ∀ f a r : GroundType C, Pair C (S 9) f a → r.val∈(S 1).val →
    (Pair C (S 4) f r ↔ ∃ x t : GroundType C, x.val∈(S 0).val ∧ t.val∈(S 1).val ∧
      Triple C (S 3) r x t ∧ Pair C (S 4) a t)

include M in
/-- Exact semantics of the one formula: these are the full Tarski
equations under the actual membership interpretation of the ground. -/
theorem realize_tarski (S : Fin 10 → GroundType C) :
    realize GroundMem tarski S ↔ Rules C S := by
  simp only [tarski,atomRule,notRule,andRule,exRule,ite_true,ite_false,Bool.false_eq_true,
    realize,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,
    realize_tripleAt C M,realize_pairMemAt C M]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨fun f i j r h hr => h₁ f i j r ⟨h,hr⟩,
      fun f i j r h hr => h₂ f i j r ⟨h,hr⟩,
      fun f a r h hr => h₃ f a r ⟨h,hr⟩,
      fun f a b r h hr => h₄ f a b r ⟨h,hr⟩,
      fun f a r h hr => h₅ f a r ⟨h,hr⟩⟩
  · intro h
    exact ⟨fun f i j r h' => h.eqRule f i j r h'.1 h'.2,
      fun f i j r h' => h.memRule f i j r h'.1 h'.2,
      fun f a r h' => h.notRule f a r h'.1 h'.2,
      fun f a b r h' => h.andRule f a b r h'.1 h'.2,
      fun f a r h' => h.exRule f a r h'.1 h'.2⟩


/-- Formula syntax without arity annotations; indices are de Bruijn
natural numbers. Every standard finite-arity formula is included. -/
inductive Expr where
  | eq : ℕ → ℕ → Expr
  | mem : ℕ → ℕ → Expr
  | neg : Expr → Expr
  | conj : Expr → Expr → Expr
  | ex : Expr → Expr

def Expr.ofFormula {n : ℕ} : Formula n → Expr
  | .eq i j => .eq i.val j.val
  | .mem i j => .mem i.val j.val
  | .not p => .neg (ofFormula p)
  | .and p q => .conj (ofFormula p) (ofFormula q)
  | .ex p => .ex (ofFormula p)

abbrev D (S : Fin 10 → GroundType C) := {x : GroundType C // x.val∈(S 0).val}
abbrev E (S : Fin 10 → GroundType C) := {x : GroundType C // x.val∈(S 1).val}

def DomainMem {C : CodedGround P} {S : Fin 10 → GroundType C} (x y : D C S) : Prop := x.val.val∈y.val.val

/-- Exact data of the syntax declarations and elementary assignment
operations, without any field for truth or elementarity. -/
structure Coding (S : Fin 10 → GroundType C) where
  node : Expr → GroundType C
  numeral : ℕ → GroundType C
  get : E C S → ℕ → D C S
  push : D C S → E C S → E C S
  get_zero : ∀ a r, get (push a r) 0 = a
  get_succ : ∀ a r n, get (push a r) (n+1) = get r n
  lookup : ∀ r i a, Triple C (S 2) r.val (numeral i) a ↔ a = (get r i).val
  extend : ∀ r x t, Triple C (S 3) r.val x.val t.val ↔ t = push x r
  eqDecl : ∀ i j, Triple C (S 5) (node (.eq i j)) (numeral i) (numeral j)
  memDecl : ∀ i j, Triple C (S 6) (node (.mem i j)) (numeral i) (numeral j)
  notDecl : ∀ a, Pair C (S 7) (node (.neg a)) (node a)
  andDecl : ∀ a b, Triple C (S 8) (node (.conj a b)) (node a) (node b)
  exDecl : ∀ a, Pair C (S 9) (node (.ex a)) (node a)

variable {C}

def sat {S : Fin 10 → GroundType C} (A : Coding C S) : Expr → E C S → Prop
  | .eq i j, r => A.get r i = A.get r j
  | .mem i j, r => DomainMem (A.get r i) (A.get r j)
  | .neg φ, r => ¬ sat A φ r
  | .conj φ ψ, r => sat A φ r ∧ sat A ψ r
  | .ex φ, r => ∃ a : D C S, sat A φ (A.push a r)

/-- Every marked syntax node has the actual first-order truth value, on
a set-sized structure, for all its environments, and at every depth. -/
theorem marked_iff_sat {S : Fin 10 → GroundType C} (A : Coding C S) (R : Rules C S)
    (φ : Expr) (r : E C S) :
    Pair C (S 4) (A.node φ) r.val ↔ sat A φ r := by
  induction φ generalizing r with
  | eq i j =>
    rw [R.eqRule _ _ _ _ (A.eqDecl i j) r.property]
    simp only [A.lookup,sat]
    refine ⟨?_,?_⟩
    · rintro ⟨a,b,rfl,rfl,h⟩
      exact Subtype.ext h
    · intro h
      exact ⟨_,_,rfl,rfl,congrArg Subtype.val h⟩
  | mem i j =>
    rw [R.memRule _ _ _ _ (A.memDecl i j) r.property]
    simp only [A.lookup,sat]
    refine ⟨?_,?_⟩
    · rintro ⟨a,b,rfl,rfl,h⟩
      exact h
    · intro h
      exact ⟨_,_,rfl,rfl,h⟩
  | neg φ ih =>
    exact (R.notRule _ _ _ (A.notDecl φ) r.property).trans (not_congr (ih r))
  | conj φ ψ ih₁ ih₂ =>
    exact (R.andRule _ _ _ _ (A.andDecl φ ψ) r.property).trans ((ih₁ r).and (ih₂ r))
  | ex φ ih =>
    rw [R.exRule _ _ _ (A.exDecl φ) r.property]
    constructor
    · rintro ⟨x,t,hx,ht,he,hmark⟩
      let x' : D C S := ⟨x,hx⟩
      let t' : E C S := ⟨t,ht⟩
      have h' := (A.extend r x' t').mp he
      exact ⟨x',h' ▸ (ih t').mp hmark⟩
    · rintro ⟨x,hx⟩
      let t := A.push x r
      exact ⟨x.val,t.val,x.property,t.property,(A.extend r x t).mpr rfl,(ih t).mpr hx⟩

/-- The unannotated syntax has the exact ordinary finite-arity semantics
on the finite tuple of values read from an assignment. -/
theorem sat_ofFormula {S : Fin 10 → GroundType C} (A : Coding C S)
    {n} (φ : Formula n) (r : E C S) :
    sat A (Expr.ofFormula φ) r ↔ realize DomainMem φ (fun i => A.get r i.val) := by
  induction φ generalizing r with
  | eq i j => exact Iff.rfl
  | mem i j => exact Iff.rfl
  | not φ ih => exact not_congr (ih r)
  | and φ ψ ih₁ ih₂ => exact (ih₁ r).and (ih₂ r)
  | @ex k φ ih =>
    change (∃ x, sat A (Expr.ofFormula φ) (A.push x r)) ↔
      ∃ x, realize DomainMem φ (KaragilaYuan.InternalLos.extend x (fun i => A.get r i.val))
    apply exists_congr
    intro x
    rw [ih]
    have h : (fun i : Fin (k+1) => A.get (A.push x r) i.val) =
        KaragilaYuan.InternalLos.extend x (fun i => A.get r i.val) := by
      funext i
      refine Fin.cases (A.get_zero x r) (fun j => ?_) i
      exact A.get_succ x r j.val
    rw [h]

/-- The single certificate specializes to the full language: there is no
complexity cutoff and no bound on the arity n. -/
theorem marked_iff_realize {S : Fin 10 → GroundType C} (A : Coding C S)
    (R : Rules C S) {n} (φ : Formula n) (r : E C S) :
    Pair C (S 4) (A.node (Expr.ofFormula φ)) r.val ↔
      realize DomainMem φ (fun i => A.get r i.val) :=
  (marked_iff_sat A R _ r).trans (sat_ofFormula A φ r)

/-- Compare *every* syntax node on pairs of matched environments. Slots
are the two truth tables and the literal environment graph. -/
def compare : Formula 3 :=
  Axioms.all (Axioms.all (Axioms.all (Axioms.imp (pairMemAt 5 1 0)
    (Axioms.equiv (pairMemAt 3 2 1) (pairMemAt 4 2 0)))))

include M in
theorem realize_compare (truthA truthB corr : GroundType C) :
    realize GroundMem compare ![truthA,truthB,corr] ↔
      ∀ f r s : GroundType C, Pair C corr r s →
        (Pair C truthA f r ↔ Pair C truthB f s) := by
  simp only [compare,Pair,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,
    realize_pairMemAt C M]
  rfl

include M in
/-- A checked pair of Tarski tables and a single matching condition imply
full first-order elementarity of the indicated map of set domains. All
finite parameter tuples, not just empty environments, are tested. -/
theorem elementary_of_checked_compare {S T : Fin 10 → GroundType C}
    (A : Coding C S) (B : Coding C T) (hS : Rules C S) (hT : Rules C T)
    (same : ∀ φ, A.node φ=B.node φ)
    (e : D C S → D C T) (corr : GroundType C)
    (comp : realize GroundMem compare ![S 4,T 4,corr])
    (cover : ∀ {n} (ρ : Fin n → D C S), ∃ r : E C S, ∃ t : E C T,
      Pair C corr r.val t.val ∧
      (∀ i, A.get r i.val=ρ i) ∧ (∀ i, B.get t i.val=e (ρ i))) :
    ∀ {n} (φ : Formula n) (ρ : Fin n → D C S),
      realize DomainMem φ ρ ↔ realize DomainMem φ (e ∘ ρ) := by
  intro n φ ρ
  obtain ⟨r,t,hc,hr,ht⟩ := cover ρ
  have ha := marked_iff_realize A hS φ r
  have hb := marked_iff_realize B hT φ t
  have he := ((realize_compare M _ _ _).mp comp) (A.node (Expr.ofFormula φ)) r.val t.val hc
  rw [← same (Expr.ofFormula φ)] at hb
  rw [funext hr] at ha
  rw [show (fun i : Fin n => B.get t i.val) = e ∘ ρ from funext ht] at hb
  exact ha.symm.trans (he.trans hb)


/-- A sufficient finite arity for an unannotated syntax tree. Taking the
same bound at an existential node (rather than subtracting one) keeps
the construction simple and still covers every node. -/
def Expr.bound : Expr → ℕ
  | .eq i j | .mem i j => max (i+1) (j+1)
  | .neg a | .ex a => a.bound
  | .conj a b => max a.bound b.bound

def Expr.annotate : (a : Expr) → {n : ℕ} → a.bound ≤ n → Formula n
  | .eq i j, _, h =>
    .eq ⟨i,(Nat.le_max_left _ _).trans h⟩ ⟨j,(Nat.le_max_right _ _).trans h⟩
  | .mem i j, _, h =>
    .mem ⟨i,(Nat.le_max_left _ _).trans h⟩ ⟨j,(Nat.le_max_right _ _).trans h⟩
  | .neg a, _, h => .not (a.annotate h)
  | .conj a b, _, h => .and (a.annotate ((Nat.le_max_left _ _).trans h))
    (b.annotate ((Nat.le_max_right _ _).trans h))
  | .ex a, _, h => .ex (a.annotate (h.trans (Nat.le_succ _)))

theorem Expr.ofFormula_annotate (a : Expr) {n : ℕ} (h : a.bound ≤ n) :
    ofFormula (a.annotate h) = a := by
  induction a generalizing n with
  | eq => rfl
  | mem => rfl
  | neg a ih => exact congrArg Expr.neg (ih (n:=n) h)
  | conj a b ih₁ ih₂ => simp only [annotate,ofFormula,ih₁,ih₂]
  | ex a ih => exact congrArg Expr.ex (ih (n:=n+1) (h.trans (Nat.le_succ _)))

include M in
/-- The comparison is also necessary for full elementarity when the
marked rows are normalized to genuine syntax nodes and the matched
assignments evaluate variables pointwise. Thus the test is not
stronger than elementarity due to unknown rows. -/
theorem checked_compare_of_elementary {S T : Fin 10 → GroundType C}
    (A : Coding C S) (B : Coding C T) (hS : Rules C S) (hT : Rules C T)
    (same : ∀ φ, A.node φ=B.node φ)
    (e : D C S → D C T) (corr : GroundType C)
    (normalA : ∀ f r, Pair C (S 4) f r → ∃ φ, A.node φ=f)
    (normalB : ∀ f r, Pair C (T 4) f r → ∃ φ, B.node φ=f)
    (matched : ∀ r t, Pair C corr r t →
      ∃ r' : E C S, ∃ t' : E C T, r'.val=r ∧ t'.val=t ∧
        ∀ i, B.get t' i=e (A.get r' i))
    (elem : ∀ {n} (φ : Formula n) (ρ : Fin n → D C S),
      realize DomainMem φ ρ ↔ realize DomainMem φ (e ∘ ρ)) :
    realize GroundMem compare ![S 4,T 4,corr] := by
  apply (realize_compare M _ _ _).mpr
  intro f r t h
  obtain ⟨r',t',rfl,rfl,hget⟩ := matched r t h
  have step (φ : Expr) :
      Pair C (S 4) (A.node φ) r'.val ↔ Pair C (T 4) (B.node φ) t'.val := by
    let ψ := φ.annotate (n:=φ.bound) le_rfl
    have he : Expr.ofFormula ψ = φ := φ.ofFormula_annotate _
    have ha := marked_iff_realize A hS ψ r'
    have hb := marked_iff_realize B hT ψ t'
    rw [he] at ha hb
    rw [show (fun i : Fin φ.bound => B.get t' i.val) =
      e ∘ (fun i : Fin φ.bound => A.get r' i.val) from funext (fun i => hget i.val)] at hb
    exact ha.trans ((elem ψ _).trans hb.symm)
  constructor
  · intro h
    obtain ⟨φ,rfl⟩ := normalA _ _ h
    rw [same]
    exact (step φ).mp h
  · intro h
    obtain ⟨φ,rfl⟩ := normalB _ _ h
    rw [← same]
    exact (step φ).mpr h



/-- To cover every finite parameter tuple of the source, it suffices to
have one matched pair of environments and preserve matching when
prepending one value and its image. No closure under externally given
infinite parameter sequences is used. -/
theorem covers_finite_tuples {S T : Fin 10 → GroundType C}
    (A : Coding C S) (B : Coding C T) (e : D C S → D C T) (corr : GroundType C)
    (initial : ∃ r : E C S, ∃ t : E C T, Pair C corr r.val t.val)
    (stable : ∀ r : E C S, ∀ t : E C T, Pair C corr r.val t.val → ∀ x : D C S,
      Pair C corr (A.push x r).val (B.push (e x) t).val) :
    ∀ {n} (ρ : Fin n → D C S), ∃ r : E C S, ∃ t : E C T,
      Pair C corr r.val t.val ∧
      (∀ i, A.get r i.val=ρ i) ∧ (∀ i, B.get t i.val=e (ρ i)) := by
  intro n
  induction n with
  | zero =>
    intro ρ
    obtain ⟨r,t,h⟩ := initial
    exact ⟨r,t,h,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    intro ρ
    obtain ⟨r,t,h,hr,ht⟩ := ih (fun i => ρ i.succ)
    refine ⟨A.push (ρ 0) r,B.push (e (ρ 0)) t,stable r t h (ρ 0),?_,?_⟩
    · intro i
      refine Fin.cases (A.get_zero _ _) (fun j => ?_) i
      exact (A.get_succ _ _ j.val).trans (hr j)
    · intro i
      refine Fin.cases (B.get_zero _ _) (fun j => ?_) i
      exact (B.get_succ _ _ j.val).trans (ht j)

/-- A single pure-membership conjunctive check of two satisfaction tables
and the full comparison along a coded environment graph. The syntax
and environment presentations are supplied as explicit sets. -/
def elementaryCheckAt {n : ℕ} (source target : Fin 10 → Fin n) (corr : Fin n) : Formula n :=
  .and (relabel source tarski)
    (.and (relabel target tarski) (relabel (![source 4,target 4,corr] : Fin 3 → Fin n) compare))

include M in
theorem realize_elementaryCheckAt {n : ℕ} (source target : Fin 10 → Fin n) (corr : Fin n)
    (ρ : Fin n → GroundType C) : realize GroundMem (elementaryCheckAt source target corr) ρ ↔
      Rules C (ρ ∘ source) ∧ Rules C (ρ ∘ target) ∧
        realize GroundMem compare ![ρ (source 4),ρ (target 4),ρ corr] := by
  change (realize GroundMem (relabel source tarski) ρ ∧
    realize GroundMem (relabel target tarski) ρ ∧
    realize GroundMem (relabel (![source 4,target 4,corr] : Fin 3 → Fin n) compare) ρ) ↔ _
  simp only [realize_relabel,realize_tarski C M]
  have he : ρ ∘ (![source 4,target 4,corr] : Fin 3 → Fin n) =
    ![ρ (source 4),ρ (target 4),ρ corr] := by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => l.elim0) k) j) i
  rw [he]

#print axioms KYGroundModel.TarskiCertificate.covers_finite_tuples
#print axioms KYGroundModel.TarskiCertificate.realize_elementaryCheckAt
#print axioms KYGroundModel.TarskiCertificate.realize_tarski
#print axioms KYGroundModel.TarskiCertificate.marked_iff_realize
#print axioms KYGroundModel.TarskiCertificate.elementary_of_checked_compare
#print axioms KYGroundModel.TarskiCertificate.checked_compare_of_elementary

end KYGroundModel.TarskiCertificate

