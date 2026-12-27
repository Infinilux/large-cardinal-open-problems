import KYTarskiCertificate
import Mathlib.Tactic.FinCases

/-! Internal construction of the marked Tarski table, from actual coded
syntax declarations and assignment operations. -/

namespace KYGroundModel.TarskiFormation

open GroundDischarge GroundHS GroundOrbit TarskiCertificate KaragilaYuan.InternalLos
open scoped Classical

universe u

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

/- Extra slot 10 bounds the nodes checked by a local certificate.
For each non-atomic node the rule also checks admission of its children. -/
def atomRule (m : Bool) : Formula 11 :=
  Axioms.all (Axioms.all (Axioms.all (Axioms.all
    (Axioms.imp (.and (.mem 3 14) (.and (tripleAt (if m then 10 else 9) 3 2 1) (.mem 0 5)))
      (Axioms.equiv (pairMemAt 8 3 0) (.ex (.ex
        (.and (tripleAt 8 2 4 1) (.and (tripleAt 8 2 3 0)
          (if m then .mem 1 0 else .eq 1 0))))))))))

def notRule : Formula 11 :=
  Axioms.all (Axioms.all (Axioms.all
    (Axioms.imp (.and (.mem 2 13) (.and (pairMemAt 10 2 1) (.mem 0 4)))
      (.and (.mem 1 13) (Axioms.equiv (pairMemAt 7 2 0) (.not (pairMemAt 7 1 0)))))))

def andRule : Formula 11 :=
  Axioms.all (Axioms.all (Axioms.all (Axioms.all
    (Axioms.imp (.and (.mem 3 14) (.and (tripleAt 12 3 2 1) (.mem 0 5)))
      (.and (.mem 2 14) (.and (.mem 1 14) (Axioms.equiv (pairMemAt 8 3 0)
        (.and (pairMemAt 8 2 0) (pairMemAt 8 1 0)))))))))

def exRule : Formula 11 :=
  Axioms.all (Axioms.all (Axioms.all
    (Axioms.imp (.and (.mem 2 13) (.and (pairMemAt 12 2 1) (.mem 0 4)))
      (.and (.mem 1 13) (Axioms.equiv (pairMemAt 7 2 0) (.ex (.ex
        (.and (.mem 1 5) (.and (.mem 0 6) (.and (tripleAt 8 2 1 0) (pairMemAt 9 3 0)))))))))))

def localTarski : Formula 11 :=
  .and (atomRule false) (.and (atomRule true) (.and notRule (.and andRule exRule)))

def slots (S : Fin 10 → GroundType C) (d m : GroundType C) : Fin 11 → GroundType C :=
  ![S 0,S 1,S 2,S 3,m,S 5,S 6,S 7,S 8,S 9,d]

structure LocalRules (S : Fin 10 → GroundType C) (d m : GroundType C) : Prop where
  eqRule : ∀ f i j r : GroundType C, f.val∈d.val → Triple C (S 5) f i j → r.val∈(S 1).val →
    (Pair C m f r ↔ ∃ a b : GroundType C,
      Triple C (S 2) r i a ∧ Triple C (S 2) r j b ∧ a=b)
  memRule : ∀ f i j r : GroundType C, f.val∈d.val → Triple C (S 6) f i j → r.val∈(S 1).val →
    (Pair C m f r ↔ ∃ a b : GroundType C,
      Triple C (S 2) r i a ∧ Triple C (S 2) r j b ∧ a.val∈b.val)
  notRule : ∀ f a r : GroundType C, f.val∈d.val → Pair C (S 7) f a → r.val∈(S 1).val →
    a.val∈d.val ∧ (Pair C m f r ↔ ¬ Pair C m a r)
  andRule : ∀ f a b r : GroundType C, f.val∈d.val → Triple C (S 8) f a b → r.val∈(S 1).val →
    a.val∈d.val ∧ b.val∈d.val ∧ (Pair C m f r ↔ Pair C m a r ∧ Pair C m b r)
  exRule : ∀ f a r : GroundType C, f.val∈d.val → Pair C (S 9) f a → r.val∈(S 1).val →
    a.val∈d.val ∧ (Pair C m f r ↔ ∃ x t : GroundType C, x.val∈(S 0).val ∧ t.val∈(S 1).val ∧
      Triple C (S 3) r x t ∧ Pair C m a t)

include M in
theorem realize_localTarski (S : Fin 10 → GroundType C) (d m : GroundType C) :
    realize GroundMem localTarski (slots C S d m) ↔ LocalRules C S d m := by
  simp only [localTarski,atomRule,notRule,andRule,exRule,ite_true,ite_false,Bool.false_eq_true,
    realize,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,
    realize_tripleAt C M,realize_pairMemAt C M]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨fun f i j r hd h hr => h₁ f i j r ⟨hd,h,hr⟩,
      fun f i j r hd h hr => h₂ f i j r ⟨hd,h,hr⟩,
      fun f a r hd h hr => h₃ f a r ⟨hd,h,hr⟩,
      fun f a b r hd h hr => h₄ f a b r ⟨hd,h,hr⟩,
      fun f a r hd h hr => h₅ f a r ⟨hd,h,hr⟩⟩
  · intro h
    exact ⟨fun f i j r h' => h.eqRule f i j r h'.1 h'.2.1 h'.2.2,
      fun f i j r h' => h.memRule f i j r h'.1 h'.2.1 h'.2.2,
      fun f a r h' => h.notRule f a r h'.1 h'.2.1 h'.2.2,
      fun f a b r h' => h.andRule f a b r h'.1 h'.2.1 h'.2.2,
      fun f a r h' => h.exRule f a r h'.1 h'.2.1 h'.2.2⟩

variable {C}

theorem local_iff_sat {S : Fin 10 → GroundType C} (A : Coding C S)
    {d m : GroundType C} (R : LocalRules C S d m) (φ : Expr) (r : E C S)
    (h : (A.node φ).val∈d.val) :
    Pair C m (A.node φ) r.val ↔ sat A φ r := by
  induction φ generalizing r with
  | eq i j =>
    rw [R.eqRule _ _ _ _ h (A.eqDecl i j) r.property]
    simp only [A.lookup,sat]
    exact ⟨fun ⟨a,b,ha,hb,h⟩ => Subtype.ext (ha.symm.trans (h.trans hb)),
      fun h => ⟨_,_,rfl,rfl,congrArg Subtype.val h⟩⟩
  | mem i j =>
    rw [R.memRule _ _ _ _ h (A.memDecl i j) r.property]
    simp only [A.lookup,sat]
    exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  | neg φ ih =>
    obtain ⟨hd,hr⟩ := R.notRule _ _ _ h (A.notDecl φ) r.property
    exact hr.trans (not_congr (ih r hd))
  | conj φ ψ ih₁ ih₂ =>
    obtain ⟨hd,hds,hr⟩ := R.andRule _ _ _ _ h (A.andDecl φ ψ) r.property
    exact hr.trans ((ih₁ r hd).and (ih₂ r hds))
  | ex φ ih =>
    obtain ⟨hd,hr⟩ := R.exRule _ _ _ h (A.exDecl φ) r.property
    rw [hr]
    constructor
    · rintro ⟨x,t,hx,ht,he,hmark⟩
      let x' : D C S := ⟨x,hx⟩
      let t' : E C S := ⟨t,ht⟩
      exact ⟨x',(A.extend r x' t').mp he ▸ (ih t' hd).mp hmark⟩
    · rintro ⟨x,hx⟩
      let t := A.push x r
      exact ⟨x.val,t.val,x.property,t.property,(A.extend r x t).mpr rfl,(ih t hd).mpr hx⟩


section Row

variable (C) {S : Fin 10 → GroundType C} (A : Coding C S)

def RowOf (φ : Expr) (y : GroundType C) : Prop :=
  ∀ r : GroundType C, r.val∈y.val ↔ ∃ hr : r.val∈(S 1).val, sat A φ ⟨r,hr⟩

private theorem row_at {φ : Expr} {y : GroundType C} (hy : RowOf C A φ y) (r : E C S) :
    r.val.val∈y.val ↔ sat A φ r :=
  (hy r.val).trans ⟨fun ⟨_,hh⟩ => hh,fun hh => ⟨r.property,hh⟩⟩

include M in
private theorem row_using_formula (φ : Expr) {n : ℕ} (test : Formula (n+1))
    (ρ : Fin n → GroundType C)
    (hφ : ∀ r : E C S, realize GroundMem test (extend r.val ρ) ↔ sat A φ r) :
    ∃ y : GroundType C, RowOf C A φ y := by
  let pred (z : ZFSet.{u}) := ∃ r : E C S, r.val.val=z ∧ sat A φ r
  have hg := sep_ground_of_definable C M (S 1).property (R:=pred)
    ⟨n,test,ρ,?_⟩
  · refine ⟨⟨_,hg⟩,?_⟩
    intro r
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨hr,t,he,ht⟩
      have htr : t=⟨r,hr⟩ := Subtype.ext (Subtype.ext he)
      exact ⟨hr,htr ▸ ht⟩
    · rintro ⟨hr,hs⟩
      exact ⟨hr,⟨r,hr⟩,rfl,hs⟩
  · intro z hz
    rw [hφ ⟨z,hz⟩]
    exact ⟨fun ⟨r,he,hr⟩ => (Subtype.ext (Subtype.ext he) : r=⟨z,hz⟩) ▸ hr,
      fun h => ⟨⟨z,hz⟩,rfl,h⟩⟩

private def atomRowAt (m : Bool) : Formula 4 :=
  .ex (.ex (.and (tripleAt 3 2 4 1) (.and (tripleAt 3 2 5 0)
    (if m then .mem 1 0 else .eq 1 0))))

include M in
private theorem atomRow_correct (m : Bool) (i j : ℕ) (r : E C S) :
    realize GroundMem (atomRowAt m) (extend r.val ![S 2,A.numeral i,A.numeral j]) ↔
      sat A (if m then .mem i j else .eq i j) r := by
  simp only [atomRowAt,realize,realize_tripleAt C M]
  cases m
  · change (∃ a b : GroundType C, Triple C (S 2) r.val (A.numeral i) a ∧
      Triple C (S 2) r.val (A.numeral j) b ∧ a=b) ↔ A.get r i=A.get r j
    simp only [A.lookup]
    exact ⟨fun ⟨a,b,ha,hb,h⟩ => Subtype.ext (ha.symm.trans (h.trans hb)),
      fun h => ⟨_,_,rfl,rfl,congrArg Subtype.val h⟩⟩
  · change (∃ a b : GroundType C, Triple C (S 2) r.val (A.numeral i) a ∧
      Triple C (S 2) r.val (A.numeral j) b ∧ a.val∈b.val) ↔ DomainMem (A.get r i) (A.get r j)
    simp only [A.lookup]
    exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

private def exRowAt : Formula 5 :=
  .ex (.ex (.and (.mem 1 3) (.and (.mem 0 4) (.and (tripleAt 5 2 1 0) (.mem 0 6)))))

include M in
/-- Every fixed formula's truth row is internally obtained by ordinary
Separation, using the previously admitted rows for recursive clauses. -/
theorem exists_row (φ : Expr) : ∃ y : GroundType C, RowOf C A φ y := by
  induction φ with
  | eq i j =>
    exact row_using_formula C M A (.eq i j) (atomRowAt false) ![S 2,A.numeral i,A.numeral j]
      (atomRow_correct C M A false i j)
  | mem i j =>
    exact row_using_formula C M A (.mem i j) (atomRowAt true) ![S 2,A.numeral i,A.numeral j]
      (atomRow_correct C M A true i j)
  | neg φ ih =>
    obtain ⟨y,hy⟩ := ih
    refine row_using_formula C M A (.neg φ) (.not (.mem 0 1)) (fun _ : Fin 1 => y) fun r => ?_
    exact not_congr (row_at C A hy r)
  | conj φ ψ ih₁ ih₂ =>
    obtain ⟨y,hy⟩ := ih₁
    obtain ⟨z,hz⟩ := ih₂
    refine row_using_formula C M A (.conj φ ψ) (.and (.mem 0 1) (.mem 0 2)) ![y,z] fun r => ?_
    exact (row_at C A hy r).and (row_at C A hz r)
  | ex φ ih =>
    obtain ⟨y,hy⟩ := ih
    refine row_using_formula C M A (.ex φ) exRowAt ![S 0,S 1,S 3,y] fun r => ?_
    simp only [exRowAt,realize,realize_tripleAt C M]
    change (∃ x t : GroundType C, x.val∈(S 0).val ∧ t.val∈(S 1).val ∧
      Triple C (S 3) r.val x t ∧ t.val∈y.val) ↔ ∃ x : D C S, sat A φ (A.push x r)
    constructor
    · rintro ⟨x,t,hx,ht,he,hmark⟩
      let x' : D C S := ⟨x,hx⟩
      let t' : E C S := ⟨t,ht⟩
      exact ⟨x',(A.extend r x' t').mp he ▸ (row_at C A hy t').mp hmark⟩
    · rintro ⟨x,hx⟩
      let t := A.push x r
      exact ⟨x.val,t.val,x.property,t.property,(A.extend r x t).mpr rfl,
        (row_at C A hy t).mpr hx⟩

end Row


section LocalExistence

variable (C)
variable {S : Fin 10 → GroundType C} (A : Coding C S)

/-- Exactness of the already-ground-coded syntax book, not satisfaction.
No marked table is among these data. -/
structure SyntaxExact where
  nodes : GroundType C
  node_mem : ∀ f : GroundType C, f.val∈nodes.val ↔ ∃ a, f=A.node a
  injective : Function.Injective A.node
  eq : ∀ f i j, Triple C (S 5) f i j → ∃ k l, f=A.node (.eq k l) ∧ i=A.numeral k ∧ j=A.numeral l
  mem : ∀ f i j, Triple C (S 6) f i j → ∃ k l, f=A.node (.mem k l) ∧ i=A.numeral k ∧ j=A.numeral l
  neg : ∀ f a, Pair C (S 7) f a → ∃ b, f=A.node (.neg b) ∧ a=A.node b
  conj : ∀ f a b, Triple C (S 8) f a b → ∃ x y, f=A.node (.conj x y) ∧ a=A.node x ∧ b=A.node y
  ex : ∀ f a, Pair C (S 9) f a → ∃ b, f=A.node (.ex b) ∧ a=A.node b

def subterms : Expr → Set Expr
  | .eq i j => {.eq i j}
  | .mem i j => {.mem i j}
  | .neg φ => insert (.neg φ) (subterms φ)
  | .conj φ ψ => insert (.conj φ ψ) (subterms φ ∪ subterms ψ)
  | .ex φ => insert (.ex φ) (subterms φ)

theorem self_subterms (φ : Expr) : φ∈subterms φ := by cases φ <;> simp [subterms]

private theorem finite_subterms (φ : Expr) : (subterms φ).Finite := by
  induction φ with
  | eq | mem => exact Set.finite_singleton _
  | neg _ ih | ex _ ih => exact ih.insert _
  | conj _ _ ih₁ ih₂ => exact (ih₁.union ih₂).insert _

private theorem subterms_subset_of_mem (root a : Expr) (ha : a∈subterms root) :
    subterms a ⊆ subterms root := by
  induction root with
  | eq | mem => obtain rfl := Set.mem_singleton_iff.mp ha; exact Set.Subset.rfl
  | neg φ ih | ex φ ih =>
    rcases Set.mem_insert_iff.mp ha with rfl|ha
    · exact Set.Subset.rfl
    · exact (ih ha).trans (Set.subset_insert _ _)
  | conj φ ψ ih₁ ih₂ =>
    rcases Set.mem_insert_iff.mp ha with rfl|ha
    · exact Set.Subset.rfl
    · rcases ha with ha|ha
      · exact (ih₁ ha).trans (Set.subset_union_left.trans (Set.subset_insert _ _))
      · exact (ih₂ ha).trans (Set.subset_union_right.trans (Set.subset_insert _ _))

include M in
private theorem finite_union_ground (F : Expr → GroundType C) {J : Set Expr} (hJ : J.Finite) :
    ∃ y : GroundType C, ∀ z : ZFSet.{u}, z∈y.val ↔ ∃ φ∈J, z∈(F φ).val := by
  refine Set.Finite.induction_on J hJ ?_ ?_
  · exact ⟨⟨∅,empty_ground C M⟩,fun _ => by simp⟩
  · intro a s _ _ ih
    obtain ⟨y,hy⟩ := ih
    have hg := sUnion_ground C M (pair_ground C M (F a).property y.property)
    rw [ZFSet.sUnion_pair] at hg
    refine ⟨⟨_,hg⟩,fun z => ?_⟩
    rw [ZFSet.mem_union,hy]
    constructor
    · rintro (h|⟨φ,hφ,h⟩)
      · exact ⟨a,Set.mem_insert _ _,h⟩
      · exact ⟨φ,Set.mem_insert_of_mem _ hφ,h⟩
    · rintro ⟨φ,hφ,h⟩
      rcases Set.mem_insert_iff.mp hφ with rfl|hφ
      · exact .inl h
      · exact .inr ⟨φ,hφ,h⟩

private theorem rules_of_exact_local (B : SyntaxExact C A) (J : Set Expr)
    (closed : ∀ a∈J, subterms a ⊆ J) (d m : GroundType C)
    (dom : ∀ f : GroundType C, f.val∈d.val ↔ ∃ a∈J, f=A.node a)
    (mark : ∀ a∈J, ∀ r : E C S, Pair C m (A.node a) r.val ↔ sat A a r) :
    LocalRules C S d m := by
  have parent {a : Expr} (h : (A.node a).val∈d.val) : a∈J := by
    obtain ⟨b,hb,he⟩ := (dom _).mp h
    exact (B.injective he).symm ▸ hb
  have child {a b : Expr} (ha : (A.node a).val∈d.val) (hb : b∈subterms a) :
      b∈J := closed a (parent ha) hb
  have memD {a : Expr} (ha : a∈J) : (A.node a).val∈d.val :=
    (dom _).mpr ⟨a,ha,rfl⟩
  constructor
  · intro f i j r hf hd hr
    obtain ⟨k,l,rfl,rfl,rfl⟩ := B.eq _ _ _ hd
    rw [mark _ (parent hf) ⟨r,hr⟩]
    simp only [sat,A.lookup (⟨r,hr⟩ : E C S)]
    exact ⟨fun h => ⟨_,_,rfl,rfl,congrArg Subtype.val h⟩,
      fun ⟨_,_,rfl,rfl,h⟩ => Subtype.ext h⟩
  · intro f i j r hf hd hr
    obtain ⟨k,l,rfl,rfl,rfl⟩ := B.mem _ _ _ hd
    rw [mark _ (parent hf) ⟨r,hr⟩]
    simp only [sat,A.lookup (⟨r,hr⟩ : E C S)]
    exact ⟨fun h => ⟨_,_,rfl,rfl,h⟩,fun ⟨_,_,rfl,rfl,h⟩ => h⟩
  · intro f a r hf hd hr
    obtain ⟨b,rfl,rfl⟩ := B.neg _ _ hd
    have hb := child hf (b:=b) (by simp [subterms,self_subterms])
    exact ⟨memD hb,(mark _ (parent hf) ⟨r,hr⟩).trans (not_congr (mark b hb ⟨r,hr⟩)).symm⟩
  · intro f a b r hf hd hr
    obtain ⟨x,y,rfl,rfl,rfl⟩ := B.conj _ _ _ hd
    have hx := child hf (b:=x) (by simp [subterms,self_subterms])
    have hy := child hf (b:=y) (by simp [subterms,self_subterms])
    exact ⟨memD hx,memD hy,(mark _ (parent hf) ⟨r,hr⟩).trans
      ((mark x hx ⟨r,hr⟩).and (mark y hy ⟨r,hr⟩)).symm⟩
  · intro f a r hf hd hr
    obtain ⟨b,rfl,rfl⟩ := B.ex _ _ hd
    have hb := child hf (b:=b) (by simp [subterms,self_subterms])
    refine ⟨memD hb,(mark _ (parent hf) ⟨r,hr⟩).trans ?_⟩
    constructor
    · rintro ⟨x,hx⟩
      let t := A.push x ⟨r,hr⟩
      exact ⟨x.val,t.val,x.property,t.property,(A.extend (⟨r,hr⟩ : E C S) x t).mpr rfl,
        (mark b hb t).mpr hx⟩
    · rintro ⟨x,t,hx,ht,he,hmark⟩
      let x' : D C S := ⟨x,hx⟩
      let t' : E C S := ⟨t,ht⟩
      exact ⟨x',(A.extend (⟨r,hr⟩ : E C S) x' t').mp he ▸ (mark b hb t').mp hmark⟩

include M in
/-- Every actual finite syntax tree has an internally admitted checked
table on its finite subtree, built from admitted rows. -/
theorem exists_local_certificate (B : SyntaxExact C A) (root : Expr) :
    ∃ d m : GroundType C, (A.node root).val∈d.val ∧ LocalRules C S d m := by
  choose y hy using exists_row C M A
  let dparts (a : Expr) : GroundType C :=
    ⟨{(A.node a).val},singleton_ground C M (A.node a).property⟩
  let mparts (a : Expr) : GroundType C :=
    ⟨ZFSet.prod (dparts a).val (y a).val,prod_ground C M (dparts a).property (y a).property⟩
  obtain ⟨d,hd⟩ := finite_union_ground C M dparts (finite_subterms root)
  obtain ⟨m,hm⟩ := finite_union_ground C M mparts (finite_subterms root)
  have hd' (f : GroundType C) : f.val∈d.val ↔ ∃ a∈subterms root, f=A.node a := by
    rw [hd]
    refine exists_congr (fun a => and_congr_right' ?_)
    change f.val∈({(A.node a).val} : ZFSet.{u}) ↔ _
    exact ZFSet.mem_singleton.trans ⟨Subtype.ext,congrArg Subtype.val⟩
  have hm' (a : Expr) (ha : a∈subterms root) (r : E C S) :
      Pair C m (A.node a) r.val ↔ sat A a r := by
    change ZFSet.pair (A.node a).val r.val.val∈m.val ↔ _
    rw [hm]
    constructor
    · rintro ⟨b,_,hb⟩
      obtain ⟨h₁,h₂⟩ := ZFSet.pair_mem_prod.mp hb
      have he : A.node a=A.node b := Subtype.ext (ZFSet.mem_singleton.mp h₁)
      have hh := B.injective he
      subst b
      exact (row_at C A (hy a) r).mp h₂
    · intro h
      refine ⟨a,ha,ZFSet.pair_mem_prod.mpr ⟨?_,(row_at C A (hy a) r).mpr h⟩⟩
      exact ZFSet.mem_singleton.mpr rfl
  exact ⟨d,m,(hd' _).mpr ⟨root,self_subterms _,rfl⟩,rules_of_exact_local C A B (subterms root) (subterms_subset_of_mem root) d m hd' hm'⟩

end LocalExistence


section UniformQuery

variable (C) {S : Fin 10 → GroundType C} (A : Coding C S)

private def localPositions {n : ℕ} (v : Fin 10 → Fin n) : Fin 11 → Fin (n+2) :=
  ![(v 0).succ.succ,(v 1).succ.succ,(v 2).succ.succ,(v 3).succ.succ,0,
    (v 5).succ.succ,(v 6).succ.succ,(v 7).succ.succ,(v 8).succ.succ,(v 9).succ.succ,1]

/-- Uniform first-order truth query on the supplied ordinary syntax and
assignment sets. It quantifies only over an actual local certificate. -/
def trueAt {n : ℕ} (f r : Fin n) (v : Fin 10 → Fin n) : Formula n :=
  .ex (.ex (.and (.mem f.succ.succ 1) (.and (pairMemAt 0 f.succ.succ r.succ.succ)
    (relabel (localPositions v) localTarski))))

include M in
private theorem realize_trueAt {n : ℕ} (f r : Fin n) (v : Fin 10 → Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (trueAt f r v) ρ ↔ ∃ d m : GroundType C,
      (ρ f).val∈d.val ∧ Pair C m (ρ f) (ρ r) ∧ LocalRules C (ρ ∘ v) d m := by
  simp only [trueAt,realize,realize_pairMemAt C M,realize_relabel]
  apply exists_congr
  intro d
  apply exists_congr
  intro m
  have h : extend m (extend d ρ) ∘ localPositions v = slots C (ρ ∘ v) d m := by
    funext i
    fin_cases i <;> rfl
  change ((ρ f).val∈d.val ∧ Pair C m (ρ f) (ρ r) ∧
    realize GroundMem localTarski (extend m (extend d ρ) ∘ localPositions v)) ↔ _
  rw [h,realize_localTarski C M]

include M in
theorem trueAt_iff_sat (B : SyntaxExact C A) {n : ℕ} (f r : Fin n)
    (v : Fin 10 → Fin n) (ρ : Fin n → GroundType C) (hS : ρ ∘ v = S)
    (φ : Expr) (t : E C S) (hf : ρ f=A.node φ) (hr : ρ r=t.val) :
    realize GroundMem (trueAt f r v) ρ ↔ sat A φ t := by
  rw [realize_trueAt C M,hS,hf,hr]
  constructor
  · rintro ⟨d,m,hd,hm,hR⟩
    exact (local_iff_sat A hR φ t hd).mp hm
  · intro hs
    obtain ⟨d,m,hd,hR⟩ := exists_local_certificate C M A B φ
    exact ⟨d,m,hd,(local_iff_sat A hR φ t hd).mpr hs,hR⟩

/-- The Separation formula on node/environment ordered pairs. -/
def markedPairAt : Formula 11 :=
  .ex (.ex (.and (pairAt 2 1 0) (trueAt 1 0 (fun i => i.succ.succ.succ))))

include M in
private theorem realize_markedPairAt (B : SyntaxExact C A) (z : GroundType C)
    (hz : z.val∈ZFSet.prod B.nodes.val (S 1).val) :
    realize GroundMem markedPairAt (extend z S) ↔
      ∃ (φ : Expr) (t : E C S), z.val=ZFSet.pair (A.node φ).val t.val.val ∧ sat A φ t := by
  simp only [markedPairAt,realize,ground_realize_pairAt C M]
  change (∃ f r : GroundType C, z.val=ZFSet.pair f.val r.val ∧
    realize GroundMem (trueAt 1 0 (fun i => i.succ.succ.succ)) (extend r (extend f (extend z S)))) ↔ _
  constructor
  · rintro ⟨f,r,he,hquery⟩
    have hp := ZFSet.pair_mem_prod.mp (he ▸ hz)
    obtain ⟨φ,hf⟩ := (B.node_mem f).mp hp.1
    let t : E C S := ⟨r,hp.2⟩
    refine ⟨φ,t,(congrArg (fun k : GroundType C => ZFSet.pair k.val r.val) hf) ▸ he,?_⟩
    exact (trueAt_iff_sat C M A B 1 0 (fun i => i.succ.succ.succ)
      (extend r (extend f (extend z S))) rfl φ t hf rfl).mp hquery
  · rintro ⟨φ,t,he,htrue⟩
    exact ⟨A.node φ,t.val,he,(trueAt_iff_sat C M A B 1 0 (fun i => i.succ.succ.succ)
      (extend t.val (extend (A.node φ) (extend z S))) rfl φ t rfl rfl).mpr htrue⟩

include M in
/-- The entire truth table is a single internal Separation from the
actual syntax-node × environment product. The selecting formula uses
existence of a local checked certificate, not ambient satisfaction.
No externally indexed family of rows is assumed to be a ground set. -/
theorem exists_truth_table (B : SyntaxExact C A) :
    ∃ m : GroundType C, ∀ z : ZFSet.{u}, z∈m.val ↔
      ∃ (φ : Expr) (r : E C S), z=ZFSet.pair (A.node φ).val r.val.val ∧ sat A φ r := by
  let bound := ZFSet.prod B.nodes.val (S 1).val
  have hg : bound∈C.ground := prod_ground C M B.nodes.property (S 1).property
  let pred (z : ZFSet.{u}) := ∃ (φ : Expr) (r : E C S),
    z=ZFSet.pair (A.node φ).val r.val.val ∧ sat A φ r
  have hm := sep_ground_of_definable C M hg (R:=pred)
    ⟨10,markedPairAt,S,fun z hz => (realize_markedPairAt C M A B z hz).symm⟩
  refine ⟨⟨_,hm⟩,?_⟩
  intro z
  change z∈bound.sep pred ↔ pred z
  rw [ZFSet.mem_sep]
  refine and_iff_right_of_imp ?_
  rintro ⟨φ,r,rfl,_⟩
  exact ZFSet.pair_mem_prod.mpr ⟨(B.node_mem _).mpr ⟨φ,rfl⟩,r.property⟩


/-- Replace only the marked table in a syntax and assignment context. -/
def markParameters (S : Fin 10 → GroundType C) (m : GroundType C) : Fin 10 → GroundType C :=
  ![S 0,S 1,S 2,S 3,m,S 5,S 6,S 7,S 8,S 9]

def codingWithMark (m : GroundType C) : Coding C (markParameters C S m) :=
  ⟨A.node,A.numeral,A.get,A.push,A.get_zero,A.get_succ,A.lookup,A.extend,
    A.eqDecl,A.memDecl,A.notDecl,A.andDecl,A.exDecl⟩

include M in
/-- The formed truth table satisfies the previous single global Tarski
certificate, and contains no spurious node or environment entries. -/
theorem exists_global_certificate (B : SyntaxExact C A) :
    ∃ m : GroundType C, Rules C (markParameters C S m) ∧
      ∀ z : ZFSet.{u}, z∈m.val ↔
        ∃ (φ : Expr) (r : E C S), z=ZFSet.pair (A.node φ).val r.val.val ∧ sat A φ r := by
  obtain ⟨m,hm⟩ := exists_truth_table C M A B
  have hd (f : GroundType C) : f.val∈B.nodes.val ↔ ∃ a∈(Set.univ : Set Expr), f=A.node a := by
    rw [B.node_mem]
    simp only [Set.mem_univ,true_and]
  have hm' (a : Expr) (_ : a∈(Set.univ : Set Expr)) (r : E C S) :
      Pair C m (A.node a) r.val ↔ sat A a r := by
    change ZFSet.pair (A.node a).val r.val.val∈m.val ↔ _
    rw [hm]
    constructor
    · rintro ⟨b,s,he,hs⟩
      obtain ⟨hab,hrs⟩ := ZFSet.pair_injective he
      have h₁ : a=b := B.injective (Subtype.ext hab)
      have h₂ : r=s := Subtype.ext (Subtype.ext hrs)
      exact h₂.symm ▸ h₁.symm ▸ hs
    · intro h
      exact ⟨a,r,rfl,h⟩
  have R := rules_of_exact_local C A B (Set.univ : Set Expr) (fun _ _ _ _ => Set.mem_univ _)
    B.nodes m hd hm'
  refine ⟨m,⟨?_,?_,?_,?_,?_⟩,hm⟩
  · intro f i j r he hr
    obtain ⟨a,b,h,_,_⟩ := B.eq f i j he
    exact R.eqRule f i j r ((B.node_mem f).mpr ⟨.eq a b,h⟩) he hr
  · intro f i j r he hr
    obtain ⟨a,b,h,_,_⟩ := B.mem f i j he
    exact R.memRule f i j r ((B.node_mem f).mpr ⟨.mem a b,h⟩) he hr
  · intro f a r he hr
    obtain ⟨b,h,_⟩ := B.neg f a he
    exact (R.notRule f a r ((B.node_mem f).mpr ⟨.neg b,h⟩) he hr).2
  · intro f a b r he hr
    obtain ⟨x,y,h,_,_⟩ := B.conj f a b he
    exact (R.andRule f a b r ((B.node_mem f).mpr ⟨.conj x y,h⟩) he hr).2.2
  · intro f a r he hr
    obtain ⟨b,h,_⟩ := B.ex f a he
    exact (R.exRule f a r ((B.node_mem f).mpr ⟨.ex b,h⟩) he hr).2

include M in
theorem exists_global_realized_certificate (B : SyntaxExact C A) :
    ∃ m : GroundType C, realize GroundMem tarski (markParameters C S m) ∧
      ∀ z : ZFSet.{u}, z∈m.val ↔
        ∃ (φ : Expr) (r : E C S), z=ZFSet.pair (A.node φ).val r.val.val ∧ sat A φ r := by
  obtain ⟨m,R,hm⟩ := exists_global_certificate C M A B
  exact ⟨m,(realize_tarski C M _).mpr R,hm⟩

end UniformQuery

#print axioms KYGroundModel.TarskiFormation.realize_localTarski
#print axioms KYGroundModel.TarskiFormation.local_iff_sat
#print axioms KYGroundModel.TarskiFormation.exists_local_certificate
#print axioms KYGroundModel.TarskiFormation.trueAt_iff_sat
#print axioms KYGroundModel.TarskiFormation.exists_truth_table
#print axioms KYGroundModel.TarskiFormation.exists_global_realized_certificate

end KYGroundModel.TarskiFormation

