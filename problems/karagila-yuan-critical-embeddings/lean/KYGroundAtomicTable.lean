import KYBoundedGroundRecursion
import KYCanonicalDecoder

/-! Ordinary atomic forcing is evaluated by a rank-recursive truth table
on actual name codes. The truth table does not invoke forcing in its row
rule: each row uses only entries of its arguments and earlier table bits. -/

namespace KYGroundModel.GroundAtomic

open KYForcingNames
open GroundDischarge GroundTables
open KYForcingNames.Atomic
open scoped Classical

universe u
variable {P : Type u} [Preorder P]

inductive Tag
  | equal | member | reversed

private def tag0 : ZFSet.{u} := ∅
private def tag1 : ZFSet.{u} := {tag0}
private def tag2 : ZFSet.{u} := {tag0,tag1}

def Tag.code : Tag → ZFSet.{u}
  | .equal => tag0
  | .member => tag1
  | .reversed => tag2

private theorem tag01 : (tag0 : ZFSet.{u}) ≠ tag1 := by
  intro h
  exact ZFSet.mem_irrefl tag0
    (Eq.mp (congrArg (fun z : ZFSet.{u} ↦ tag0 ∈ z) h.symm) (ZFSet.mem_singleton.mpr rfl))

private theorem tag02 : (tag0 : ZFSet.{u}) ≠ tag2 := by
  intro h
  exact ZFSet.mem_irrefl tag0
    (Eq.mp (congrArg (fun z : ZFSet.{u} ↦ tag0 ∈ z) h.symm) (ZFSet.mem_pair.mpr (.inl rfl)))

private theorem tag12 : (tag1 : ZFSet.{u}) ≠ tag2 := by
  intro h
  exact ZFSet.mem_irrefl tag1
    (Eq.mp (congrArg (fun z : ZFSet.{u} ↦ tag1 ∈ z) h.symm) (ZFSet.mem_pair.mpr (.inr rfl)))

theorem Tag.code_injective : Function.Injective (Tag.code : Tag → ZFSet.{u}) := by
  intro a b h
  cases a <;> cases b <;>
    first | rfl | exact (tag01 h).elim | exact (tag02 h).elim | exact (tag12 h).elim |
      exact (tag01 h.symm).elim | exact (tag02 h.symm).elim | exact (tag12 h.symm).elim

def tagSet : ZFSet.{u} := {tag0,tag1,tag2}

theorem tag_mem (t : Tag) : t.code ∈ (tagSet : ZFSet.{u}) := by
  cases t <;> simp [Tag.code, tagSet]

def cell (enc : P → ZFSet.{u}) (p : P) (t : Tag) : ZFSet.{u} := ZFSet.pair (enc p) t.code

/-- Table lookup of one atom at a code pair and condition. -/
def bitAt (enc : P → ZFSet.{u}) (T a b : ZFSet.{u}) (p : P) (t : Tag) : Prop :=
  ZFSet.pair (ZFSet.pair a b) (cell enc p t) ∈ T

def Edge (enc : P → ZFSet.{u}) (a b : ZFSet.{u}) : Prop :=
  ∃ r : P, ZFSet.pair (enc r) b ∈ a

/-- Row equations: all queries on the right use a strict child of the
left or right input code. These are not definitions through EqForce or MemForce. -/
def evalRow (enc : P → ZFSet.{u}) (T a b : ZFSet.{u}) (p : P) : Tag → Prop
  | .equal =>
    (∀ r c, ZFSet.pair (enc r) c ∈ a → ∀ q ≤ p, q ≤ r → bitAt enc T c b q .member) ∧
    (∀ r c, ZFSet.pair (enc r) c ∈ b → ∀ q ≤ p, q ≤ r → bitAt enc T a c q .reversed)
  | .member =>
    ∀ q ≤ p, ∃ s ≤ q, ∃ r c, ZFSet.pair (enc r) c ∈ b ∧ s ≤ r ∧ bitAt enc T a c s .equal
  | .reversed =>
    ∀ q ≤ p, ∃ s ≤ q, ∃ r c, ZFSet.pair (enc r) c ∈ a ∧ s ≤ r ∧ bitAt enc T c b s .equal

def lowerNode (enc : P → ZFSet.{u}) (low high : ZFSet.{u}) : Prop :=
  ∃ a b x y, low = ZFSet.pair a b ∧ high = ZFSet.pair x y ∧
    ((b = y ∧ Edge enc x a) ∨ (a = x ∧ Edge enc y b))

private noncomputable def nodeRanks (z : ZFSet.{u}) : Ordinal.{u} × Ordinal.{u} :=
  if h : ∃ a b, z = ZFSet.pair a b then
    (h.choose.rank, h.choose_spec.choose.rank)
  else (0,0)

private theorem nodeRanks_pair (a b : ZFSet.{u}) : nodeRanks (ZFSet.pair a b) = (a.rank,b.rank) := by
  have h : ∃ x y, ZFSet.pair a b = ZFSet.pair x y := ⟨a,b,rfl⟩
  have he := ZFSet.pair_inj.mp h.choose_spec.choose_spec
  rw [nodeRanks, dite_eq_left h]
  exact Prod.ext (congrArg ZFSet.rank he.1.symm) (congrArg ZFSet.rank he.2.symm)

omit [Preorder P] in
theorem lowerNode_wf (enc : P → ZFSet.{u}) : WellFounded (lowerNode enc) := by
  have hw : WellFounded (Prod.Lex (fun a b : Ordinal.{u} ↦ a < b) (fun a b : Ordinal.{u} ↦ a < b)) :=
    wellFounded_lt.prod_lex wellFounded_lt
  refine Subrelation.wf (r := InvImage _ nodeRanks) ?_ (InvImage.wf nodeRanks hw)
  rintro _ _ ⟨a,b,x,y,rfl,rfl,h⟩
  change Prod.Lex _ _ (nodeRanks (ZFSet.pair a b)) (nodeRanks (ZFSet.pair x y))
  rw [nodeRanks_pair, nodeRanks_pair]
  rcases h with ⟨rfl,r,h⟩ | ⟨rfl,r,h⟩
  · exact .left _ _ (CanonicalDecoder.child_rank_lt h)
  · exact .right _ (CanonicalDecoder.child_rank_lt h)

def evalBit (enc : P → ZFSet.{u}) (node T key : ZFSet.{u}) : Prop :=
  ∃ a b p t, node = ZFSet.pair a b ∧ key = cell enc p t ∧ evalRow enc T a b p t

theorem evalBit_pair_cell (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (T a b : ZFSet.{u}) (p : P) (t : Tag) :
    evalBit enc (ZFSet.pair a b) T (cell enc p t) ↔ evalRow enc T a b p t := by
  constructor
  · rintro ⟨a',b',p',t',h₁,h₂,h₃⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp h₁
    obtain ⟨hp,ht⟩ := ZFSet.pair_inj.mp h₂
    have h' := inj hp
    have ht' := Tag.code_injective ht
    subst p'
    subst t'
    exact h₃
  · exact fun h ↦ ⟨a,b,p,t,rfl,rfl,h⟩

/-- Code-level domains for the table. Both sides contain all their own
children; the condition set has exactly the actual poset's codes. -/
structure Bounds (enc : P → ZFSet.{u}) where
  left : ZFSet.{u}
  right : ZFSet.{u}
  conditions : ZFSet.{u}
  left_closed : ∀ a ∈ left, ∀ b, Edge enc a b → b ∈ left
  right_closed : ∀ a ∈ right, ∀ b, Edge enc a b → b ∈ right
  cond_mem : ∀ p, enc p ∈ conditions
  cond_exact : ∀ c ∈ conditions, ∃ p, enc p = c

private theorem tagSet_exact {z : ZFSet.{u}} (h : z ∈ (tagSet : ZFSet.{u})) :
    ∃ t : Tag, t.code = z := by
  rcases ZFSet.mem_insert_iff.mp h with h | h
  · exact ⟨.equal,h.symm⟩
  · rcases ZFSet.mem_pair.mp h with h | h
    · exact ⟨.member,h.symm⟩
    · exact ⟨.reversed,h.symm⟩

private theorem row_local (enc : P → ZFSet.{u}) (B : Bounds enc)
    (a b : ZFSet.{u}) (ha : a ∈ B.left) (hb : b ∈ B.right)
    (p : P) (T U : ZFSet.{u})
    (agree : ∀ z ∈ ZFSet.prod B.left B.right, lowerNode enc z (ZFSet.pair a b) →
      ∀ k ∈ ZFSet.prod B.conditions tagSet, ZFSet.pair z k ∈ T ↔ ZFSet.pair z k ∈ U) :
    ∀ t : Tag, evalRow enc T a b p t ↔ evalRow enc U a b p t := by
  have left (r : P) (c : ZFSet.{u}) (hc : ZFSet.pair (enc r) c ∈ a) (q : P) (t : Tag) :
      bitAt enc T c b q t ↔ bitAt enc U c b q t :=
    agree (ZFSet.pair c b) (ZFSet.pair_mem_prod.mpr ⟨B.left_closed a ha c ⟨r,hc⟩,hb⟩)
      ⟨c,b,a,b,rfl,rfl,.inl ⟨rfl,r,hc⟩⟩ (cell enc q t)
      (ZFSet.pair_mem_prod.mpr ⟨B.cond_mem q, tag_mem t⟩)
  have right (r : P) (c : ZFSet.{u}) (hc : ZFSet.pair (enc r) c ∈ b) (q : P) (t : Tag) :
      bitAt enc T a c q t ↔ bitAt enc U a c q t :=
    agree (ZFSet.pair a c) (ZFSet.pair_mem_prod.mpr ⟨ha,B.right_closed b hb c ⟨r,hc⟩⟩)
      ⟨a,c,a,b,rfl,rfl,.inr ⟨rfl,r,hc⟩⟩ (cell enc q t)
      (ZFSet.pair_mem_prod.mpr ⟨B.cond_mem q, tag_mem t⟩)
  intro t
  cases t with
  | equal =>
    refine ⟨?_, ?_⟩
    · rintro ⟨hl,hr⟩
      exact ⟨fun r c hc q hp hq ↦ (left r c hc q .member).mp (hl r c hc q hp hq),
        fun r c hc q hp hq ↦ (right r c hc q .reversed).mp (hr r c hc q hp hq)⟩
    · rintro ⟨hl,hr⟩
      exact ⟨fun r c hc q hp hq ↦ (left r c hc q .member).mpr (hl r c hc q hp hq),
        fun r c hc q hp hq ↦ (right r c hc q .reversed).mpr (hr r c hc q hp hq)⟩
  | member =>
    constructor
    · intro h q hq
      obtain ⟨s,hs,r,c,hc,hpr,hf⟩ := h q hq
      exact ⟨s,hs,r,c,hc,hpr,(right r c hc s .equal).mp hf⟩
    · intro h q hq
      obtain ⟨s,hs,r,c,hc,hpr,hf⟩ := h q hq
      exact ⟨s,hs,r,c,hc,hpr,(right r c hc s .equal).mpr hf⟩
  | reversed =>
    constructor
    · intro h q hq
      obtain ⟨s,hs,r,c,hc,hpr,hf⟩ := h q hq
      exact ⟨s,hs,r,c,hc,hpr,(left r c hc s .equal).mp hf⟩
    · intro h q hq
      obtain ⟨s,hs,r,c,hc,hpr,hf⟩ := h q hq
      exact ⟨s,hs,r,c,hc,hpr,(left r c hc s .equal).mpr hf⟩

/-- The actual ordinary atomic rule is a well-founded downward-local
instance of the ground table recursion theorem. -/
def rule (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (B : Bounds enc) : Rule.{u} where
  nodes := ZFSet.prod B.left B.right
  keys := ZFSet.prod B.conditions tagSet
  lower := lowerNode enc
  wf := lowerNode_wf enc
  bit := evalBit enc
  localRule := by
    intro z hz k hk T U agree
    obtain ⟨a,ha,b,hb,rfl⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨s,hs,j,hj,rfl⟩ := ZFSet.mem_prod.mp hk
    obtain ⟨p,rfl⟩ := B.cond_exact s hs
    obtain ⟨t,rfl⟩ := tagSet_exact hj
    change evalBit enc _ T (cell enc p t) ↔ evalBit enc _ U (cell enc p t)
    simp only [evalBit_pair_cell enc inj]
    exact row_local enc B a b ha hb p T U agree t

omit [Preorder P] in
private theorem child_decodes (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    {a c : ZFSet.{u}} {x : Name P} (ha : CanonicalDecoder.decode enc inj a = some x)
    {r : P} (hr : ZFSet.pair (enc r) c ∈ a) :
    ∃ y, CanonicalDecoder.decode enc inj c = some y := by
  obtain ⟨s,d,y,h,hy⟩ := ((CanonicalDecoder.decode_complete_iff enc inj a).mp ⟨x,ha⟩) _ hr
  have he : c = d := (ZFSet.pair_inj.mp h).2
  exact ⟨y, he.symm ▸ hy⟩

private def Agreement (enc : P → ZFSet.{u}) (T a b : ZFSet.{u})
    (x y : Name P) (p : P) : Prop :=
  (bitAt enc T a b p .equal ↔ EqForce p x y) ∧
  (bitAt enc T a b p .member ↔ MemForce p x y) ∧
  (bitAt enc T a b p .reversed ↔ RevMemForce p x y)

/-- The coded table computes exactly the already verified ordinary forcing
atoms. It does so by matching each earlier coded bit to the corresponding
earlier recursive atom on actual decoded names. -/
theorem table_agrees (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (B : Bounds enc)
    (T : ZFSet.{u}) (good : Good (rule enc inj B) (ZFSet.prod B.left B.right) T)
    {a b : ZFSet.{u}} (ha : a ∈ B.left) (hb : b ∈ B.right) {x y : Name P}
    (hax : CanonicalDecoder.decode enc inj a = some x)
    (hby : CanonicalDecoder.decode enc inj b = some y) (p : P) :
    (bitAt enc T a b p .equal ↔ EqForce p x y) ∧
    (bitAt enc T a b p .member ↔ MemForce p x y) ∧
    (bitAt enc T a b p .reversed ↔ RevMemForce p x y) := by
  have hw : WellFounded (Prod.Lex (fun a b : ZFSet.{u} ↦ a.rank < b.rank)
      (fun a b : ZFSet.{u} ↦ a.rank < b.rank)) :=
    (InvImage.wf ZFSet.rank wellFounded_lt).prod_lex (InvImage.wf ZFSet.rank wellFounded_lt)
  have hAll : ∀ ab : ZFSet.{u} × ZFSet.{u}, ab.1 ∈ B.left → ab.2 ∈ B.right →
      ∀ x y, CanonicalDecoder.decode enc inj ab.1 = some x →
        CanonicalDecoder.decode enc inj ab.2 = some y → ∀ p, Agreement enc T ab.1 ab.2 x y p := by
    intro ab
    induction ab using hw.induction with
    | h ab ih =>
      rcases ab with ⟨a,b⟩
      intro ha hb x y hax hby p
      have left (r : P) (c : ZFSet.{u}) {z : Name P}
          (h : ZFSet.pair (enc r) c ∈ a) (hd : CanonicalDecoder.decode enc inj c = some z)
          (q : P) : Agreement enc T c b z y q :=
        ih (c,b) (.left _ _ (CanonicalDecoder.child_rank_lt h))
          (B.left_closed a ha c ⟨r,h⟩) hb z y hd hby q
      have right (r : P) (c : ZFSet.{u}) {z : Name P}
          (h : ZFSet.pair (enc r) c ∈ b) (hd : CanonicalDecoder.decode enc inj c = some z)
          (q : P) : Agreement enc T a c x z q :=
        ih (a,c) (.right _ (CanonicalDecoder.child_rank_lt h))
          ha (B.right_closed b hb c ⟨r,h⟩) x z hax hd q
      have row (t : Tag) : bitAt enc T a b p t ↔ evalRow enc T a b p t :=
        (good.exactBit _ (ZFSet.pair_mem_prod.mpr ⟨ha,hb⟩) _
          (ZFSet.pair_mem_prod.mpr ⟨B.cond_mem p,tag_mem t⟩)).trans
          (evalBit_pair_cell enc inj T a b p t)
      refine ⟨(row .equal).trans ?_, (row .member).trans ?_, (row .reversed).trans ?_⟩
      · rw [eqForce_iff]
        constructor
        · rintro ⟨hL,hR⟩
          refine ⟨?_,?_⟩
          · intro r z hz q hqp hqr
            obtain ⟨c,hc,hd⟩ := (CanonicalDecoder.decode_entries enc inj hax r z).mp hz
            exact (left r c hc hd q).2.1.mp (hL r c hc q hqp hqr)
          · intro r z hz q hqp hqr
            obtain ⟨c,hc,hd⟩ := (CanonicalDecoder.decode_entries enc inj hby r z).mp hz
            exact (right r c hc hd q).2.2.mp (hR r c hc q hqp hqr)
        · rintro ⟨hL,hR⟩
          refine ⟨?_,?_⟩
          · intro r c hc q hqp hqr
            obtain ⟨z,hd⟩ := child_decodes enc inj hax hc
            have hz := (CanonicalDecoder.decode_entries enc inj hax r z).mpr ⟨c,hc,hd⟩
            exact (left r c hc hd q).2.1.mpr (hL r z hz q hqp hqr)
          · intro r c hc q hqp hqr
            obtain ⟨z,hd⟩ := child_decodes enc inj hby hc
            have hz := (CanonicalDecoder.decode_entries enc inj hby r z).mpr ⟨c,hc,hd⟩
            exact (right r c hc hd q).2.2.mpr (hR r z hz q hqp hqr)
      · rw [memForce_iff]
        constructor
        · intro h q hq
          obtain ⟨s,hs,r,c,hc,hpr,hf⟩ := h q hq
          obtain ⟨z,hd⟩ := child_decodes enc inj hby hc
          have hz := (CanonicalDecoder.decode_entries enc inj hby r z).mpr ⟨c,hc,hd⟩
          exact ⟨s,hs,r,z,hz,hpr,(right r c hc hd s).1.mp hf⟩
        · intro h q hq
          obtain ⟨s,hs,r,z,hz,hpr,hf⟩ := h q hq
          obtain ⟨c,hc,hd⟩ := (CanonicalDecoder.decode_entries enc inj hby r z).mp hz
          exact ⟨s,hs,r,c,hc,hpr,(right r c hc hd s).1.mpr hf⟩
      · rw [revMemForce_iff]
        constructor
        · intro h q hq
          obtain ⟨s,hs,r,c,hc,hpr,hf⟩ := h q hq
          obtain ⟨z,hd⟩ := child_decodes enc inj hax hc
          have hz := (CanonicalDecoder.decode_entries enc inj hax r z).mpr ⟨c,hc,hd⟩
          exact ⟨s,hs,r,z,hz,hpr,(left r c hc hd s).1.mp hf⟩
        · intro h q hq
          obtain ⟨s,hs,r,z,hz,hpr,hf⟩ := h q hq
          obtain ⟨c,hc,hd⟩ := (CanonicalDecoder.decode_entries enc inj hax r z).mp hz
          exact ⟨s,hs,r,c,hc,hpr,(left r c hc hd s).1.mpr hf⟩
  exact hAll (a,b) ha hb x y hax hby p

/-- A total ordinary atomic truth table exists in the actual coded ground
once the two concrete syntactic table predicates are internally definable.
No table or ground recursion function is assumed. -/
theorem total_atomic_ground_table (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (B : Bounds enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (definable : GroundRules (CanonicalDecoder.codedGround enc inj V hV) (rule enc inj B)) :
    ∃ T ∈ V, ∀ a ∈ B.left, ∀ b ∈ B.right, ∀ x y,
      CanonicalDecoder.decode enc inj a = some x → CanonicalDecoder.decode enc inj b = some y →
      ∀ p, (bitAt enc T a b p .equal ↔ EqForce p x y) ∧
        (bitAt enc T a b p .member ↔ MemForce p x y) ∧
        (bitAt enc T a b p .reversed ↔ RevMemForce p x y) := by
  obtain ⟨T,hT,hgood⟩ := total_ground_table (CanonicalDecoder.codedGround enc inj V hV) M
    (rule enc inj B) definable
  exact ⟨T,hT,fun _ ha _ hb _ _ hax hby p ↦ table_agrees enc inj B T hgood ha hb hax hby p⟩

#print axioms lowerNode_wf
#print axioms rule
#print axioms table_agrees
#print axioms total_atomic_ground_table

end KYGroundModel.GroundAtomic
