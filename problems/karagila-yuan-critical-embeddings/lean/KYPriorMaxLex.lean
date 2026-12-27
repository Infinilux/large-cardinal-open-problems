import KYPriorOwnedOrderType
import KYPriorProductInjection
import Mathlib.Order.Prod.Lex.Basic

/-! The standard max-then-lex order on the square of a literal
ordinal. Both its relation and its entire ordinal collapse are
owned by the proper prior ground. -/
namespace KYGroundModel.PriorOrdinalSquare

open GroundDischarge GroundHS GroundOrbit GroundRelationRecursion PriorOwnedOrderType
open KaragilaYuan.InternalLos
open WBaseClosure (modelSep)
open Prod.Lex
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
local notation "T" => GroundType C

def MaxBelow (a b c d : ZFSet.{u}) : Prop :=
  (a ∈ c ∧ b ∈ c) ∨ (a ∈ d ∧ b ∈ d)

def MaxLex (a b c d : ZFSet.{u}) : Prop :=
  MaxBelow a b c d ∨
    ((¬ MaxBelow a b c d ∧ ¬ MaxBelow c d a b) ∧
      (a ∈ c ∨ (a = c ∧ b ∈ d)))

def maxBelowAt {n : ℕ} (a b c d : Fin n) : Formula n :=
  Axioms.disj ((Formula.mem a c).and (.mem b c)) ((Formula.mem a d).and (.mem b d))

def maxLexAt {n : ℕ} (a b c d : Fin n) : Formula n :=
  Axioms.disj (maxBelowAt a b c d)
    (((Formula.not (maxBelowAt a b c d)).and (.not (maxBelowAt c d a b))).and
      (Axioms.disj (.mem a c) ((Formula.eq a c).and (.mem b d))))

theorem realize_maxLexAt {n} (a b c d : Fin n) (ρ : Fin n → T) :
    realize GroundMem (maxLexAt a b c d) ρ ↔
      MaxLex (ρ a).val (ρ b).val (ρ c).val (ρ d).val := by
  simp only [maxLexAt,maxBelowAt,MaxLex,MaxBelow,Axioms.realize_disj,realize,Subtype.ext_iff,GroundMem]

def maxLexPairF : Formula 1 :=
  .ex <| .ex <| .ex <| .ex <| .ex <| .ex <|
    (pairAt 6 5 4).and ((pairAt 5 3 2).and ((pairAt 4 1 0).and (maxLexAt 3 2 1 0)))

include M in
theorem realize_maxLexPairF (p a b c d : T)
    (hp : p.val = ZFSet.pair (ZFSet.pair a.val b.val) (ZFSet.pair c.val d.val)) :
    realize GroundMem maxLexPairF (extend p emptyEnv) ↔ MaxLex a.val b.val c.val d.val := by
  simp only [maxLexPairF,realize,ground_realize_pairAt C M,realize_maxLexAt]
  change (∃ x y i j k l : T, p.val = ZFSet.pair x.val y.val ∧
    x.val = ZFSet.pair i.val j.val ∧ y.val = ZFSet.pair k.val l.val ∧
    MaxLex i.val j.val k.val l.val) ↔ _
  constructor
  · rintro ⟨x,y,i,j,k,l,h₁,h₂,h₃,h₄⟩
    obtain ⟨h₅,h₆⟩ := ZFSet.pair_inj.1 (hp.symm.trans h₁)
    obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 (h₅.trans h₂)
    obtain ⟨hc,hd⟩ := ZFSet.pair_inj.1 (h₆.trans h₃)
    rwa [←ha,←hb,←hc,←hd] at h₄
  · intro h
    let x : T := ⟨_,rawPair_ground C M a.property b.property⟩
    let y : T := ⟨_,rawPair_ground C M c.property d.property⟩
    exact ⟨x,y,a,b,c,d,hp,rfl,rfl,h⟩

include M in
/-- The user of the collapse receives the exact literal relation, not
an unspecified ground-owned ordering of the right cardinality. -/
theorem maxLex_relation_owned (A : T) : ∃ R : T,
    ∀ a b c d : T, a.val ∈ A.val → b.val ∈ A.val → c.val ∈ A.val → d.val ∈ A.val →
    (ZFSet.pair (ZFSet.pair a.val b.val) (ZFSet.pair c.val d.val) ∈ R.val ↔
      MaxLex a.val b.val c.val d.val) := by
  let S := square M A
  let SS : T := ⟨ZFSet.prod S.val S.val,prod_ground C M S.property S.property⟩
  obtain ⟨R,hR⟩ := modelSep (n:=0) C M maxLexPairF emptyEnv SS
  refine ⟨R,?_⟩
  intro a b c d ha hb hc hd
  let x : T := ⟨_,rawPair_ground C M a.property b.property⟩
  let y : T := ⟨_,rawPair_ground C M c.property d.property⟩
  let xy : T := ⟨_,rawPair_ground C M x.property y.property⟩
  have hSS : xy.val ∈ SS.val := ZFSet.pair_mem_prod.2
    ⟨ZFSet.pair_mem_prod.2 ⟨ha,hb⟩,ZFSet.pair_mem_prod.2 ⟨hc,hd⟩⟩
  exact (hR xy).trans (by rw [realize_maxLexPairF M xy a b c d rfl]; exact and_iff_right hSS)

theorem maxBelow_rank {a b c d : ZFSet.{u}}
    (ha : a.IsOrdinal) (hb : b.IsOrdinal) (hc : c.IsOrdinal) (hd : d.IsOrdinal) :
    MaxBelow a b c d ↔ max a.rank b.rank < max c.rank d.rank := by
  rw [MaxBelow,←ha.rank_lt_iff_mem hc,←hb.rank_lt_iff_mem hc,
    ←ha.rank_lt_iff_mem hd,←hb.rank_lt_iff_mem hd]
  rw [lt_max_iff,max_lt_iff,max_lt_iff]

abbrev Key := Ordinal.{u} ×ₗ (Ordinal.{u} ×ₗ Ordinal.{u})

noncomputable def key (a b : ZFSet.{u}) : Key.{u} :=
  toLex (max a.rank b.rank, toLex (a.rank,b.rank))

theorem maxLex_key {a b c d : ZFSet.{u}}
    (ha : a.IsOrdinal) (hb : b.IsOrdinal) (hc : c.IsOrdinal) (hd : d.IsOrdinal) :
    MaxLex a b c d ↔ key a b < key c d := by
  rw [MaxLex,maxBelow_rank ha hb hc hd,maxBelow_rank hc hd ha hb,
    key,key,Prod.Lex.toLex_lt_toLex]
  change (_ ∨ ((_ ∧ _) ∧ _)) ↔ (_ ∨ (_ ∧ toLex (a.rank,b.rank) < toLex (c.rank,d.rank)))
  rw [Prod.Lex.toLex_lt_toLex]
  change (_ ∨ ((_ ∧ _) ∧ _)) ↔ (_ ∨ (_ ∧ (a.rank < c.rank ∨ a.rank = c.rank ∧ b.rank < d.rank)))
  rw [ha.rank_lt_iff_mem hc,hb.rank_lt_iff_mem hd,ha.rank_inj hc,
    not_lt,not_lt]
  rw [← le_antisymm_iff,eq_comm]

theorem key_inj {a b c d : ZFSet.{u}}
    (ha : a.IsOrdinal) (hb : b.IsOrdinal) (hc : c.IsOrdinal) (hd : d.IsOrdinal)
    (e : key a b = key c d) : a = c ∧ b = d := by
  have e' : (a.rank,b.rank) = (c.rank,d.rank) :=
    congrArg (fun k : Key.{u} => ofLex (ofLex k).2) e
  exact ⟨(ha.rank_inj hc).1 (congrArg Prod.fst e'),(hb.rank_inj hd).1 (congrArg Prod.snd e')⟩

noncomputable def first (A : T) (x : LiteralCarrier (square M A)) : ZFSet.{u} :=
  (ZFSet.mem_prod.1 x.property).choose

noncomputable def second (A : T) (x : LiteralCarrier (square M A)) : ZFSet.{u} :=
  (ZFSet.mem_prod.1 x.property).choose_spec.2.choose

theorem first_mem (A : T) (x : LiteralCarrier (square M A)) :
    first M A x ∈ A.val := (ZFSet.mem_prod.1 x.property).choose_spec.1

theorem second_mem (A : T) (x : LiteralCarrier (square M A)) :
    second M A x ∈ A.val := (ZFSet.mem_prod.1 x.property).choose_spec.2.choose_spec.1

theorem pair_coords (A : T) (x : LiteralCarrier (square M A)) :
    x.val.val = ZFSet.pair (first M A x) (second M A x) :=
  (ZFSet.mem_prod.1 x.property).choose_spec.2.choose_spec.2

noncomputable def squareKey (A : T) (x : LiteralCarrier (square M A)) : Key.{u} :=
  key (first M A x) (second M A x)

theorem squareKey_inj (A : T) (hA : A.val.IsOrdinal) : Function.Injective (squareKey M A) := by
  intro x y h
  have e := key_inj (hA.mem (first_mem M A x)) (hA.mem (second_mem M A x))
    (hA.mem (first_mem M A y)) (hA.mem (second_mem M A y)) h
  apply Subtype.ext
  apply Subtype.ext
  rw [pair_coords M A x,pair_coords M A y,e.1,e.2]

theorem squareMaxLex_iff (A R : T) (hA : A.val.IsOrdinal)
    (hR : ∀ a b c d : T, a.val ∈ A.val → b.val ∈ A.val → c.val ∈ A.val → d.val ∈ A.val →
    (ZFSet.pair (ZFSet.pair a.val b.val) (ZFSet.pair c.val d.val) ∈ R.val ↔
      MaxLex a.val b.val c.val d.val)) (x y : LiteralCarrier (square M A)) :
    LiteralRel R x y ↔ squareKey M A x < squareKey M A y := by
  have ha := first_mem M A x
  have hb := second_mem M A x
  have hc := first_mem M A y
  have hd := second_mem M A y
  let a : T := ⟨_,C.transitive ha A.property⟩
  let b : T := ⟨_,C.transitive hb A.property⟩
  let c : T := ⟨_,C.transitive hc A.property⟩
  let d : T := ⟨_,C.transitive hd A.property⟩
  change ZFSet.pair x.val.val y.val.val ∈ R.val ↔ _
  rw [pair_coords M A x,pair_coords M A y]
  exact (hR a b c d ha hb hc hd).trans (maxLex_key (hA.mem ha) (hA.mem hb) (hA.mem hc) (hA.mem hd))

theorem square_owned_order_type (A : T) (hA : A.val.IsOrdinal) :
    ∃ R O F : T, (∀ a b c d : T, a.val ∈ A.val → b.val ∈ A.val → c.val ∈ A.val → d.val ∈ A.val →
    (ZFSet.pair (ZFSet.pair a.val b.val) (ZFSet.pair c.val d.val) ∈ R.val ↔
      MaxLex a.val b.val c.val d.val)) ∧ LiteralOrderType (square M A) R O F := by
  obtain ⟨R,hR⟩ := maxLex_relation_owned M A
  have spec := squareMaxLex_iff M A R hA hR
  have wf : WellFounded (LiteralRel (D:=square M A) R) :=
    Subrelation.wf (fun h => (spec _ _).1 h) (InvImage.wf (squareKey M A) wellFounded_lt)
  obtain ⟨O,F,hF⟩ := owned_literal_order_type M _ R wf
    (fun h₁ h₂ => (spec _ _).2 (lt_trans ((spec _ _).1 h₁) ((spec _ _).1 h₂)))
    (fun a b h => (lt_or_gt_of_ne (fun e => h (squareKey_inj M A hA e))).imp (spec a b).2 (spec b a).2)
  exact ⟨R,O,F,hR,hF⟩

#print axioms maxLex_relation_owned
#print axioms square_owned_order_type
end KYGroundModel.PriorOrdinalSquare

