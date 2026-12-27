import KYGroundOmegaIteration
import KYGroundNatCheckTable
import KYWBaseClosure

set_option maxHeartbeats 600000
set_option Elab.async false

/-! Literal finite ordinal advancement through a genuine prior-ground
successor graph. This is ordinary ordinal addition by a natural, certified
inside the ground by a finite run. -/
namespace KYGroundModel.PriorOrdinalFinite
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.GroundOmegaIteration (natIndex initZero outputF outputF_correct)
open KYGroundModel.WBaseClosure (modelSep)
open KYFinalRank (ωSet natSet)
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def successorEntryF : Formula 1 :=
  .ex (.ex ((pairAt 2 1 0).and (insertAt 0 1 1)))

include M in
theorem realize_successorEntryF (p x y : T) (hp : p.val = ZFSet.pair x.val y.val) :
    realize GroundMem successorEntryF (fun _ => p) ↔ y.val = insert x.val x.val := by
  simp only [successorEntryF,realize,ground_realize_pairAt C M,realize_insertAt C]
  change (∃ x' y' : T, p.val = ZFSet.pair x'.val y'.val ∧ y'.val = insert x'.val x'.val) ↔ _
  constructor
  · rintro ⟨x',y',he,h⟩
    obtain ⟨hx,hy⟩ := ZFSet.pair_inj.1 (he.symm.trans hp)
    rwa [show x'=x from Subtype.ext hx,show y'=y from Subtype.ext hy] at h
  · exact fun h => ⟨x,y,hp,h⟩

include M in
theorem successor_graph (B : T) (hB : ∀ x : T, x.val ∈ B.val → insert x.val x.val ∈ B.val) :
    ∃ S : T, GraphFunction S.val B.val B.val ∧
      ∀ x y : T, ZFSet.pair x.val y.val ∈ S.val ↔
        x.val ∈ B.val ∧ y.val = insert x.val x.val := by
  let bound : T := ⟨ZFSet.prod B.val B.val,prod_ground C M B.property B.property⟩
  obtain ⟨S,hS⟩ := modelSep (n:=0) C M successorEntryF Fin.elim0 bound
  have h (x y : T) : ZFSet.pair x.val y.val ∈ S.val ↔ x.val ∈ B.val ∧ y.val = insert x.val x.val := by
    constructor
    · intro hs
      let p : T := ⟨_,C.transitive hs S.property⟩
      obtain ⟨hb,hφ⟩ := (hS p).1 hs
      have hb' : ZFSet.pair x.val y.val ∈ ZFSet.prod B.val B.val := hb
      exact ⟨(ZFSet.pair_mem_prod.1 hb').1,(realize_successorEntryF C (M:=M) p x y rfl).1
        (by simpa only [show extend p Fin.elim0 = (fun _ : Fin 1 => p) from
          funext (fun i => Fin.cases rfl (fun j => Fin.elim0 j) i)] using hφ)⟩
    · rintro ⟨hx,he⟩
      have hp : ZFSet.pair x.val y.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨hx,he.symm ▸ hB x hx⟩
      let p : T := ⟨_,C.transitive hp bound.property⟩
      exact (hS p).2 ⟨hp,by
        have hEq : extend p Fin.elim0 = (fun _ : Fin 1 => p) :=
          funext (fun i => Fin.cases rfl (fun j => Fin.elim0 j) i)
        rw [hEq]
        exact (realize_successorEntryF C (M:=M) p x y rfl).2 he⟩
  refine ⟨S,⟨?_,?_,?_⟩,h⟩
  · intro x hx
    let x' : T := ⟨x,C.transitive hx B.property⟩
    let y : T := ⟨insert x x,C.transitive (hB x' hx) B.property⟩
    exact ⟨y.val,hB x' hx,(h x' y).2 ⟨hx,rfl⟩⟩
  · intro p hp
    exact ZFSet.mem_prod.1 (((hS ⟨p,C.transitive hp S.property⟩).1 hp).1)
  · intro x y z hy hz
    have hY : ZFSet.pair x y ∈ ZFSet.prod B.val B.val :=
      ((hS ⟨_,C.transitive hy S.property⟩).1 hy).1
    have hZ : ZFSet.pair x z ∈ ZFSet.prod B.val B.val :=
      ((hS ⟨_,C.transitive hz S.property⟩).1 hz).1
    let x' : T := ⟨x,C.transitive (ZFSet.pair_mem_prod.1 hY).1 B.property⟩
    let y' : T := ⟨y,C.transitive (ZFSet.pair_mem_prod.1 hY).2 B.property⟩
    let z' : T := ⟨z,C.transitive (ZFSet.pair_mem_prod.1 hZ).2 B.property⟩
    exact ((h x' y').1 hy).2.trans ((h x' z').1 hz).2.symm

def finiteAdvanceAt {n} (S Zero a k y : Fin n) : Formula n :=
  .ex ((pairMemAt 0 k.succ y.succ).and
    (GroundOmegaIteration.runAt 0 S.succ a.succ Zero.succ k.succ))

include M in
theorem realize_finiteAdvanceAt {n} (S Zero a k y : Fin n) (η : Fin n → T) :
    realize GroundMem (finiteAdvanceAt S Zero a k y) η ↔ ∃ t : T,
      ZFSet.pair (η k).val (η y).val ∈ t.val ∧
      realize GroundMem (GroundOmegaIteration.runAt 0 S.succ a.succ Zero.succ k.succ) (extend t η) := by
  simp only [finiteAdvanceAt,realize,realize_pairMemAt C M]
  rfl

include M in
theorem realize_finite_start {B Ω S : T} (hΩ : Ω.val=ωSet)
    (f : ℕ → T) (hs : ∀ k, ZFSet.pair (f k).val (f (k+1)).val ∈ S.val)
    (hS : GraphFunction S.val B.val B.val) (k : ℕ) (y : T) :
    realize GroundMem (finiteAdvanceAt (n:=5) 0 1 2 3 4)
      ![S,initZero C M,f 0,natIndex Ω hΩ k,y] ↔ y=f k := by
  let i := natIndex Ω hΩ k
  let p : T := ⟨_,rawPair_ground C M i.property y.property⟩
  have exact := outputF_correct (M:=M) Ω hΩ f hs hS.single k p
  have bridge : realize GroundMem (finiteAdvanceAt (n:=5) 0 1 2 3 4)
       ![S,initZero C M,f 0,i,y] ↔
       realize GroundMem outputF (extend p (extend i ![S,f 0,initZero C M])) := by
    simp only [finiteAdvanceAt,outputF,realize,realize_pairMemAt C M,ground_realize_pairAt C M,
      GroundOmegaIteration.realize_runAt C (M:=M)]
    change (∃ t : T, ZFSet.pair (natSet k) y.val ∈ t.val ∧ _) ↔
      ∃ a t : T, ZFSet.pair (natSet k) y.val = ZFSet.pair (natSet k) a.val ∧
        ZFSet.pair (natSet k) a.val ∈ t.val ∧ _
    constructor
    · rintro ⟨t,hy,hr⟩
      exact ⟨y,t,rfl,hy,hr⟩
    · rintro ⟨a,t,he,ha,hr⟩
      have hEq : y=a := Subtype.ext (ZFSet.pair_inj.1 he).2
      subst a
      exact ⟨t,ha,hr⟩
  exact bridge.trans (exact.trans ⟨fun h => Subtype.ext (ZFSet.pair_inj.1 h).2,
    fun he => congrArg (fun x : T => ZFSet.pair (natSet k) x.val) he⟩)

open Ordinal

theorem finite_add_closed {α : Ordinal.{u}} (h : ∀ x<α, x+1<α)
    {a : Ordinal.{u}} (ha : a<α) : ∀ n : ℕ, a+(n : Ordinal.{u})<α := by
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero,add_zero] using ha
  | succ n ih => simpa only [Nat.cast_succ,add_assoc] using h (a+n) ih

include M in
theorem finite_ordinal_correct (Ω B S : T) (hΩ : Ω.val=ωSet) (α baseOrd : Ordinal.{u})
    (hB : B.val = α.toZFSet) (hbaseOrd : baseOrd<α) (hα : ∀ x<α, x+1<α)
    (hS : GraphFunction S.val B.val B.val)
    (hSExact : ∀ x y : T, ZFSet.pair x.val y.val ∈ S.val ↔
      x.val ∈ B.val ∧ y.val = insert x.val x.val) (k : ℕ) (y : T) :
    realize GroundMem (finiteAdvanceAt (n:=5) 0 1 2 3 4)
      ![S,initZero C M,⟨baseOrd.toZFSet,C.transitive (hB.symm ▸ toZFSet_mem_toZFSet_iff.2 hbaseOrd)
        B.property⟩,natIndex Ω hΩ k,y] ↔ y.val = (baseOrd+(k : Ordinal.{u})).toZFSet := by
  let f (n : ℕ) : T := ⟨(baseOrd + (n : Ordinal.{u})).toZFSet,C.transitive
    (hB.symm ▸ toZFSet_mem_toZFSet_iff.2 (finite_add_closed hα hbaseOrd n)) B.property⟩
  have hStep (n : ℕ) : ZFSet.pair (f n).val (f (n+1)).val ∈ S.val := by
    refine (hSExact _ _).2 ⟨hB.symm ▸ toZFSet_mem_toZFSet_iff.2 (finite_add_closed hα hbaseOrd n),?_⟩
    change (baseOrd + ((n+1 : ℕ) : Ordinal.{u})).toZFSet = _
    rw [Nat.cast_succ,←add_assoc,toZFSet_add_one]
  have h := realize_finite_start C (M:=M) hΩ f hStep hS k y
  have he : f 0 = (⟨baseOrd.toZFSet,C.transitive (hB.symm ▸ toZFSet_mem_toZFSet_iff.2 hbaseOrd) B.property⟩ : T) :=
    Subtype.ext (by simp only [f,Nat.cast_zero,add_zero])
  rw [he] at h
  exact h.trans Subtype.ext_iff


theorem relabel_finiteAdvance {n} (S Zero a k y : Fin n) :
    relabel ![S,Zero,a,k,y] (finiteAdvanceAt (n:=5) 0 1 2 3 4) = finiteAdvanceAt S Zero a k y := by
  rfl

theorem realize_finiteAdvance_env {n} (S Zero a k y : Fin n) (η : Fin n → T) :
    realize GroundMem (finiteAdvanceAt S Zero a k y) η ↔
      realize GroundMem (finiteAdvanceAt (n:=5) 0 1 2 3 4) ![η S,η Zero,η a,η k,η y] := by
  rw [←relabel_finiteAdvance,realize_relabel]
  have hEq : η ∘ ![S,Zero,a,k,y] = ![η S,η Zero,η a,η k,η y] := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun l => ?_) k
    refine Fin.cases rfl (fun m => ?_) l
    exact Fin.cases rfl (fun n => Fin.elim0 n) m
  rw [hEq]

#print axioms successor_graph
#print axioms finite_ordinal_correct
end KYGroundModel.PriorOrdinalFinite
