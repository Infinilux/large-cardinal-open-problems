import KYPriorEastonStages

set_option maxHeartbeats 700000

/-! An admitted injection of an internal initial ordinal into a strictly
smaller ordinal is impossible.  This is a ground-internal
Cantor–Bernstein argument: the two required subsets and the reverse
bijection are obtained by actual Separation. -/
namespace KYGroundModel.PriorInternalInjection

open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open UltrapowerSentence CriticalSentenceParts PriorEastonStages
open GroundRelationRecursion (subsetsAt realize_subsetsAt)
open WBaseClosure (modelSep)
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def Injection (F A B : T) : Prop :=
  GraphFunction F.val A.val B.val ∧
    ∀ x : T, x.val∈A.val → ∀ y : T, y.val∈A.val → ∀ z : T, z.val∈B.val →
      ZFSet.pair x.val z.val∈F.val ∧ ZFSet.pair y.val z.val∈F.val → x=y

def closedAt {n} (S F A B : Fin n) : Formula n :=
  (subsetsAt S A).and
    ((boundedAll A (Axioms.imp (.not (.mem 0 B.succ)) (.mem 0 S.succ))).and
      (boundedAll S (boundedAll B.succ
        (Axioms.imp (pairMemAt F.succ.succ 1 0) (.mem 0 S.succ.succ)))))

def Closed (S F A B : T) : Prop :=
  S.val ⊆ A.val ∧
    (∀ x : T, x.val∈A.val → x.val∉B.val → x.val∈S.val) ∧
      ∀ x : T, x.val∈S.val → ∀ y : T, y.val∈B.val →
        ZFSet.pair x.val y.val∈F.val → y.val∈S.val

include M in
theorem realize_closedAt {n} (S F A B : Fin n) (ρ : Fin n → T) :
    realize GroundMem (closedAt S F A B) ρ ↔ Closed C (ρ S) (ρ F) (ρ A) (ρ B) := by
  simp only [closedAt,Closed,realize,realize_subsetsAt C,realize_boundedAll C,
    Axioms.realize_imp,realize_pairMemAt C M]
  rfl

def coreAt {n} (x F A B : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (closedAt 0 F.succ A.succ B.succ) (.mem x.succ 0))

include M in
theorem realize_coreAt {n} (x F A B : Fin n) (ρ : Fin n → T) :
    realize GroundMem (coreAt x F A B) ρ ↔
      ∀ S : T, Closed C S (ρ F) (ρ A) (ρ B) → (ρ x).val∈S.val := by
  simp only [coreAt,Axioms.realize_all,Axioms.realize_imp,realize_closedAt C M,realize]
  rfl

def stepAt {n} (x F S B : Fin n) : Formula n :=
  Axioms.disj (.not (.mem x B))
    (boundedEx S (pairMemAt F.succ 0 x.succ))

include M in
theorem realize_stepAt {n} (x F S B : Fin n) (ρ : Fin n → T) :
    realize GroundMem (stepAt x F S B) ρ ↔
      (ρ x).val∉(ρ B).val ∨ ∃ y : T, y.val∈(ρ S).val ∧
        ZFSet.pair y.val (ρ x).val ∈ (ρ F).val := by
  simp only [stepAt,Axioms.realize_disj,realize_boundedEx C,realize_pairMemAt C M,realize]
  rfl

include M in
theorem exists_core {F A B : T} (hBA : B.val ⊆ A.val) : ∃ S : T,
    Closed C S F A B ∧
      ∀ x : T, x.val∈S.val ↔ x.val∈A.val ∧
        (x.val∉B.val ∨ ∃ y : T, y.val∈S.val ∧ ZFSet.pair y.val x.val∈F.val) := by
  obtain ⟨S,hs⟩ := modelSep (n:=3) C M (coreAt 0 1 2 3) ![F,A,B] A
  have hs' (x : T) : x.val∈S.val ↔ x.val∈A.val ∧ ∀ U : T, Closed C U F A B → x.val∈U.val :=
    (hs x).trans (Iff.rfl.and (realize_coreAt C M 0 1 2 3 (extend x ![F,A,B])))
  have hclosed : Closed C S F A B := by
    refine ⟨fun x hx => ((hs' ⟨x,C.transitive hx S.property⟩).mp hx).1,?_ ,?_⟩
    · intro x hx hxB
      exact (hs' x).mpr ⟨hx,fun U hu => hu.2.1 x hx hxB⟩
    · intro x hx y hy hxy
      exact (hs' y).mpr ⟨hBA hy,fun U hu => hu.2.2 x (((hs' x).mp hx).2 U hu) y hy hxy⟩
  obtain ⟨Q,hq⟩ := modelSep (n:=3) C M (stepAt 0 1 2 3) ![F,S,B] A
  have hq' (x : T) : x.val∈Q.val ↔ x.val∈A.val ∧
      (x.val∉B.val ∨ ∃ y : T, y.val∈S.val ∧ ZFSet.pair y.val x.val ∈ F.val) :=
    (hq x).trans (Iff.rfl.and (realize_stepAt C M 0 1 2 3 (extend x ![F,S,B])))
  have sub (x : T) (hx : x.val∈Q.val) : x.val∈S.val := by
    obtain ⟨ha,h⟩ := (hq' x).mp hx
    rcases h with h | ⟨y,hy,hyx⟩
    · exact hclosed.2.1 x ha h
    · by_cases hb : x.val∈B.val
      · exact hclosed.2.2 y hy x hb hyx
      · exact hclosed.2.1 x ha hb
  have qclosed : Closed C Q F A B :=
    ⟨fun x hx => ((hq' ⟨x,C.transitive hx Q.property⟩).mp hx).1,
      fun x hx hxB => (hq' x).mpr ⟨hx,.inl hxB⟩,
      fun x hx y hy hxy => (hq' y).mpr ⟨hBA hy,.inr ⟨x,sub x hx,hxy⟩⟩⟩
  exact ⟨S,hclosed,fun x => ⟨fun h => (hq' x).mp (((hs' x).mp h).2 Q qclosed),
    fun h => sub x ((hq' x).mpr h)⟩⟩

def reverseAt {n} (p F S : Fin n) : Formula n :=
  .ex (.ex (.and (pairAt p.succ.succ 1 0)
    (Axioms.disj (.and (.mem 0 S.succ.succ) (pairMemAt F.succ.succ 0 1))
      (.and (.not (.mem 0 S.succ.succ)) (.eq 0 1)))))

include M in
theorem realize_reverseAt {n} (p F S : Fin n) (ρ : Fin n → T) :
    realize GroundMem (reverseAt p F S) ρ ↔
      ∃ x y : T, (ρ p).val=ZFSet.pair x.val y.val ∧
        ((y.val∈(ρ S).val ∧ ZFSet.pair y.val x.val ∈ (ρ F).val) ∨
          (y.val∉(ρ S).val ∧ y=x)) := by
  simp only [reverseAt,realize,Axioms.realize_disj,ground_realize_pairAt C M,
    realize_pairMemAt C M]
  rfl

include M in
/-- The reverse direction is an actual admitted bijection B → A. -/
theorem reverse_bijection {F A B : T} (hBA : B.val ⊆ A.val)
    (hF : Injection C F A B) : ∃ J : T, Bij C J B A := by
  obtain ⟨S,hclosed,hS⟩ := exists_core C M (F:=F) hBA
  let Bound : T := ⟨ZFSet.prod B.val A.val,prod_ground C M B.property A.property⟩
  obtain ⟨J,hj⟩ := modelSep (n:=2) C M (reverseAt 0 1 2) ![F,S] Bound
  have code (p : T) : p.val ∈ J.val ↔ p.val ∈ Bound.val ∧
      ∃ x y : T, p.val=ZFSet.pair x.val y.val ∧
        ((y.val∈S.val ∧ ZFSet.pair y.val x.val ∈ F.val) ∨ (y.val∉S.val ∧ y=x)) :=
    (hj p).trans (Iff.rfl.and (realize_reverseAt C M 0 1 2 (extend p ![F,S])))
  have edge (x y : T) : ZFSet.pair x.val y.val ∈ J.val ↔
      x.val∈B.val ∧ y.val∈A.val ∧
        ((y.val∈S.val ∧ ZFSet.pair y.val x.val ∈ F.val) ∨ (y.val∉S.val ∧ y=x)) := by
    let p : T := ⟨_,rawPair_ground C M x.property y.property⟩
    change p.val∈J.val ↔ _
    rw [code p]
    constructor
    · rintro ⟨hxy,x',y',h,h'⟩
      obtain ⟨hx,hy⟩ := ZFSet.pair_mem_prod.mp hxy
      obtain ⟨h₁,h₂⟩ := ZFSet.pair_injective h
      exact ⟨hx,hy,(Subtype.ext h₁ : x=x').symm ▸ (Subtype.ext h₂ : y=y').symm ▸ h'⟩
    · exact fun ⟨hx,hy,h⟩ => ⟨ZFSet.pair_mem_prod.mpr ⟨hx,hy⟩,x,y,rfl,h⟩
  refine ⟨J,⟨⟨?_,?_,?_⟩,?_ ,?_⟩⟩
  · intro x hx
    let x' : T := ⟨x,C.transitive hx B.property⟩
    by_cases hs : x∈S.val
    · rcases ((hS x').mp hs).2 with hn|⟨y,hy,hyx⟩
      · exact (hn hx).elim
      · exact ⟨y.val,hclosed.1 hy,(edge x' y).mpr ⟨hx,hclosed.1 hy,.inl ⟨hy,hyx⟩⟩⟩
    · exact ⟨x,hBA hx,(edge x' x').mpr ⟨hx,hBA hx,.inr ⟨hs,rfl⟩⟩⟩
  · intro p hp
    exact ZFSet.mem_prod.mp ((code ⟨p,C.transitive hp J.property⟩).mp hp).1
  · intro x y z hy hz
    obtain ⟨hx,hy'⟩ := ZFSet.pair_mem_prod.mp
      ((code ⟨_,C.transitive hy J.property⟩).mp hy).1
    obtain ⟨_,hz'⟩ := ZFSet.pair_mem_prod.mp
      ((code ⟨_,C.transitive hz J.property⟩).mp hz).1
    let x' : T := ⟨x,C.transitive hx B.property⟩
    let y' : T := ⟨y,C.transitive hy' A.property⟩
    let z' : T := ⟨z,C.transitive hz' A.property⟩
    rcases ((edge x' y').mp hy).2.2 with ⟨hys,hyx⟩|⟨hys,hye⟩
    · rcases ((edge x' z').mp hz).2.2 with ⟨_,hzx⟩|⟨hzs,hze⟩
      · exact congrArg Subtype.val (hF.2 y' hy' z' hz' x' hx ⟨hyx,hzx⟩)
      · exact (hzs (hze.symm ▸ hclosed.2.2 y' hys x' hx hyx)).elim
    · rcases ((edge x' z').mp hz).2.2 with ⟨hzs,hzx⟩|⟨_,hze⟩
      · exact (hys (hye.symm ▸ hclosed.2.2 z' hzs x' hx hzx)).elim
      · exact congrArg Subtype.val (hye.trans hze.symm)
  · intro y hy
    by_cases hs : y.val∈S.val
    · obtain ⟨x,hx,hyx⟩ := hF.1.total y.val hy
      let x' : T := ⟨x,C.transitive hx B.property⟩
      exact ⟨x',hx,(edge x' y).mpr ⟨hx,hy,.inl ⟨hs,hyx⟩⟩⟩
    · have hb : y.val∈B.val := by
        by_contra hn
        exact hs (hclosed.2.1 y hy hn)
      exact ⟨y,hb,(edge y y).mpr ⟨hb,hy,.inr ⟨hs,rfl⟩⟩⟩
  · intro x hx y hy z hz ⟨hxz,hyz⟩
    rcases ((edge x z).mp hxz).2.2 with ⟨hzs,hzx⟩|⟨hzs,hze⟩
    · rcases ((edge y z).mp hyz).2.2 with ⟨_,hzy⟩|⟨hn,_⟩
      · exact Subtype.ext (hF.1.single _ _ _ hzx hzy)
      · exact (hn hzs).elim
    · rcases ((edge y z).mp hyz).2.2 with ⟨h,_⟩|⟨_,hzy⟩
      · exact (hzs h).elim
      · exact hze.symm.trans hzy

include M in
theorem no_injection_to_member {A B F : T} (hA : Cardinal C A)
    (hB : B.val∈A.val) (hF : Injection C F A B) : False := by
  exact hA.2 B hB (reverse_bijection C M
    (fun _ hx => hA.1.isTransitive.mem_trans hx hB) hF)

#print axioms no_injection_to_member
#print axioms reverse_bijection

end
end KYGroundModel.PriorInternalInjection
