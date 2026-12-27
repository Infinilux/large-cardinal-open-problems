import KYUltrapowerSentence
import KYGroundRelationRecursion
import KYWBaseClosure
import KYGroundNatCheckTable

set_option maxHeartbeats 600000
set_option Elab.async false

/-! Intrinsic ordinal, regular-cutoff, and inaccessible/non-Mahlo stage
predicates for the prior transitive ground, in pure membership syntax. -/
namespace KYGroundModel.PriorEastonStages
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts
open KYGroundModel.GroundRelationRecursion (subsetsAt realize_subsetsAt)
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def bijAt {n} (F A B : Fin n) : Formula n :=
  .and (arrowAt F A B) (.and (ontoAt F A B) (oneToOneAt F A B))

structure Bij (F A B : T) : Prop where
  fn : GraphFunction F.val A.val B.val
  onto : ∀ y : T, y.val ∈ B.val → ∃ x : T, x.val ∈ A.val ∧ ZFSet.pair x.val y.val ∈ F.val
  one : ∀ x : T, x.val ∈ A.val → ∀ y : T, y.val ∈ A.val → ∀ z : T, z.val ∈ B.val →
    ZFSet.pair x.val z.val ∈ F.val ∧ ZFSet.pair y.val z.val ∈ F.val → x=y

include M in
theorem realize_bijAt {n} (F A B : Fin n) (ρ : Fin n → T) :
    realize GroundMem (bijAt F A B) ρ ↔ Bij C (ρ F) (ρ A) (ρ B) := by
  simp only [bijAt,realize,realize_arrowAt C M,ontoAt,oneToOneAt,
    realize_boundedAll C,realize_boundedEx C,Axioms.realize_imp,realize_pairMemAt C M]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.fn,h.onto,h.one⟩⟩

/-- Initial ordinal computed by the model's actual graphs. -/
def cardAt {n} (K : Fin n) : Formula n :=
  .and (ordinalAt K) (boundedAll K (.not (.ex (bijAt 0 1 K.succ.succ))))

def Cardinal (K : T) : Prop :=
  K.val.IsOrdinal ∧ ∀ α : T, α.val ∈ K.val → ¬ ∃ F : T, Bij C F α K

include M in
theorem realize_cardAt {n} (K : Fin n) (ρ : Fin n → T) :
    realize GroundMem (cardAt K) ρ ↔ Cardinal C (ρ K) := by
  simp only [cardAt,Cardinal,realize,realize_ordinalAt C,
    realize_boundedAll C,realize_bijAt (M:=M)]
  rfl

def cofinalGraphAt {n} (F A B : Fin n) : Formula n :=
  boundedAll B (boundedEx A.succ (boundedEx B.succ.succ
    ((pairMemAt F.succ.succ.succ 1 0).and (Axioms.disj (.mem 2 0) (.eq 2 0)))))

def CofinalGraph (F A B : T) : Prop :=
  ∀ z : T, z.val ∈ B.val → ∃ i r : T, i.val ∈ A.val ∧ r.val ∈ B.val ∧
    ZFSet.pair i.val r.val ∈ F.val ∧ (z.val ∈ r.val ∨ z=r)

include M in
theorem realize_cofinalGraphAt {n} (F A B : Fin n) (ρ : Fin n → T) :
    realize GroundMem (cofinalGraphAt F A B) ρ ↔ CofinalGraph C (ρ F) (ρ A) (ρ B) := by
  simp only [cofinalGraphAt,CofinalGraph,realize_boundedAll C,realize_boundedEx C,
    realize,realize_pairMemAt C M,Axioms.realize_disj]
  constructor
  · intro h z hz
    obtain ⟨i,hi,r,hr,he,hz'⟩ := h z hz
    exact ⟨i,r,hi,hr,he,hz'⟩
  · intro h z hz
    obtain ⟨i,r,hi,hr,he,hz'⟩ := h z hz
    exact ⟨i,hi,r,hr,he,hz'⟩

def regularAt {n} (B : Fin n) : Formula n :=
  .and (cardAt B) (boundedAll B (.not (.ex ((arrowAt 0 1 B.succ.succ).and
    (cofinalGraphAt 0 1 B.succ.succ)))))

def Regular (B : T) : Prop :=
  Cardinal C B ∧ ∀ A : T, A.val ∈ B.val → ¬ ∃ F : T,
    GraphFunction F.val A.val B.val ∧ CofinalGraph C F A B

include M in
theorem realize_regularAt {n} (B : Fin n) (ρ : Fin n → T) :
    realize GroundMem (regularAt B) ρ ↔ Regular C (ρ B) := by
  simp only [regularAt,Regular,realize,realize_cardAt (M:=M),realize_boundedAll C,
    realize_arrowAt C M,realize_cofinalGraphAt (M:=M)]
  rfl

def internalPowerAt {n} (a p : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 p.succ) (subsetsAt 0 a.succ))

def InternalPower (a p : T) : Prop :=
  ∀ z : T, z.val ∈ p.val ↔ z.val ⊆ a.val

theorem realize_internalPowerAt {n} (a p : Fin n) (ρ : Fin n → T) :
    realize GroundMem (internalPowerAt a p) ρ ↔ InternalPower C (ρ a) (ρ p) := by
  simp only [internalPowerAt,InternalPower,Axioms.realize_all,Axioms.realize_equiv,
    realize,realize_subsetsAt C]
  rfl

/-- The internal powerset of every smaller ordinal is bijective with some
strictly smaller ordinal. This is the strong-limit condition in ZFC. -/
def strongLimitAt {n} (B : Fin n) : Formula n :=
  boundedAll B (.ex (boundedEx B.succ.succ (.ex
    ((internalPowerAt 3 2).and ((cardAt 1).and (bijAt 0 2 1))))))

def StrongLimit (B : T) : Prop :=
  ∀ a : T, a.val ∈ B.val → ∃ p β f : T, InternalPower C a p ∧ β.val ∈ B.val ∧ Cardinal C β ∧ Bij C f p β

include M in
theorem realize_strongLimitAt {n} (B : Fin n) (ρ : Fin n → T) :
    realize GroundMem (strongLimitAt B) ρ ↔ StrongLimit C (ρ B) := by
  simp only [strongLimitAt,StrongLimit,realize_boundedAll C,realize_boundedEx C,
    realize,realize_internalPowerAt C,realize_cardAt (M:=M),realize_bijAt (M:=M)]
  constructor
  · intro h a ha
    obtain ⟨p,β,hβ,f,hp,hc,hf⟩ := h a ha
    exact ⟨p,β,f,hp,hβ,hc,hf⟩
  · intro h a ha
    obtain ⟨p,β,f,hp,hβ,hc,hf⟩ := h a ha
    exact ⟨p,β,hβ,f,hp,hc,hf⟩

def inaccessibleAt {n} (Ω B : Fin n) : Formula n :=
  .and (.mem Ω B) (.and (regularAt B) (strongLimitAt B))

def Inaccessible (Ω B : T) : Prop :=
  Ω.val ∈ B.val ∧ Regular C B ∧ StrongLimit C B

include M in
theorem realize_inaccessibleAt {n} (Ω B : Fin n) (ρ : Fin n → T) :
    realize GroundMem (inaccessibleAt Ω B) ρ ↔ Inaccessible C (ρ Ω) (ρ B) := by
  simp only [inaccessibleAt,Inaccessible,realize,realize_regularAt (M:=M),
    realize_strongLimitAt (M:=M)]
  rfl

def unboundedInAt {n} (S B : Fin n) : Formula n :=
  boundedAll B (boundedEx S.succ ((Formula.mem 1 0).and (.mem 0 B.succ.succ)))

def UnboundedIn (S B : T) : Prop :=
  ∀ x : T, x.val ∈ B.val → ∃ y : T, y.val ∈ S.val ∧ x.val ∈ y.val ∧ y.val ∈ B.val

theorem realize_unboundedInAt {n} (S B : Fin n) (ρ : Fin n → T) :
    realize GroundMem (unboundedInAt S B) ρ ↔ UnboundedIn C (ρ S) (ρ B) := by
  simp only [unboundedInAt,UnboundedIn,realize_boundedAll C,realize_boundedEx C,realize]
  rfl

def limitAt {n} (B : Fin n) : Formula n :=
  .and (.not (emptyAt B)) (unboundedInAt B B)

def Limit (B : T) : Prop := B.val ≠ ∅ ∧ UnboundedIn C B B

theorem realize_limitAt {n} (B : Fin n) (ρ : Fin n → T) :
    realize GroundMem (limitAt B) ρ ↔ Limit C (ρ B) := by
  simp only [limitAt,Limit,realize,realize_emptyAt C,realize_unboundedInAt C]

def clubAt {n} (S B : Fin n) : Formula n :=
  .and (subsetsAt S B) (.and (unboundedInAt S B)
    (boundedAll B (Axioms.imp (.and (limitAt 0) (unboundedInAt S.succ 0)) (.mem 0 S.succ))))

def Club (S B : T) : Prop :=
  S.val ⊆ B.val ∧ UnboundedIn C S B ∧ ∀ γ : T, γ.val ∈ B.val →
    Limit C γ ∧ UnboundedIn C S γ → γ.val ∈ S.val

theorem realize_clubAt {n} (S B : Fin n) (ρ : Fin n → T) :
    realize GroundMem (clubAt S B) ρ ↔ Club C (ρ S) (ρ B) := by
  simp only [clubAt,Club,realize,realize_subsetsAt C,realize_unboundedInAt C,
    realize_limitAt C,realize_boundedAll C,Axioms.realize_imp]
  rfl

def mahloAt {n} (Ω B : Fin n) : Formula n :=
  .and (inaccessibleAt Ω B)
    (Axioms.all (Axioms.imp (clubAt 0 B.succ) (boundedEx 0 (inaccessibleAt Ω.succ.succ 0))))

def Mahlo (Ω B : T) : Prop :=
  Inaccessible C Ω B ∧ ∀ S : T, Club C S B →
    ∃ a : T, a.val ∈ S.val ∧ Inaccessible C Ω a

include M in
theorem realize_mahloAt {n} (Ω B : Fin n) (ρ : Fin n → T) :
    realize GroundMem (mahloAt Ω B) ρ ↔ Mahlo C (ρ Ω) (ρ B) := by
  simp only [mahloAt,Mahlo,realize,realize_inaccessibleAt (M:=M),Axioms.realize_all,
    Axioms.realize_imp,realize_clubAt C,realize_boundedEx C]
  rfl

def activeAt {n} (Ω a : Fin n) : Formula n :=
  .and (inaccessibleAt Ω a) (.not (mahloAt Ω a))

def cutoffAt {n} (Ω a : Fin n) : Formula n :=
  .and (Axioms.disj (.eq Ω a) (.mem Ω a)) (regularAt a)

include M in
theorem actual_active_set (Ω K : T) : ∃ A : T, ∀ a : T,
    a.val ∈ A.val ↔ a.val ∈ K.val ∧ Inaccessible C Ω a ∧ ¬ Mahlo C Ω a := by
  obtain ⟨A,hA⟩ := modelSep (n:=1) C M (activeAt 1 0) (fun _ => Ω) K
  refine ⟨A,fun a => (hA a).trans (and_congr Iff.rfl ?_)⟩
  simp only [activeAt,realize,realize_inaccessibleAt (M:=M),realize_mahloAt (M:=M)]
  rfl

include M in
theorem actual_cutoff_set (Ω K : T) : ∃ Cutoff : T, ∀ a : T,
    a.val ∈ Cutoff.val ↔ (a.val ∈ K.val ∨ a=K) ∧
      (Ω=a ∨ Ω.val ∈ a.val) ∧ Regular C a := by
  let Tbar : T := ⟨insert K.val K.val,insert_ground C M K.property K.property⟩
  obtain ⟨A,hA⟩ := modelSep (n:=1) C M (cutoffAt 1 0) (fun _ => Ω) Tbar
  refine ⟨A,fun a => (hA a).trans (and_congr ?_ ?_)⟩
  · change a.val ∈ insert K.val K.val ↔ _
    exact ZFSet.mem_insert_iff.trans (or_comm.trans (or_congr Iff.rfl Subtype.ext_iff.symm))
  · simp only [cutoffAt,realize,Axioms.realize_disj,realize_regularAt (M:=M)]
    rfl

#print axioms actual_active_set
#print axioms actual_cutoff_set

def diagonalF : Formula 3 := .ex (.and (.mem 0 2)
  (.and (pairMemAt 3 0 1) (.not (.mem 1 0))))

include M in
/-- Internal Cantor diagonal, using the given prior model's exact Power
and Separation, rules out fitting P(a) bijectively into a smaller ordinal. -/
theorem not_bij_power_smaller {a p β F : T} (hp : InternalPower C a p)
    (hF : Bij C F p β) (hle : β.val ⊆ a.val) : False := by
  obtain ⟨S,hS⟩ := modelSep (n:=2) C M diagonalF ![p,F] β
  have read (x : T) : x.val ∈ S.val ↔ x.val ∈ β.val ∧
      ∃ y : T, y.val ∈ p.val ∧ ZFSet.pair y.val x.val ∈ F.val ∧ x.val ∉ y.val := by
    have h := hS x
    simp only [diagonalF,realize,realize_pairMemAt C M] at h
    exact h
  have hSub : S.val ⊆ a.val := by
    intro x hx
    exact hle (((read ⟨x,C.transitive hx S.property⟩).1 hx).1)
  have hSp := (hp S).2 hSub
  obtain ⟨x,hx,hpair⟩ := hF.fn.total S.val hSp
  let e : T := ⟨x,C.transitive hx β.property⟩
  have hNo : e.val ∉ S.val := by
    intro he
    obtain ⟨_,y,hy,hp',hn⟩ := (read e).1 he
    have heq := hF.one y hy S hSp e hx ⟨hp',hpair⟩
    exact hn (heq.symm ▸ he)
  exact hNo ((read e).2 ⟨hx,S,hSp,hpair,hNo⟩)

def succCardAt {n} (K a b : Fin n) : Formula n :=
  .and (.mem b K) (.and (cardAt b) (.and (.mem a b)
    (boundedAll b (.not ((cardAt 0).and (.mem a.succ 0))))))

def SuccCard (K a b : T) : Prop :=
  b.val ∈ K.val ∧ Cardinal C b ∧ a.val ∈ b.val ∧
    ∀ c : T, c.val ∈ b.val → ¬ (Cardinal C c ∧ a.val ∈ c.val)

include M in
theorem realize_succCardAt {n} (K a b : Fin n) (ρ : Fin n → T) :
    realize GroundMem (succCardAt K a b) ρ ↔ SuccCard C (ρ K) (ρ a) (ρ b) := by
  simp only [succCardAt,SuccCard,realize,realize_cardAt (M:=M),realize_boundedAll C]
  rfl

include M in
/-- Strong limit κ supplies a larger cardinal below itself by internal
Cantor; true ordinal well-foundedness selects the least such cardinal. -/
theorem successor_below (K a : T) (hKo : K.val.IsOrdinal) (hK : StrongLimit C K)
    (ha : a.val ∈ K.val) (hao : a.val.IsOrdinal) : ∃! b : T, SuccCard C K a b := by
  obtain ⟨p,β,F,hp,hβ,hβc,hF⟩ := hK a ha
  have haβ : a.val ∈ β.val := by
    rcases ZFSet.IsOrdinal.mem_trichotomous hao hβc.1 with h|he|h
    · exact h
    · exact (not_bij_power_smaller C M hp hF (fun z hz => he.symm ▸ hz)).elim
    · exact (not_bij_power_smaller C M hp hF (fun z hz => hao.isTransitive.mem_trans hz h)).elim
  let S : Set T := {b | b.val ∈ K.val ∧ Cardinal C b ∧ a.val ∈ b.val}
  obtain ⟨b,hb,hmin⟩ := (InvImage.wf (fun b : T => b.val) ZFSet.mem_wf).has_min
    S (show S.Nonempty from ⟨β,hβ,hβc,haβ⟩)
  have hbc : SuccCard C K a b := ⟨hb.1,hb.2.1,hb.2.2,fun c hc ⟨hcc,hac⟩ =>
    hmin c ⟨hKo.isTransitive.mem_trans hc hb.1,hcc,hac⟩ hc⟩
  refine ⟨b,hbc,?_⟩
  intro c hc
  rcases ZFSet.IsOrdinal.mem_trichotomous hc.2.1.1 hb.2.1.1 with h|h|h
  · exact (hbc.2.2.2 c h ⟨hc.2.1,hc.2.2.1⟩).elim
  · exact Subtype.ext h
  · exact (hc.2.2.2 b h ⟨hb.2.1,hb.2.2⟩).elim

def successorOutput : Formula 3 :=
  .ex (.and (pairAt 1 2 0) (succCardAt 3 2 0))

include M in
theorem realize_successorOutput (p a K : T) :
    realize GroundMem successorOutput (extend p (extend a (fun _ => K))) ↔
      ∃ b : T, p.val = ZFSet.pair a.val b.val ∧ SuccCard C K a b := by
  simp only [successorOutput,realize,ground_realize_pairAt C M,realize_succCardAt (M:=M)]
  rfl

include M in
/-- Actual successor-cardinal lookup graph for the exact active stage set.
Graph creation uses one internal Replacement instance, not an ambient
sequence of externally computed successor cardinals. -/
theorem actual_successor_table (Ω K A : T)
    (hK : Inaccessible C Ω K)
    (hA : ∀ a : T, a.val ∈ A.val → a.val ∈ K.val ∧ Inaccessible C Ω a) :
    ∃ L : T, GraphFunction L.val A.val K.val ∧
      ∀ a b : T, ZFSet.pair a.val b.val ∈ L.val ↔ a.val ∈ A.val ∧ SuccCard C K a b := by
  obtain ⟨L,hL,hmem⟩ := replace_ground_range C M A successorOutput (fun _ => K) (by
    intro a ha
    obtain ⟨b,hb,hu⟩ := successor_below C M K a hK.2.1.1.1 hK.2.2
      (hA a ha).1 (hA a ha).2.2.1.1.1
    let p : T := ⟨_,rawPair_ground C M a.property b.property⟩
    refine ⟨p,(realize_successorOutput C (M:=M) p a K).2 ⟨b,rfl,hb⟩,?_⟩
    intro q hq
    obtain ⟨b',he,hb'⟩ := (realize_successorOutput C (M:=M) q a K).1 hq
    exact Subtype.ext (he.trans (congrArg (fun x : T => ZFSet.pair a.val x.val) (hu b' hb'))))
  let R : T := ⟨L,hL⟩
  have exact (p : T) : p.val ∈ R.val ↔ ∃ a b : T, a.val ∈ A.val ∧
      p.val = ZFSet.pair a.val b.val ∧ SuccCard C K a b := by
    constructor
    · intro h
      obtain ⟨a,ha,hφ⟩ := (hmem p).1 h
      obtain ⟨b,he,hb⟩ := (realize_successorOutput C (M:=M) p a K).1 hφ
      exact ⟨a,b,ha,he,hb⟩
    · rintro ⟨a,b,ha,he,hb⟩
      exact (hmem p).2 ⟨a,ha,(realize_successorOutput C (M:=M) p a K).2 ⟨b,he,hb⟩⟩
  have edge (a b : T) : ZFSet.pair a.val b.val ∈ R.val ↔ a.val ∈ A.val ∧ SuccCard C K a b := by
    constructor
    · intro h
      obtain ⟨a',b',ha,he,hb⟩ := (exact ⟨_,C.transitive h R.property⟩).1 h
      obtain ⟨ha',hb'⟩ := ZFSet.pair_inj.1 he
      have hea : a=a' := Subtype.ext ha'
      have heb : b=b' := Subtype.ext hb'
      exact ⟨hea.symm ▸ ha,hea.symm ▸ heb.symm ▸ hb⟩
    · rintro ⟨ha,hb⟩
      exact (exact ⟨_,rawPair_ground C M a.property b.property⟩).2 ⟨a,b,ha,rfl,hb⟩
  refine ⟨R,⟨?_,?_,?_⟩,edge⟩
  · intro a ha
    let a' : T := ⟨a,C.transitive ha A.property⟩
    obtain ⟨b,hb,_⟩ := successor_below C M K a' hK.2.1.1.1 hK.2.2
      (hA a' ha).1 (hA a' ha).2.2.1.1.1
    exact ⟨b.val,hb.1,(edge a' b).2 ⟨ha,hb⟩⟩
  · intro p hp
    obtain ⟨a,b,ha,he,hb⟩ := (exact ⟨p,C.transitive hp R.property⟩).1 hp
    exact ⟨a.val,ha,b.val,hb.1,he⟩
  · intro a b c hb hc
    obtain ⟨ha,hbg⟩ := pair_components_ground C R.property hb
    obtain ⟨_,hcg⟩ := pair_components_ground C R.property hc
    let a' : T := ⟨a,ha⟩
    let b' : T := ⟨b,hbg⟩
    let c' : T := ⟨c,hcg⟩
    obtain ⟨haA,hb'⟩ := (edge a' b').1 hb
    obtain ⟨_,hc'⟩ := (edge a' c').1 hc
    obtain ⟨_,_,hu⟩ := successor_below C M K a' hK.2.1.1.1 hK.2.2
      (hA a' haA).1 (hA a' haA).2.2.1.1.1
    exact congrArg Subtype.val ((hu b' hb').trans (hu c' hc').symm)

#print axioms actual_successor_table

end KYGroundModel.PriorEastonStages
