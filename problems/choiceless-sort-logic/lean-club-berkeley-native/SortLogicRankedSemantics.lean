import RankedWFTruth
import SortLogicAssignments
import ClubBerkeleySmallSyntax

/-!
Fixed-finite-level native satisfaction by nested ranked truth tables.
A state contains explicit node, assignment, syntax-edge and semantic
tables. A new-sort transition is a first-order definable (possibly
unbounded) relation between state/query pairs. At level n+1 it is
evaluated at a terminal node using the definable level-n satisfaction
predicate. The ordinary Boolean/quantifier recursion at every level
uses the actual RankedTruth construction. This generic framework does
not yet identify the expansion relation with Väänänen's exact new-sort
model extension or prove the whole source Q7.3.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable (hE : Extensional M) in
set_predicate SL_state_d / sl_state_m (s N As K rk Neg Con Ex WF Q Base SortNodes) in M using hE :=
  ⟪∃ payload t0 t1 t2 t3 t4 t5 t6 t7 t8 t9,
    kpair0_sat_l(s,payload,t0) ∧ kpair0_sat_l(t0,N,t1) ∧ kpair0_sat_l(t1,As,t2) ∧ kpair0_sat_l(t2,K,t3) ∧
    kpair0_sat_l(t3,rk,t4) ∧ kpair0_sat_l(t4,Neg,t5) ∧ kpair0_sat_l(t5,Con,t6) ∧
    kpair0_sat_l(t6,Ex,t7) ∧ kpair0_sat_l(t7,WF,t8) ∧ kpair0_sat_l(t8,Q,t9) ∧ kpair0_sat_l(t9,Base,SortNodes)⟫

/-- At a level-zero leaf only the actual atomic truth table matters.
At a successor sort level, an extra sort node is evaluated by an
unbounded first-order existential transition to a smaller-level
state/query pair. The two inputs of Expand are coded state/query pairs. -/
noncomputable def slAtomFormula {n d : Nat} (expand : BinarySchema n)
    (lower : Option (BinarySchema n)) (pars : Definitional.TermVector n d)
    (s Base SortNodes p a : Term d) : Formula 1 d :=
  match lower with
  | none => rd_entry0_m p a Base
  | some φ => .disj (rd_entry0_m p a Base) <|
      .conj (.mem p SortNodes) <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <|
        .conj (kpair0_m (.bound 4) p.weaken.weaken.weaken.weaken.weaken
          a.weaken.weaken.weaken.weaken.weaken) <|
        .conj (kpair0_m (.bound 3) s.weaken.weaken.weaken.weaken.weaken (.bound 4)) <|
        .conj (kpair0_m .newest (.bound 2) (.bound 1)) <|
        .conj (Formula.related expand pars.weaken.weaken.weaken.weaken.weaken (.bound 3) .newest)
          (Formula.related φ pars.weaken.weaken.weaken.weaken.weaken (.bound 2) (.bound 1))

@[simp] theorem sl_atom_freeClosed {n d : Nat} (expand : BinarySchema n)
    (lower : Option (BinarySchema n)) (pars : Definitional.TermVector n d)
    (s Base SortNodes p a : Term d)
    (hp : pars.FreeClosed) (hs : s.freeSupport=[]) (hB : Base.freeSupport=[])
    (hSort : SortNodes.freeSupport=[]) (hpn : p.freeSupport=[]) (ha : a.freeSupport=[]) :
    (slAtomFormula expand lower pars s Base SortNodes p a).FreeClosed := by
  cases lower <;> simp -implicitDefEqProofs [slAtomFormula,Definitional.Formula.FreeClosed,hp,hs,hB,hSort,hpn,ha]

def SLAtomSem {n : Nat} (expand : BinarySchema n)
    (lower : Option (BinarySchema n)) (ρ : Env M n)
    (s Base SortNodes p a : M.Domain) : Prop :=
  match lower with
  | none => Rd_entry_d p a Base
  | some φ => Rd_entry_d p a Base ∨ (M.mem p SortNodes ∧ ∃ q e s' q' e',
      KPair_d M q p a ∧ KPair_d M e s q ∧ KPair_d M e' s' q' ∧
        expand.denote ρ e e' ∧ φ.denote ρ s' q')

include Z in
theoremₛ sl_atom_read_l {n d : Nat} (expand : BinarySchema n)
    (lower : Option (BinarySchema n)) (pars : Definitional.TermVector n d)
    (s Base SortNodes p a : Term d) (ρ : Env M d) :
    Formula.satisfies ρ (slAtomFormula expand lower pars s Base SortNodes p a) ↔
      SLAtomSem expand lower (pars.evalEnv ρ) (s.eval ρ) (Base.eval ρ) (SortNodes.eval ρ) (p.eval ρ) (a.eval ρ) := by
  cases lower with
  | none => exact rd_entry0_sat_l Z.1 ..
  | some φ =>
    simp only [slAtomFormula,SLAtomSem,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_exists_iff,rd_entry0_sat_l Z.1,kpair0_sat_l Z.1,
      Formula.satisfies_related_iff,Definitional.TermVector.evalEnv_weaken,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
    rfl

noncomputable def slAtomSchema {n : Nat} (expand : BinarySchema n)
    (lower : Option (BinarySchema n)) : BinarySchema (n+3) where
  code := closedₛ slAtomFormula expand lower (Definitional.TermVector.boundParameters n 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

include Z in
theoremₛ sl_atom_schema_read_l {n : Nat} (expand : BinarySchema n)
    (lower : Option (BinarySchema n)) (ρ : Env M n) (s Base SortNodes p a : M.Domain) :
    (slAtomSchema expand lower).denote (((ρ.push s).push Base).push SortNodes) p a ↔
      SLAtomSem expand lower ρ s Base SortNodes p a := by
  simp only [slAtomSchema,schema_read,sl_atom_read_l Z,Definitional.TermVector.evalEnv_boundParameters_five,Definitional.Term.eval_newest]
  rfl

/-- Set-bounded atomic table construction also works at successor sort
levels, despite the unbounded quantifier in the leaf predicate. -/
theoremₛ sl_level_atom_exists_l {n : Nat} (expand : BinarySchema n)
    (lower : Option (BinarySchema n)) (ρ : Env M n) (s Base SortNodes N As : M.Domain) :
    ∃ At, M.IsSetRelation I At ∧ ∀ p a, Rd_entry_d p a At ↔
      M.mem p N ∧ M.mem a As ∧ SLAtomSem expand lower ρ s Base SortNodes p a := by
  obtain_dep ⟨At,hAt,read⟩ := RankedWFTruth.atom_table_relation_exists I Z
    (slAtomSchema expand lower) (((ρ.push s).push Base).push SortNodes) N As
  exact ⟨At,hAt,fun p a => (read p a).trans
    (and_congr_right fun _ => and_congr_right fun _ => sl_atom_schema_read_l Z expand lower ρ s Base SortNodes p a)⟩


omit Z in theorem sl_eval_params_nineteen {n : Nat} (ρ : Env M n)
    (s q N As K rk Neg Con Ex WF Q Base SortNodes p a At T x y : M.Domain) :
    (Definitional.TermVector.boundParameters n 19).evalEnv (((((((((((((((((((ρ.push s).push q).push N).push As).push K).push rk).push Neg).push Con).push Ex).push WF).push Q).push Base).push SortNodes).push p).push a).push At).push T).push x).push y) = ρ := by
  rw [Env.mk.injEq]
  constructor
  · funext entry
    simp [Definitional.TermVector.evalEnv,Definitional.TermVector.eval,
      Definitional.TermVector.boundParameters,Env.push,Definitional.Term.eval]
  · rfl

/-- A concrete first-order schema evaluating one level using the
already definable lower-level sort satisfaction relation. -/
noncomputable def slLevelSchema {n : Nat} (expand : BinarySchema n)
    (lower : Option (BinarySchema n)) : BinarySchema n where
  code := closedₛ
    .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <|
    .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <|
    .conj (sl_state_m (.bound 16) (.bound 14) (.bound 13) (.bound 12) (.bound 11)
      (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)) <|
    .conj (Formula.isOrdinal (.bound 12)) <|
    .conj (RankedWFTruth.syntax_m (𝒞:=kpair_convention_l) (.bound 14) (.bound 12) (.bound 11)
      (.bound 10) (.bound 9) (.bound 8) (.bound 7)) <|
    .conj (kpair0_m (.bound 15) (.bound 3) (.bound 2)) <|
    .conj (.mem (.bound 3) (.bound 14)) <| .conj (.mem (.bound 2) (.bound 13)) <|
    .conj (Formula.isRelation kpair_convention_l (.bound 1)) <|
    .conj (.forallE <| .forallE <| .iff
      (rd_entry0_m (.bound 1) .newest (.bound 3))
      (.conj (.mem (.bound 1) (.bound 16)) <|
        .conj (.mem .newest (.bound 15)) <|
        slAtomFormula expand lower (Definitional.TermVector.boundParameters n 19)
          (.bound 18) (.bound 7) (.bound 6) (.bound 1) .newest)) <|
    .conj (RankedWFTruth.truth_m (𝒞:=kpair_convention_l) (.bound 14) (.bound 1) (.bound 13)
      .newest (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6))
      (rd_entry0_m (.bound 3) (.bound 2) .newest)

def SLLevelSem {n : Nat} (expand : BinarySchema n) (lower : Option (BinarySchema n))
    (ρ : Env M n) (s q : M.Domain) : Prop :=
  ∃ N As K rk Neg Con Ex WF Q Base SortNodes p a At T,
    SL_state_d s N As K rk Neg Con Ex WF Q Base SortNodes ∧ M.IsOrdinal K ∧
    RankedWFTruth.Syntax_d I N K rk Neg Con Ex WF ∧ KPair_d M q p a ∧ M.mem p N ∧ M.mem a As ∧
    M.IsSetRelation I At ∧
    (∀ x y, Rd_entry_d x y At ↔ M.mem x N ∧ M.mem y As ∧
      SLAtomSem expand lower ρ s Base SortNodes x y) ∧
    RankedWFTruth.Truth_d I N At As T Neg Con Ex WF Q ∧ Rd_entry_d p a T

theoremₛ sl_level_schema_read_l {n : Nat} (expand : BinarySchema n)
    (lower : Option (BinarySchema n)) (ρ : Env M n) (s q : M.Domain) :
    (slLevelSchema expand lower).denote ρ s q ↔ SLLevelSem Z expand lower ρ s q := by
  simp only [slLevelSchema,schema_read,SLLevelSem,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,sl_state_sat_l Z.1,Formula.satisfies_isOrdinal_iff,
    RankedWFTruth.syntax_sat_l I Z.1,kpair0_sat_l Z.1,Formula.satisfies_mem_iff,
    Formula.satisfies_isRelation_iff I,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    rd_entry0_sat_l Z.1,sl_atom_read_l Z,sl_eval_params_nineteen,RankedWFTruth.truth_sat_l I,
    Definitional.Term.eval_newest]
  rfl

/-- Actual definable satisfaction at each fixed finite number of
unbounded sort transitions. No uniform truth predicate for arbitrary
internal n is used. -/
noncomputable def slSortSatSchema {n : Nat} (expand : BinarySchema n) :
    Nat → BinarySchema n
  | 0 => slLevelSchema expand none
  | k+1 => slLevelSchema expand (some (slSortSatSchema expand k))

theoremₛ sl_sort_sat_zero_l {n : Nat} (expand : BinarySchema n)
    (ρ : Env M n) (s q : M.Domain) :
    (slSortSatSchema expand 0).denote ρ s q ↔ SLLevelSem Z expand none ρ s q :=
  sl_level_schema_read_l Z expand none ρ s q

theoremₛ sl_sort_sat_succ_l {n : Nat} (expand : BinarySchema n) (k : Nat)
    (ρ : Env M n) (s q : M.Domain) :
    (slSortSatSchema expand (k+1)).denote ρ s q ↔
      SLLevelSem Z expand (some (slSortSatSchema expand k)) ρ s q :=
  sl_level_schema_read_l Z expand (some (slSortSatSchema expand k)) ρ s q

/-- Genuine truth tables exist for every well-ranked state, at every
finite sort level, by the native rank recursion and Separation of
the lower-level unbounded sort tests. -/
theoremₛ sl_level_truth_exists_l {n : Nat} (expand : BinarySchema n)
    (lower : Option (BinarySchema n)) (ρ : Env M n)
    {s N As K rk Neg Con Ex WF Q Base SortNodes : M.Domain}
    (hK : M.IsOrdinal K) (hSyn : RankedWFTruth.Syntax_d I N K rk Neg Con Ex WF) :
    ∃ At T, M.IsSetRelation I At ∧
      (∀ p a, Rd_entry_d p a At ↔ M.mem p N ∧ M.mem a As ∧
        SLAtomSem expand lower ρ s Base SortNodes p a) ∧
      RankedWFTruth.Truth_d I N At As T Neg Con Ex WF Q := by
  obtain_dep ⟨At,hAt,read⟩ := sl_level_atom_exists_l Z expand lower ρ s Base SortNodes N As
  obtain_dep ⟨T,hT⟩ := RankedWFTruth.truth_exists I Z hK hSyn (At:=At) (As:=As) (Q:=Q)
  exact ⟨At,T,hAt,read,hT⟩


include Z in
/-- State codes retain a separate payload containing the original
model and syntax data, in addition to the tables consumed by the
rank recursion. The expansion predicate can read this payload. -/
theoremₛ sl_state_payload_exists_l
    (payload N As K rk Neg Con Ex WF Q Base SortNodes : M.Domain) :
    ∃ s data, KPair_d M s payload data ∧ SL_state_d s N As K rk Neg Con Ex WF Q Base SortNodes := by
  obtain_dep ⟨t9,h9⟩ := (I).total Base SortNodes
  obtain_dep ⟨t8,h8⟩ := (I).total Q t9
  obtain_dep ⟨t7,h7⟩ := (I).total WF t8
  obtain_dep ⟨t6,h6⟩ := (I).total Ex t7
  obtain_dep ⟨t5,h5⟩ := (I).total Con t6
  obtain_dep ⟨t4,h4⟩ := (I).total Neg t5
  obtain_dep ⟨t3,h3⟩ := (I).total rk t4
  obtain_dep ⟨t2,h2⟩ := (I).total K t3
  obtain_dep ⟨t1,h1⟩ := (I).total As t2
  obtain_dep ⟨t0,h0⟩ := (I).total N t1
  obtain_dep ⟨s,hs⟩ := (I).total payload t0
  exact ⟨s,t0,hs,payload,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,hs,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

omit Z in theoremₛ sl_state_unique_l
    {s N As K rk Neg Con Ex WF Q Base SortNodes N' As' K' rk' Neg' Con' Ex' WF' Q' Base' SortNodes'}
    (h : SL_state_d (M:=M) s N As K rk Neg Con Ex WF Q Base SortNodes)
    (h' : SL_state_d (M:=M) s N' As' K' rk' Neg' Con' Ex' WF' Q' Base' SortNodes') :
    N=N' ∧ As=As' ∧ K=K' ∧ rk=rk' ∧ Neg=Neg' ∧ Con=Con' ∧ Ex=Ex' ∧ WF=WF' ∧ Q=Q' ∧
      Base=Base' ∧ SortNodes=SortNodes' := by
  obtain_dep ⟨m,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,hs,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  obtain_dep ⟨m',u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,hs',h0',h1',h2',h3',h4',h5',h6',h7',h8',h9'⟩ := h'
  obtain ⟨_,e0⟩ := kpair_injective_l M hs hs'
  subst u0
  obtain ⟨en,e1⟩ := kpair_injective_l M h0 h0'
  subst u1
  obtain ⟨ea,e2⟩ := kpair_injective_l M h1 h1'
  subst u2
  obtain ⟨ek,e3⟩ := kpair_injective_l M h2 h2'
  subst u3
  obtain ⟨er,e4⟩ := kpair_injective_l M h3 h3'
  subst u4
  obtain ⟨eg,e5⟩ := kpair_injective_l M h4 h4'
  subst u5
  obtain ⟨ec,e6⟩ := kpair_injective_l M h5 h5'
  subst u6
  obtain ⟨ee,e7⟩ := kpair_injective_l M h6 h6'
  subst u7
  obtain ⟨ew,e8⟩ := kpair_injective_l M h7 h7'
  subst u8
  obtain ⟨eq,e9⟩ := kpair_injective_l M h8 h8'
  subst u9
  obtain ⟨eb,es⟩ := kpair_injective_l M h9 h9'
  exact ⟨en,ea,ek,er,eg,ec,ee,ew,eq,eb,es⟩

/-- The recursive schema has exactly the truth of the real Tarski
table, independent of the chosen state decoding or recursion witness.
Both uniqueness arguments take place in the internal ZF model. -/
theoremₛ sl_level_truth_read_l {n : Nat} (expand : BinarySchema n)
    (lower : Option (BinarySchema n)) (ρ : Env M n)
    {s q N As K rk Neg Con Ex WF Q Base SortNodes p a At T : M.Domain}
    (state : SL_state_d s N As K rk Neg Con Ex WF Q Base SortNodes)
    (query : KPair_d M q p a) (hp : M.mem p N) (ha : M.mem a As)
    (hK : M.IsOrdinal K) (hSyn : RankedWFTruth.Syntax_d I N K rk Neg Con Ex WF)
    (hAt : M.IsSetRelation I At)
    (atom : ∀ x y, Rd_entry_d x y At ↔ M.mem x N ∧ M.mem y As ∧ SLAtomSem expand lower ρ s Base SortNodes x y)
    (truth : RankedWFTruth.Truth_d I N At As T Neg Con Ex WF Q) :
    (slLevelSchema expand lower).denote ρ s q ↔ Rd_entry_d p a T := by
  rw [sl_level_schema_read_l Z]
  constructor
  · rintro ⟨N',As',K',rk',Neg',Con',Ex',WF',Q',Base',Sort',p',a',At',T',state',hK',hSyn',query',
      hp',ha',hAt',atom',truth',true'⟩
    obtain ⟨eN,eAs,eK,erk,eNeg,eCon,eEx,eWF,eQ,eBase,eSort⟩ := sl_state_unique_l state state'
    subst N'; subst As'; subst K'; subst rk'; subst Neg'; subst Con'; subst Ex'; subst WF'; subst Q'
    subst Base'; subst Sort'
    obtain ⟨ep,ea⟩ := kpair_injective_l M query query'
    subst p'; subst a'
    have eqAt : At=At' := hAt.eq_of_pairMember_iff Z.1 hAt' (fun x y => (atom x y).trans (atom' x y).symm)
    subst At'
    exact (RankedWFTruth.truth_agree I Z hK hSyn truth truth' p hp a ha).mpr true'
  · intro h
    exact ⟨N,As,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes,p,a,At,T,state,hK,hSyn,query,hp,ha,hAt,atom,truth,h⟩

#print axioms sl_atom_schema_read_l
#print axioms sl_level_atom_exists_l
#print axioms sl_sort_sat_succ_l
#print axioms sl_level_truth_exists_l
#print axioms sl_state_payload_exists_l
#print axioms sl_level_truth_read_l
end YesMetaZFC.SetTheory.Internal
