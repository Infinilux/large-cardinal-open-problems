import KYPriorEastonAssembly
import KYGroundNatCheckTable

set_option maxHeartbeats 500000
set_option Elab.async false

/-! Exact block-fixation incidence table at true finite indices, and
absolute fixation of all natural tags under the prior-ground ultrapower. -/
namespace KYGroundModel.PriorEastonSupport
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonConditions (tuple hasTupleAt realize_hasTupleAt up5)
open KYGroundModel.PriorEastonTransport
open KYGroundModel.PriorEastonAssembly (bits zero)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.CriticalSentenceParts (omegaAt realize_omegaAt emptyAt realize_emptyAt)
open KYGroundModel.WBaseClosure (modelSep)
open KYFinalRank (ωSet natSet mem_ωSet)
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def blocksAt {n} (g k : Fin n) : Formula n :=
  .not (.ex (.ex (.ex (.ex (.ex ((Formula.mem 3 (up5 k)).and
    (hasTupleAt (up5 g) 4 3 2 1 0)))))))

def FixesBelow (g k : GroundType C) : Prop :=
  ¬ ∃ a n i d b : GroundType C, n.val ∈ k.val ∧ tuple a.val n.val i.val d.val b.val ∈ g.val

include M in
theorem realize_blocksAt {n} (g k : Fin n) (η : Fin n → GroundType C) :
    realize GroundMem (blocksAt g k) η ↔ FixesBelow C (η g) (η k) := by
  simp only [blocksAt,FixesBelow,realize,realize_hasTupleAt (M:=M),up5]
  rfl

theorem blocks_antitone {g k m : GroundType C} (hkm : k.val ⊆ m.val) (hm : FixesBelow C g m) :
    FixesBelow C g k := by
  rintro ⟨a,n,i,d,b,hn,ht⟩
  exact hm ⟨a,n,i,d,b,hkm hn,ht⟩

theorem blocks_zero (g : GroundType C) : FixesBelow C g (zero C M) := by
  rintro ⟨a,n,i,d,b,hn,ht⟩
  exact ZFSet.notMem_empty _ hn

def incidenceEntryAt {n} (z G W : Fin n) : Formula n :=
  .ex (.ex ((pairAt z.succ.succ 1 0).and
    ((Formula.mem 1 W.succ.succ).and ((Formula.mem 0 G.succ.succ).and (blocksAt 0 1)))))

def IncidenceEntry (z G W : GroundType C) : Prop :=
  ∃ k g : GroundType C, z.val = ZFSet.pair k.val g.val ∧
    k.val ∈ W.val ∧ g.val ∈ G.val ∧ FixesBelow C g k

include M in
theorem realize_incidenceEntryAt {n} (z G W : Fin n) (η : Fin n → GroundType C) :
    realize GroundMem (incidenceEntryAt z G W) η ↔ IncidenceEntry C (η z) (η G) (η W) := by
  simp only [incidenceEntryAt,IncidenceEntry,realize,ground_realize_pairAt C M,
    realize_blocksAt C (M:=M)]
  rfl

include M in
theorem incidence_table (G W : GroundType C) : ∃ S : GroundType C, ∀ z : GroundType C,
    z.val ∈ S.val ↔ IncidenceEntry C z G W := by
  let bound : GroundType C := ⟨ZFSet.prod W.val G.val,prod_ground C M W.property G.property⟩
  obtain ⟨S,hS⟩ := modelSep (n:=2) C M (incidenceEntryAt 0 1 2) ![G,W] bound
  refine ⟨S,fun z => ((hS z).trans (and_congr Iff.rfl
    (realize_incidenceEntryAt C (M:=M) 0 1 2 (extend z ![G,W])))).trans ⟨And.right,?_⟩⟩
  rintro ⟨k,g,he,hk,hg,hf⟩
  refine ⟨?_,k,g,he,hk,hg,hf⟩
  change z.val ∈ ZFSet.prod W.val G.val
  rw [he]
  exact ZFSet.pair_mem_prod.2 ⟨hk,hg⟩

def incidenceTableAt {n} (S G W : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 S.succ) (incidenceEntryAt 0 G.succ W.succ))

include M in
theorem realize_incidenceTableAt {n} (S G W : Fin n) (η : Fin n → GroundType C) :
    realize GroundMem (incidenceTableAt S G W) η ↔
      ∀ z : GroundType C, z.val ∈ (η S).val ↔ IncidenceEntry C z (η G) (η W) := by
  simp only [incidenceTableAt,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_incidenceEntryAt C (M:=M)]
  rfl

variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)
local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

theorem j_omega : (J Ω).val = ωSet := by
  have hs := (realize_omegaAt C (M:=M) (n:=1) 0 (fun _ => Ω)).2 hΩ
  have ht := (j_elementary M AC hΩ hΩK hU (omegaAt (n:=1) 0) (fun _ => Ω)).2 hs
  exact (realize_omegaAt V₁ (M:=Z₁) (n:=1) 0 (fun _ => J Ω)).1 ht

noncomputable def natTag (h : Ω.val = ωSet) (n : ℕ) : GroundType C :=
  ⟨natSet n,C.transitive (h.symm ▸ (mem_ωSet _).2 ⟨n,rfl⟩) Ω.property⟩

theorem j_nat : ∀ n : ℕ, (J (natTag C hΩ n)).val = natSet n := by
  intro n
  induction n with
  | zero =>
    have hz : (natTag C hΩ 0).val = ∅ := natSet_zero
    have hs := (realize_emptyAt C (n:=1) 0 (fun _ => natTag C hΩ 0)).2 hz
    have ht := (j_elementary M AC hΩ hΩK hU (emptyAt 0) (fun _ => natTag C hΩ 0)).2 hs
    exact ((realize_emptyAt V₁ (n:=1) 0 (fun _ => J (natTag C hΩ 0))).1 ht).trans natSet_zero.symm
  | succ n ih =>
    have hs := (realize_insertAt C 0 1 1 ![natTag C hΩ (n+1),natTag C hΩ n]).2 (natSet_succ n)
    have ht := (j_elementary M AC hΩ hΩK hU (insertAt 0 1 1)
      ![natTag C hΩ (n+1),natTag C hΩ n]).2 hs
    have he := (realize_insertAt V₁ 0 1 1
      (fun i => J (![natTag C hΩ (n+1),natTag C hΩ n] i))).1 ht
    change (J (natTag C hΩ (n+1))).val =
      insert (J (natTag C hΩ n)).val (J (natTag C hΩ n)).val at he
    rw [he,ih,←natSet_succ]

theorem j_zero_tag : (J (zero C M)).val = ∅ := by
  have he : zero C M = natTag C hΩ 0 := Subtype.ext natSet_zero.symm
  exact (congrArg (fun a => (J a).val) he).trans ((j_nat C M AC hΩ hΩK hU 0).trans natSet_zero)

theorem j_bit_tags : (J (bits C M)).val = (bits C M).val := by
  have h1 : natSet.{u} 1 = ({(∅ : ZFSet.{u})} : ZFSet.{u}) := by
    rw [show (1 : ℕ) = 0+1 from rfl,natSet_succ,natSet_zero]
    ext z
    simp
  have h2 : natSet.{u} 2 = (bits C M).val := by
    rw [show (2 : ℕ) = 1+1 from rfl,natSet_succ,h1]
    change insert ({(∅ : ZFSet.{u})} : ZFSet.{u}) {(∅ : ZFSet.{u})} =
      ({(∅ : ZFSet.{u}),{(∅ : ZFSet.{u})}} : ZFSet.{u})
    ext z
    rw [ZFSet.mem_insert_iff,ZFSet.mem_singleton,ZFSet.mem_pair,or_comm]
  have he : bits C M = natTag C hΩ 2 := Subtype.ext h2.symm
  exact (congrArg (fun a => (J a).val) he).trans ((j_nat C M AC hΩ hΩK hU 2).trans h2)

/-- Identical native block-fixation incidence in each literal coded model,
and exact preservation by the prior-ground j. This is a support table
identity; checking closure under multiplication is separate. -/
theorem paired_incidence (G : GroundType C) :
    ∃ S : GroundType C, ∃ S' : GroundType V₁,
      (∀ z : GroundType C, z.val ∈ S.val ↔ IncidenceEntry C z G Ω) ∧
      (∀ z : GroundType V₁, z.val ∈ S'.val ↔ IncidenceEntry V₁ z (J G) (J Ω)) ∧ J S = S' := by
  obtain ⟨S,hS⟩ := incidence_table C (M:=M) G Ω
  obtain ⟨S',hS'⟩ := incidence_table V₁ (M:=Z₁) (J G) (J Ω)
  have hs := (realize_incidenceTableAt C (M:=M) 0 1 2 ![S,G,Ω]).2 hS
  have ht := (j_elementary M AC hΩ hΩK hU (incidenceTableAt 0 1 2) ![S,G,Ω]).2 hs
  have hJS := (realize_incidenceTableAt V₁ (M:=Z₁) 0 1 2 (fun i => J (![S,G,Ω] i))).1 ht
  exact ⟨S,S',hS,hS',exact_set_unique V₁ (fun z => (hJS z).trans (hS' z).symm)⟩

#print axioms j_omega
#print axioms j_bit_tags
#print axioms paired_incidence
end KYGroundModel.PriorEastonSupport
