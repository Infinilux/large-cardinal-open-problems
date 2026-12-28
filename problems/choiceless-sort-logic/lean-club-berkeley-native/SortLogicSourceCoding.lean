import SortLogicClubBerkeleyForwardFixed

/-! A canonical internal finite syntax alphabet. The fixed sort level
is the (external) finite parameter k indexing a first-order definition;
all models, sets of formulas, assignments, domains, and finite ordinary
syntax in the theorem are internal, with no standard-omega hypothesis.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

structure SLSourceCodes (M : Structure.{u}) where
  zero : M.Domain
  one : M.Domain
  two : M.Domain
  tn : M.Domain
  tc : M.Domain
  tx : M.Domain
  tw : M.Domain
  ts : M.Domain
  n0 : Num_d 0 zero
  n1 : Num_d 1 one
  n2 : Num_d 2 two
  n3 : Num_d 3 tn
  n4 : Num_d 4 tc
  n5 : Num_d 5 tx
  n6 : Num_d 6 tw
  n7 : Num_d 7 ts

theoremₛ sl_source_codes_exists_l : Nonempty (SLSourceCodes M) := by
  obtain_dep ⟨zero,n0⟩ := num_exists_l (ZF.modelsKP Z) 0
  obtain_dep ⟨one,n1⟩ := num_exists_l (ZF.modelsKP Z) 1
  obtain_dep ⟨two,n2⟩ := num_exists_l (ZF.modelsKP Z) 2
  obtain_dep ⟨tn,n3⟩ := num_exists_l (ZF.modelsKP Z) 3
  obtain_dep ⟨tc,n4⟩ := num_exists_l (ZF.modelsKP Z) 4
  obtain_dep ⟨tx,n5⟩ := num_exists_l (ZF.modelsKP Z) 5
  obtain_dep ⟨tw,n6⟩ := num_exists_l (ZF.modelsKP Z) 6
  obtain_dep ⟨ts,n7⟩ := num_exists_l (ZF.modelsKP Z) 7
  exact ⟨⟨zero,one,two,tn,tc,tx,tw,ts,n0,n1,n2,n3,n4,n5,n6,n7⟩⟩

theoremₛ sl_source_codes_mem_l (B : SLSourceCodes M) {ω} (hω : M.IsOmega ω) :
    M.mem B.zero ω ∧ M.mem B.one ω ∧ M.mem B.two ω ∧ M.mem B.tn ω ∧ M.mem B.tc ω ∧
    M.mem B.tx ω ∧ M.mem B.tw ω ∧ M.mem B.ts ω :=
  ⟨num_mem_l Z.1 hω B.n0,num_mem_l Z.1 hω B.n1,num_mem_l Z.1 hω B.n2,num_mem_l Z.1 hω B.n3,
   num_mem_l Z.1 hω B.n4,num_mem_l Z.1 hω B.n5,num_mem_l Z.1 hω B.n6,num_mem_l Z.1 hω B.n7⟩

theoremₛ sl_source_codes_two_l (B : SLSourceCodes M) (x : M.Domain) :
    M.mem x B.two ↔ x=B.zero ∨ x=B.one := by
  rw [num_members_l Z.1 B.n2]
  constructor
  · rintro ⟨i,hi⟩
    have hcase : i.val=0 ∨ i.val=1 := by omega
    rcases hcase with e|e
    · exact Or.inl (num_unique_l Z.1 (e ▸ hi) B.n0)
    · exact Or.inr (num_unique_l Z.1 (e ▸ hi) B.n1)
  · rintro (rfl|rfl)
    · exact ⟨0,B.n0⟩
    · exact ⟨1,B.n1⟩

theoremₛ sl_source_codes_distinct_l (B : SLSourceCodes M) :
    List.Nodup [B.zero,B.one,B.two,B.tn,B.tc,B.tx,B.tw,B.ts] := by
  have ne {i j x y} (a : Num_d i x) (b : Num_d j y) (hij : i≠j) : x≠y :=
    fun e => hij (num_injective_l (ZF.modelsKP Z) a (e.symm ▸ b))
  simp [List.nodup_cons,
    ne B.n0 B.n1 (by decide), ne B.n0 B.n2 (by decide), ne B.n0 B.n3 (by decide), ne B.n0 B.n4 (by decide), ne B.n0 B.n5 (by decide), ne B.n0 B.n6 (by decide), ne B.n0 B.n7 (by decide),
    ne B.n1 B.n2 (by decide), ne B.n1 B.n3 (by decide), ne B.n1 B.n4 (by decide), ne B.n1 B.n5 (by decide), ne B.n1 B.n6 (by decide), ne B.n1 B.n7 (by decide),
    ne B.n2 B.n3 (by decide), ne B.n2 B.n4 (by decide), ne B.n2 B.n5 (by decide), ne B.n2 B.n6 (by decide), ne B.n2 B.n7 (by decide),
    ne B.n3 B.n4 (by decide), ne B.n3 B.n5 (by decide), ne B.n3 B.n6 (by decide), ne B.n3 B.n7 (by decide),
    ne B.n4 B.n5 (by decide), ne B.n4 B.n6 (by decide), ne B.n4 B.n7 (by decide),
    ne B.n5 B.n6 (by decide), ne B.n5 B.n7 (by decide),
    ne B.n6 B.n7 (by decide)]

/-- The uniform chain-compactness statement for the actual fixed-level
normalized source logic. Relation type, designated sort and relation
label all vary; the vocabulary is quantified in CbChainCompact.
The standard finite tags are a coding convention, not an extra model
hypothesis. -/
def SLSourceCompact (B : SLSourceCodes M) (k : Nat) (ω lam : M.Domain) : Prop :=
  ∀ C Nbase Bbase sort d, CbClub lam C →
    ∃ μ, M.mem μ C ∧ M.IsInfiniteCardinal I ω μ ∧
      CbChainCompact slSourceTypeSchema (slSourceSatSchema k) slSourceLegalSchema
        (slSourceEnv ω B.zero B.one sort d Nbase Bbase B.zero B.one B.two B.tn B.tc B.tx B.tw B.ts) μ

/-- Every fixed-level source compactness assertion follows from club
Berkeleyness, for arbitrary designated relation type and naming. -/
theoremₛ sl_source_compact_of_berkeley_l (B : SLSourceCodes M) (k : Nat) {ω lam}
    (hω : M.IsOmega ω) (hCB : CbBerkeley Z ω lam) : SLSourceCompact Z B k ω lam := by
  intro C Nbase Bbase sort d hC
  have hm := sl_source_codes_mem_l Z B hω
  have hdiff : B.tx≠B.tw := fun e => (by decide : (5:Nat)≠6)
    (num_injective_l (ZF.modelsKP Z) B.n5 (e.symm ▸ B.n6))
  obtain_dep ⟨μ,hμC,uc,compact⟩ := sl_club_berkeley_sort_forward_fixed_l Z k
    (zero:=B.zero) (one:=B.one) (sort:=sort) (d:=d) (Nbase:=Nbase) (Bbase:=Bbase)
    hω hCB hC hm hdiff
  exact ⟨μ,hμC,⟨uc.1,ZF.exists_inclusionInjection Z I (uc.1.1.transitive ω uc.2)⟩,compact⟩

#print axioms sl_source_codes_exists_l
#print axioms sl_source_compact_of_berkeley_l
end YesMetaZFC.SetTheory.Internal
