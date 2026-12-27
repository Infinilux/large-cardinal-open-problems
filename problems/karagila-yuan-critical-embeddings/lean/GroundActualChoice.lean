import GroundChoiceSequences
import ChoicePool

namespace UniformSupportChoice.ActualNameBridge

open KYForcingNames
open KYGroundModel
universe u v
variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {H : ℕ → Subgroup G} {Γ : Set P}

def admittedBound (V : GroundArena P) (family a : Name P) : Prop :=
  nameRank a < nameRank family + 1 ∧ V.admits a

theorem admittedBucket_small (V : GroundArena P) (family : Name P)
    (H : ℕ → Subgroup G) (n : ℕ) :
    Small.{u} (bucket H child (admittedBound V family) n) := by
  let _ := rank_bucket_small (P := P) H (nameRank family + 1) n
  exact small_subset (s := bucket H child
    (fun a : Name P => nameRank a < nameRank family + 1) n)
    (fun _ h => ⟨h.1.1,h.2⟩)

theorem admitted_descendant (V : GroundArena P) {family a : Name P}
    (hV : V.admits family) (h : Relation.ReflTransGen child family a) : V.admits a := by
  induction h with
  | refl => exact hV
  | tail _ hc ih => exact V.subname ih hc

abbrev GroundFormula (V : GroundArena P) (family : Name P) (D : I → ZFSet.{u})
    (m : ℕ) := FormulaInterface H child (admittedBound V family) Γ (Name.val Γ)
      (fun i => {v | v ∈ D i}) m

noncomputable def hitName (top : P) (idx : I → ZFSet.{u}) {V : GroundArena P}
    {family : Name P} {D : I → ZFSet.{u}} {m : ℕ}
    (F : GroundFormula (H := H) (Γ := Γ) V family D m) (n : ℕ) : Name P :=
  actualSetName top idx (groundSlice (formulaSequence F.hit) n)

noncomputable def missName (top : P) (idx : I → ZFSet.{u}) {V : GroundArena P}
    {family : Name P} {D : I → ZFSet.{u}} {m : ℕ}
    (F : GroundFormula (H := H) (Γ := Γ) V family D m) (n : ℕ) : Name P :=
  actualSetName top idx (groundSlice (formulaSequence F.miss) n)

/-- Only *ground-coded* entry tables may be assembled. In particular the
first two predicates are not presumed to accept arbitrary ambient tables. -/
structure GroundCodeClosure (V : GroundArena P) (top : P) (idx : I → ZFSet.{u})
    (natIdx : ℕ → ZFSet.{u}) where
  setCode : Set (P × I) → Prop
  graphCode : Set (P × (I × Name P)) → Prop
  seqCode : Set (P × (ULift.{u} ℕ × Name P)) → Prop
  set_admitted : ∀ S, setCode S → V.admits (actualSetName top idx S)
  graph_admitted : ∀ (N : Set (P × (I × Name P))) [Small.{u} N],
    graphCode N → V.admits (actualGraphName top idx N)
  seq_admitted : ∀ a : ℕ → Name P, seqCode (seqTable top a) → V.admits (actualSeqName top natIdx a)

structure GroundChoiceTables {V : GroundArena P} {top : P} {idx : I → ZFSet.{u}}
    {natIdx : ℕ → ZFSet.{u}} (C : GroundCodeClosure V top idx natIdx)
    {family : Name P} {D : I → ZFSet.{u}} {m : ℕ}
    (F : GroundFormula (H := H) (Γ := Γ) V family D m) : Prop where
  hit : ∀ n, C.setCode (groundSlice (formulaSequence F.hit) n)
  miss : ∀ n, C.setCode (groundSlice (formulaSequence F.miss) n)
  missSeq : C.seqCode (seqTable top (missName top idx F))
  first : ∀ n, C.graphCode (choiceName Subtype.val (F.first n))

/-- The same internal U decides relative complements inside the actual
ground ordinal index set. Both arguments must be values of ground HS names. -/
structure WIndexedUltra (V : GroundArena P) (H : ℕ → Subgroup G) (Γ : Set P)
    (idx : I → ZFSet.{u}) (U : WType V (acceptable H) Γ) : Prop where
  proper : (∅ : ZFSet.{u}) ∉ U.val
  decide : ∀ A B : WType V (acceptable H) Γ,
    (∀ z ∈ A.val, ∃ i, idx i = z) →
    (∀ z, z ∈ B.val ↔ (∃ i, idx i = z) ∧ z ∉ A.val) →
    A.val ∈ U.val ∨ B.val ∈ U.val

/-- The large-domain step occurs using exactly the internal sequence of
miss subsets, not a sequence externally assembled from unrelated supports. -/
theorem some_ground_large_hit {V : GroundArena P} {top : P} (ht : top ∈ Γ)
    (htop : ∀ g : G, g • top = top) (hH : Antitone H)
    {idx : I → ZFSet.{u}} (hidx : Function.Injective idx) {natIdx : ℕ → ZFSet.{u}}
    (C : GroundCodeClosure V top idx natIdx)
    (U : WType V (acceptable H) Γ) (hU : WIndexedUltra V H Γ idx U)
    (hCC : WCountablyComplete V H Γ natIdx U)
    {family : Name P} {D : I → ZFSet.{u}} {m : ℕ}
    (F : GroundFormula (H := H) (Γ := Γ) V family D m) (T : GroundChoiceTables C F)
    (cover : ∀ i, ∃ n, i ∈ B H child (admittedBound V family)
      (Name.val Γ) (fun i => {v | v ∈ D i}) n) :
    ∃ n, Name.val Γ (hitName top idx F n) ∈ U.val := by
  have hitFixed (n : ℕ) : GroundFixedAt H m (groundSlice (formulaSequence F.hit) n) :=
    groundSlice_fixed (formulaSequence_fixed F.hit m F.hit_symm) n
  have missFixed (n : ℕ) : GroundFixedAt H m (groundSlice (formulaSequence F.miss) n) :=
    groundSlice_fixed (formulaSequence_fixed F.miss m F.miss_symm) n
  let a (n : ℕ) : WType V (acceptable H) Γ :=
    ⟨Name.val Γ (hitName top idx F n),hitName top idx F n,C.set_admitted _ (T.hit n),
      actualSetName_hs top htop idx ⟨m,hitFixed n⟩,rfl⟩
  let b (n : ℕ) : WType V (acceptable H) Γ :=
    ⟨Name.val Γ (missName top idx F n),missName top idx F n,C.set_admitted _ (T.miss n),
      actualSetName_hs top htop idx ⟨m,missFixed n⟩,rfl⟩
  have hitEval (n : ℕ) (i : I) :
      idx i ∈ (a n).val ↔ i ∈ B H child (admittedBound V family)
        (Name.val Γ) (fun i => {v | v ∈ D i}) n :=
    (actualSetName_val ht idx hidx _ i).trans (F.hit_truth n i)
  have missEval (n : ℕ) (i : I) :
      idx i ∈ (b n).val ↔ i ∉ B H child (admittedBound V family)
        (Name.val Γ) (fun i => {v | v ∈ D i}) n :=
    (actualSetName_val ht idx hidx _ i).trans (F.miss_truth n i)
  have hsubset (n : ℕ) (z : ZFSet.{u}) (hz : z ∈ (b n).val) :
      ∃ i, idx i = z := by
    obtain ⟨i,_,hi⟩ := (actualSetName_val_exact ht idx
      (groundSlice (formulaSequence F.miss) n) z).mp hz
    exact ⟨i,hi⟩
  have hsubsetHit (n : ℕ) (z : ZFSet.{u}) (hz : z ∈ (a n).val) :
      ∃ i, idx i = z := by
    obtain ⟨i,_,hi⟩ := (actualSetName_val_exact ht idx
      (groundSlice (formulaSequence F.hit) n) z).mp hz
    exact ⟨i,hi⟩
  have hcompl (n : ℕ) (z : ZFSet.{u}) :
      z ∈ (b n).val ↔ (∃ i, idx i = z) ∧ z ∉ (a n).val := by
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := hsubset n z hz
      exact ⟨⟨i,rfl⟩,fun hi => (missEval n i).mp hz ((hitEval n i).mp hi)⟩
    · rintro ⟨⟨i,rfl⟩,hz⟩
      exact (missEval n i).mpr (fun hi => hz ((hitEval n i).mpr hi))
  by_contra h
  have hb (n : ℕ) : (b n).val ∈ U.val := by
    rcases hU.decide (a n) (b n) (hsubsetHit n) (hcompl n) with hl|hl
    · exact (h ⟨n,hl⟩).elim
    · exact hl
  obtain ⟨L,hL,he⟩ := complete_uniform_actual_sequence V hH ht htop natIdx U hCC
    (missName top idx F) ⟨m,fun n => actualSetName_fixedAt top htop idx (missFixed n)⟩
    (fun n => actualSetName_hs top htop idx ⟨m,missFixed n⟩)
    (fun n => C.set_admitted _ (T.miss n)) (C.seq_admitted _ T.missSeq) hb
  have hzero : L.val = ∅ := by
    ext z
    constructor
    · intro hz
      have hall := (he z).mp hz
      obtain ⟨i,rfl⟩ := hsubset 0 z (hall 0)
      obtain ⟨n,hi⟩ := cover i
      exact ((missEval n i).mp (hall n) hi).elim
    · intro hz
      exact (ZFSet.notMem_empty z hz).elim
  exact hU.proper (hzero ▸ hL)

/-- Both outputs are elements of the same ground-admitted W as the
measure used for the exact countable sequence of miss subsets. -/
theorem ground_actual_u_choice {V : GroundArena P} {top : P} (ht : top ∈ Γ)
    (htop : ∀ g : G, g • top = top) (hH : Antitone H)
    {idx : I → ZFSet.{u}} (hidx : Function.Injective idx) {natIdx : ℕ → ZFSet.{u}}
    (C : GroundCodeClosure V top idx natIdx)
    (U : WType V (acceptable H) Γ) (hU : WIndexedUltra V H Γ idx U)
    (hCC : WCountablyComplete V H Γ natIdx U)
    {family : Name P} {D : I → ZFSet.{u}}
    (hfamily : V.admits family) (hHS : Name.HS (acceptable H) family)
    (hD : ∀ i, ∃ v, v ∈ D i)
    (hrows : ∀ i, ZFSet.pair (idx i) (D i) ∈ Name.val Γ family)
    {m : ℕ} (F : GroundFormula (H := H) (Γ := Γ) V family D m) (T : GroundChoiceTables C F) :
    ∃ S N : WType V (acceptable H) Γ, S.val ∈ U.val ∧
      (∀ i, idx i ∈ S.val ↔ ∃ v, ZFSet.pair (idx i) v ∈ N.val) ∧
      (∀ i v w, ZFSet.pair (idx i) v ∈ N.val → ZFSet.pair (idx i) w ∈ N.val → v = w) ∧
      (∀ i v, ZFSet.pair (idx i) v ∈ N.val → v ∈ D i) := by
  have hcover : ∀ i, ∃ a, admittedBound V family a ∧ HS H child a ∧ Name.val Γ a ∈ D i := by
    intro i
    obtain ⟨v,hv⟩ := hD i
    obtain ⟨a,ha,hval⟩ := val_family_member_descendant Γ (hrows i) hv
    refine ⟨a,⟨(nameRank_le_of_descendant ha).trans_lt (lt_add_one _),
      admitted_descendant V hfamily ha⟩,?_,hval.symm ▸ hv⟩
    exact fun b hb => (hs_child_iff family).mpr hHS b (ha.trans hb)
  obtain ⟨n,hlarge⟩ := some_ground_large_hit ht htop hH hidx C U hU hCC F T (cover_B hcover)
  let S := hitName top idx F n
  let e : bucket H child (admittedBound V family) n → Name P := Subtype.val
  let g := choiceName e (F.first n)
  let _ := admittedBucket_small V family H n
  let _ : Small.{u} g := small_choiceName e (F.first n)
  let N := actualGraphName top idx g
  have hS := actualSetName_hs top htop idx
    ⟨m,groundSlice_fixed (formulaSequence_fixed F.hit m F.hit_symm) n⟩
  have hg : ChoiceCodeHS H child g :=
    choiceName_hs hH e (fun j => j.property.2.2) (fun j => j.property.2.1)
      (F.first n) (F.first_symm n)
  refine ⟨⟨Name.val Γ S,S,C.set_admitted _ (T.hit n),hS,rfl⟩,
    ⟨Name.val Γ N,N,C.graph_admitted _ (T.first n),actualGraphName_hs hH top htop idx hg,rfl⟩,
    hlarge,?_,?_,?_⟩
  · intro i
    change idx i ∈ Name.val Γ (actualSetName top idx (groundSlice (formulaSequence F.hit) n)) ↔
      ∃ v, ZFSet.pair (idx i) v ∈ Name.val Γ (actualGraphName top idx g)
    simp only [actualSetName_val ht idx hidx,actualGraphName_val ht idx hidx]
    exact (F.hit_truth n i).trans (evalChoiceGraph_dom (F.first_truth n) i).symm
  · intro i v w hv hw
    change ZFSet.pair (idx i) v ∈ Name.val Γ (actualGraphName top idx g) at hv
    change ZFSet.pair (idx i) w ∈ Name.val Γ (actualGraphName top idx g) at hw
    rw [actualGraphName_val ht idx hidx] at hv hw
    exact evalChoiceGraph_functional (F.first_truth n) hv hw
  · intro i v hv
    change ZFSet.pair (idx i) v ∈ Name.val Γ (actualGraphName top idx g) at hv
    rw [actualGraphName_val ht idx hidx] at hv
    exact evalChoiceGraph_value (F.first_truth n) hv

#print axioms UniformSupportChoice.ActualNameBridge.some_ground_large_hit
#print axioms UniformSupportChoice.ActualNameBridge.ground_actual_u_choice

end UniformSupportChoice.ActualNameBridge

