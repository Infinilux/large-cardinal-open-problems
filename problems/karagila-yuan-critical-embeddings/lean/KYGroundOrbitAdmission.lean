
import KYGroundOrbitReplacement

/-! Ground root filtering and actual orbit-sequence admission. The only
non-syntactic input here is uniform internal definability of the one
guarded forcing predicate on its actual bounded code domain. -/
namespace KYGroundModel.GroundOrbit

open KYForcingNames KYForcingNames.Name GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open KYCohenNames.ChoiceTruth (tripleEnv)
open UniformSupportChoice.ActualNameBridge
open KYFinalRank (natSet ωSet mem_ωSet)
open Relation
open scoped Classical

universe u
variable {P G : Type u} [Preorder P] [Group G] [MulAction G P]

/-- A fixed ground-uniform table for the syntactic check codes of the
finite ordinals. This parameter is independent of forcing truth. -/
structure NatCheckTable (C : CodedGround P) (top : P) where
  table : GroundType C
  defined : ∀ n : ℕ, ∃ a, ZFSet.pair (natSet n) a ∈ table.val
  correct : ∀ (n : ℕ) a, ZFSet.pair (natSet n) a ∈ table.val →
    C.decode a = some (Name.check top (natSet n))

/-- Literal membership in the shifted-and-guarded root code. Notice
that the forcing clause uses r before translation; q≤p is imposed before
moving q and y by the same group element. -/
def GuardedRootBy (C : CodedGround P) (K : Subgroup G) (decides : P → Name P → Prop)
    (rootCode : ZFSet.{u}) (p : P) (t : ZFSet.{u}) : Prop :=
  ∃ (g : K) (q r : P) (a b : ZFSet.{u}) (y : Name P),
    t=ZFSet.pair (C.condCode ((g : G) • q)) b ∧
    CodeReach C rootCode a ∧ CodeReach C rootCode b ∧
    C.decode a=some y ∧ C.decode b=some ((g : G) • y) ∧ q≤r ∧ q≤p ∧
    decides r y

def GuardedRoot (C : CodedGround P) (K : Subgroup G) (pool : Set (Name P))
    (rootCode : ZFSet.{u}) (p : P) (E f η : Name P) (t : ZFSet.{u}) : Prop :=
  GuardedRootBy C K (fun r y => FirstOrder.Forces pool imageMemberF r (Fin.cons y (tripleEnv E f η)))
    rootCode p t

omit [Preorder P] in
theorem reach_mem_transitive_bound (C : CodedGround P)
    {root b B : ZFSet.{u}} (hB : B.IsTransitive) (hr : root∈B) (hb : CodeReach C root b) :
    b∈B := by
  induction hb with
  | refl => exact hr
  | @tail x y _ hedge ih =>
    obtain ⟨q,hq⟩ := hedge
    have h₁ : ({C.condCode q,y} : ZFSet.{u}) ∈ ZFSet.pair (C.condCode q) y :=
      ZFSet.mem_pair.mpr (Or.inr rfl)
    have h₂ : y ∈ ({C.condCode q,y} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inr rfl)
    exact hB.mem_trans h₂ (hB.mem_trans h₁ (hB.mem_trans hq ih))

/-- Full two-way match with the actual orbit entries. A single
transitive ground bound around the embedding graph suffices: the
support subgroup fixes that root, so translated descendants stay
within the same bound. -/
theorem orbitEntries_iff_guardedRootBy (C : CodedGround P) (D : RootCoding C)
    (nojunk : PowerNames.NoJunk C) (K : Subgroup G) (decides : P → Name P → Prop)
    {rootCode B : ZFSet.{u}} (hB : B.IsTransitive) (hrootB : rootCode∈B)
    (p : P) {E : Name P} (hroot : C.decode rootCode=some E)
    (fixE : ∀ g : K, (g : G) • E=E) (s : P) (v : Name P) :
    (s,v) ∈ (Name.glue K (descendantName E decides) p).entries ↔
      ∃ b∈B, C.decode b=some v ∧ GuardedRootBy C K decides rootCode p
        (ZFSet.pair (C.condCode s) b) := by
  rw [entries_glue]
  constructor
  · intro h
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp h
    rw [entries_smul] at hg
    obtain ⟨⟨q,y⟩,hq,he⟩ := hg
    obtain ⟨r,hr,hqr,hqp⟩ := mem_entries_restrict.mp hq
    have ⟨hdesc,hForced⟩ := (mem_entries_descendantName _ _ _ _).mp hr
    have hgDesc : (g : G) • y ∈ descendants E := (fixed_descendants (g : G) (fixE g)).mpr hdesc
    obtain ⟨a,ha,hReachA⟩ := reach_code C hroot (Relation.reflTransGen_swap.mpr hdesc)
    obtain ⟨b,hb,hReachB⟩ := reach_code C hroot (Relation.reflTransGen_swap.mpr hgDesc)
    have hp : (g : G) • q=s := congrArg Prod.fst he
    have hv : (g : G) • y=v := congrArg Prod.snd he
    exact ⟨b,reach_mem_transitive_bound C hB hrootB hReachB,hv ▸ hb,
      g,q,r,a,b,y,by rw [hp],hReachA,hReachB,ha,hb,hqr,hqp,hForced⟩
  · rintro ⟨b,_,hb,g,q,r,a,b',y,he,hReachA,_,ha,hy,hqr,hqp,hForced⟩
    obtain ⟨he₁,he₂⟩ := ZFSet.pair_injective he
    have hs : s=(g : G) • q := D.conditionInjective he₁
    have hv : (g : G) • y=v := by
      subst b'
      exact Option.some.inj (hy.symm.trans hb)
    obtain ⟨w,hw,hd⟩ := reach_decode C nojunk hroot hReachA
    have hdesc : y∈descendants E := by
      have heq : w=y := Option.some.inj (hw.symm.trans ha)
      change ReflTransGen Child y E
      exact heq ▸ Relation.reflTransGen_swap.mpr hd
    have hr : (r,y) ∈ (descendantName E decides).entries := by
      exact (mem_entries_descendantName _ _ _ _).mpr ⟨hdesc,hForced⟩
    apply Set.mem_iUnion.mpr
    refine ⟨g,?_⟩
    rw [entries_smul]
    exact ⟨(q,y),mem_entries_restrict.mpr ⟨r,hr,hqr,hqp⟩,Prod.ext hs.symm hv⟩

set_option maxHeartbeats 1600000 in
theorem orbitEntries_iff_guardedRoot (C : CodedGround P) (D : RootCoding C)
    (nojunk : PowerNames.NoJunk C) (K : Subgroup G) (pool : Set (Name P))
    {rootCode B : ZFSet.{u}} (hB : B.IsTransitive) (hrootB : rootCode∈B)
    (p : P) {E : Name P} (hroot : C.decode rootCode=some E)
    (fixE : ∀ g : K, (g : G) • E=E) (f η : Name P) (s : P) (v : Name P) :
    (s,v) ∈ (Name.glue K (nestedValueName pool E f η) p).entries ↔
      ∃ b∈B, C.decode b=some v ∧ GuardedRoot C K pool rootCode p E f η
        (ZFSet.pair (C.condCode s) b) :=
  orbitEntries_iff_guardedRootBy C D nojunk K
    (fun r y => FirstOrder.Forces pool imageMemberF r (Fin.cons y (tripleEnv E f η))) hB hrootB p hroot fixE s v

omit [Preorder P] in
theorem literalSeq_entries (p₀ : P) (z : ℕ → Name P) (p : P) (x : Name P) :
    (p,x) ∈ (actualSeqName p₀ natSet z).entries ↔
      p=p₀ ∧ ∃ n, x=kpairName p₀ (Name.check p₀ (natSet n)) (z n) := by
  simp only [actualSeqName,actualGraphName,Name.entries_ofEntries,graphEntries,seqTable]
  constructor
  · rintro ⟨_,⟨j,rfl⟩,he⟩
    exact ⟨(congrArg Prod.fst he).symm,j.down,(congrArg Prod.snd he).symm⟩
  · rintro ⟨rfl,n,rfl⟩
    exact ⟨_,⟨⟨n⟩,rfl⟩,rfl⟩

/-- The exact ambient guard must match one finite ground membership
formula on the product of condition codes with a ground transitive
bound. Ground Replacement, not external ω-closure, builds the single
root code of the final orbit sequence. -/
theorem orbitSeq_ground_of_guardFormulaBy
    (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (nojunk : PowerNames.NoJunk C) (K : Subgroup G) (decides : ℕ → P → Name P → Prop)
    (top p : P) (T : NatCheckTable C top) (hω : ωSet ∈ C.ground)
    {rootCode B : ZFSet.{u}} {E : Name P}
    (hroot : C.decode rootCode=some E) (hB : B.IsTransitive) (hrootB : rootCode∈B)
    (fixE : ∀ g : K, (g : G) • E=E) 
    {k : ℕ} (ρ : Fin k → GroundType C) (q tab bound : Fin k)
    (hq : (ρ q).val=C.condCode top) (htab : (ρ tab).val=T.table.val)
    (hbound : (ρ bound).val=ZFSet.prod D.conditionSet B) (test : Formula (k+2))
    (hTest : ∀ (n : ℕ) (i x : GroundType C), i.val=natSet n → x.val ∈ (ρ bound).val →
      (realize GroundMem test (extend x (extend i ρ)) ↔ GuardedRootBy C K (decides n) rootCode p x.val)) :
    C.arena.admits (actualSeqName top natSet
      (fun n => Name.glue K (descendantName E (decides n)) p)) := by
  let z (n : ℕ) := Name.glue K (descendantName E (decides n)) p
  have idxG (n : ℕ) : natSet n∈C.ground :=
    C.transitive ((mem_ωSet _).mpr ⟨n,rfl⟩) hω
  let j (n : ℕ) : GroundType C := ⟨natSet n,idxG n⟩
  let row (n : ℕ) := cutValue C ρ bound test (j n)
  have hrow (n : ℕ) : row n∈C.ground := cutValue_ground C M ρ bound test _
  have hEq n u : u∈row n ↔
      u∈ZFSet.prod D.conditionSet B ∧ GuardedRootBy C K (decides n) rootCode p u := by
    rw [show row n=cutValue C ρ bound test (j n) from rfl,cutValue,ZFSet.mem_sep]
    constructor
    · rintro ⟨hb,hg,hs⟩
      exact ⟨hbound ▸ hb,(hTest n (j n) ⟨u,hg⟩ rfl hb).mp hs⟩
    · rintro ⟨hb,hg⟩
      have hw : u∈(ρ bound).val := hbound.symm ▸ hb
      have hu := C.transitive hw (ρ bound).property
      exact ⟨hw,hu,(hTest n (j n) ⟨u,hu⟩ rfl hw).mpr hg⟩
  have rowDec (n : ℕ) : C.decode (row n)=some (z n) := by
    apply decode_literal_root C D (hrow n)
    · intro x hx
      obtain ⟨g,s,r,a,b,y,hex,_,_,_,hy,_,_,_⟩ := ((hEq n x).mp hx).2
      exact ⟨g.val • s,b,g.val • y,hex,hy⟩
    · intro s v
      refine (orbitEntries_iff_guardedRootBy C D nojunk K (decides n) hB hrootB p hroot fixE s v).trans ?_
      constructor
      · rintro ⟨b,hb,hdec,hguard⟩
        exact ⟨b,(hEq n _).mpr
          ⟨ZFSet.mem_prod.mpr ⟨_,D.conditionMem s,_,hb,rfl⟩,hguard⟩,hdec⟩
      · rintro ⟨b,hr,hb⟩
        obtain ⟨hrB,hguard⟩ := (hEq n _).mp hr
        obtain ⟨a,_,b',hb',he⟩ := ZFSet.mem_prod.mp hrB
        exact ⟨b,(ZFSet.pair_injective he).2.symm ▸ hb',hb,hguard⟩
  let R := cutOutput bound test
  let Φ := liftedEntryOutput q tab R
  have hexact (n : ℕ) (v : GroundType C) :
      realize GroundMem Φ (extend v (extend (j n) ρ)) ↔ ∃ a,
        ZFSet.pair (natSet n) a ∈ T.table.val ∧
          v.val=sequenceEntry (C.condCode top) a (row n) := by
    rw [show Φ=liftedEntryOutput q tab R from rfl,realize_liftedEntryOutput C M]
    constructor
    · rintro ⟨b,a,hbr,ha,hv⟩
      have he := (realize_cutOutput C ρ bound test (j n) b).mp hbr
      change b.val=row n at he
      exact ⟨a.val,htab ▸ ha,by rw [hv,hq,he]⟩
    · rintro ⟨a,ha,hv⟩
      have haG := (pair_components_ground C T.table.property ha).2
      exact ⟨⟨row n,hrow n⟩,⟨a,haG⟩,(realize_cutOutput C ρ bound test (j n) _).mpr rfl,
        htab.symm ▸ ha,hq.symm ▸ hv⟩
  have uniq (n : ℕ) : ∀ a b,
      ZFSet.pair (natSet n) a∈T.table.val → ZFSet.pair (natSet n) b∈T.table.val → a=b :=
    fun a b ha hb => PowerNames.decode_unique C nojunk a b _
      (T.correct n a ha) (T.correct n b hb)
  let Ω : GroundType C := ⟨ωSet,hω⟩
  obtain ⟨Y,hY,hmem⟩ := replace_ground_range C M Ω Φ ρ (by
    intro i hi
    obtain ⟨n,he⟩ := (mem_ωSet _).mp hi
    have hi' : i=j n := Subtype.ext he
    subst i
    obtain ⟨a,ha⟩ := T.defined n
    have haG := (pair_components_ground C T.table.property ha).2
    have hqG := C.transitive (D.conditionMem top) D.conditionGround
    let out : GroundType C := ⟨sequenceEntry (C.condCode top) a (row n),
      rawPair_ground C M hqG (kpairRoot_ground C M hqG haG (hrow n))⟩
    refine ⟨out,(hexact n out).mpr ⟨a,ha,rfl⟩,?_⟩
    intro u hu
    obtain ⟨b,hb,heU⟩ := (hexact n u).mp hu
    rw [uniq n b a hb ha] at heU
    exact Subtype.ext heU)
  have hYExact (u : ZFSet.{u}) : u∈Y ↔ ∃ n a,
      ZFSet.pair (natSet n) a ∈ T.table.val ∧
      u=sequenceEntry (C.condCode top) a (row n) := by
    constructor
    · intro hu
      obtain ⟨i,hi,hφ⟩ := (hmem ⟨u,C.transitive hu hY⟩).mp hu
      obtain ⟨n,hn⟩ := (mem_ωSet _).mp hi
      have hi' : i=j n := Subtype.ext hn
      subst i
      obtain ⟨a,ha,hua⟩ := (hexact n _).mp hφ
      exact ⟨n,a,ha,hua⟩
    · rintro ⟨n,a,ha,rfl⟩
      have haG := (pair_components_ground C T.table.property ha).2
      have hqG := C.transitive (D.conditionMem top) D.conditionGround
      let u : GroundType C := ⟨sequenceEntry (C.condCode top) a (row n),
        rawPair_ground C M hqG (kpairRoot_ground C M hqG haG (hrow n))⟩
      exact (hmem u).mpr ⟨j n,(mem_ωSet _).mpr ⟨n,rfl⟩,(hexact n u).mpr ⟨a,ha,rfl⟩⟩
  have entryDec (n : ℕ) (a : ZFSet.{u}) (ha : ZFSet.pair (natSet n) a∈T.table.val) :
      C.decode (kpairRootCode (C.condCode top) a (row n))=
        some (kpairName top (Name.check top (natSet n)) (z n)) :=
    decode_kpairRoot C M D top (pair_components_ground C T.table.property ha).2
      (hrow n) (T.correct n a ha) (rowDec n)
  refine ⟨Y,hY,decode_literal_root C D hY ?_ (actualSeqName top natSet z) ?_⟩
  · intro u hu
    obtain ⟨n,a,ha,he⟩ := (hYExact u).mp hu
    exact ⟨top,_,_,he,entryDec n a ha⟩
  · intro s v
    rw [literalSeq_entries]
    constructor
    · rintro ⟨rfl,n,rfl⟩
      obtain ⟨a,ha⟩ := T.defined n
      exact ⟨_,(hYExact _).mpr ⟨n,a,ha,rfl⟩,entryDec n a ha⟩
    · rintro ⟨b,hb,hv⟩
      obtain ⟨n,a,ha,he⟩ := (hYExact _).mp hb
      obtain ⟨hs,hbc⟩ := ZFSet.pair_injective he
      rw [hbc] at hv
      exact ⟨D.conditionInjective hs,n,Option.some.inj (hv.symm.trans (entryDec n a ha))⟩

set_option maxHeartbeats 1600000 in
theorem orbitSeq_ground_of_guardFormula
    (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (nojunk : PowerNames.NoJunk C) (K : Subgroup G) (pool : Set (Name P))
    (top p : P) (T : NatCheckTable C top) (hω : ωSet ∈ C.ground)
    {rootCode B : ZFSet.{u}} {E : Name P}
    (hroot : C.decode rootCode=some E) (hB : B.IsTransitive) (hrootB : rootCode∈B)
    (fixE : ∀ g : K, (g : G) • E=E) (f : ℕ → Name P) (η : Name P)
    {k : ℕ} (ρ : Fin k → GroundType C) (q tab bound : Fin k)
    (hq : (ρ q).val=C.condCode top) (htab : (ρ tab).val=T.table.val)
    (hbound : (ρ bound).val=ZFSet.prod D.conditionSet B) (test : Formula (k+2))
    (hTest : ∀ (n : ℕ) (i x : GroundType C), i.val=natSet n → x.val ∈ (ρ bound).val →
      (realize GroundMem test (extend x (extend i ρ)) ↔ GuardedRoot C K pool rootCode p E (f n) η x.val)) :
    C.arena.admits (actualSeqName top natSet
      (fun n => Name.glue K (nestedValueName pool E (f n) η) p)) :=
  orbitSeq_ground_of_guardFormulaBy C M D nojunk K
    (fun n r y => FirstOrder.Forces pool imageMemberF r (Fin.cons y (tripleEnv E (f n) η))) top p T hω hroot hB hrootB fixE
    ρ q tab bound hq htab hbound test hTest

#print axioms KYGroundModel.GroundOrbit.orbitEntries_iff_guardedRootBy
#print axioms KYGroundModel.GroundOrbit.orbitSeq_ground_of_guardFormulaBy
#print axioms KYGroundModel.GroundOrbit.orbitEntries_iff_guardedRoot
#print axioms KYGroundModel.GroundOrbit.orbitSeq_ground_of_guardFormula
end KYGroundModel.GroundOrbit

