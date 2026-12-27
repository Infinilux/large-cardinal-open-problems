
import KYGroundNatCheckTable

/-! The guard formula decomposed into hereditary reachability, ordinary
ground action/order graph lookups, and the forcing bit. This does not
derive internal forcing recursion merely from external truth. -/
namespace KYGroundModel.GroundOrbit

open KYForcingNames KYForcingNames.Name GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open KYCohenNames.ChoiceTruth (tripleEnv)
open KYFinalRank (natSet)
open UniformSupportChoice.ActualNameBridge (actualSeqName)
open scoped Classical

universe u
variable {P G : Type u} [Preorder P] [Group G] [MulAction G P]

def tripleMemAt {n : ℕ} (t a b c : Fin n) : Formula n :=
  .ex (.and (pairAt 0 b.succ c.succ) (pairMemAt t.succ a.succ 0))

omit [Preorder P] in
theorem realize_tripleMemAt (C : CodedGround P) (M : GroundModelZF C)
    {n : ℕ} (t a b c : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (tripleMemAt t a b c) ρ ↔
      ZFSet.pair (ρ a).val (ZFSet.pair (ρ b).val (ρ c).val) ∈ (ρ t).val := by
  simp only [tripleMemAt,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
  change (∃ z : GroundType C, z.val=ZFSet.pair (ρ b).val (ρ c).val ∧
    ZFSet.pair (ρ a).val z.val∈(ρ t).val) ↔ _
  constructor
  · rintro ⟨z,hz,h⟩
    exact hz ▸ h
  · intro h
    exact ⟨⟨_,rawPair_ground C M (ρ b).property (ρ c).property⟩,rfl,h⟩

structure GuardActionTables (C : CodedGround P) (D : RootCoding C) (K : Subgroup G)
    (root : GroundType C) where
  conditions_exact : ∀ c ∈ D.conditionSet, ∃ q, C.condCode q=c
  groups : GroundType C
  groupCode : K → GroundType C
  groupMem : ∀ g, (groupCode g).val∈groups.val
  groupExact : ∀ c ∈ groups.val, ∃ g, (groupCode g).val=c
  orderGraph : GroundType C
  ord : ∀ q r, ZFSet.pair (C.condCode q) (C.condCode r)∈orderGraph.val ↔ q≤r
  condAction : GroundType C
  actsP : ∀ (g : K) q s, ZFSet.pair (groupCode g).val
    (ZFSet.pair (C.condCode q) (C.condCode s))∈condAction.val ↔ (g.val : G) • q=s
  nameAction : GroundType C
  actsName : ∀ (g : K) a b {x y : Name P}, CodeReach C root.val a → CodeReach C root.val b →
    C.decode a=some x → C.decode b=some y →
    (ZFSet.pair (groupCode g).val (ZFSet.pair a b)∈nameAction.val ↔ (g.val : G) • x=y)
structure TestGuardTables (C : CodedGround P) (D : RootCoding C) (K : Subgroup G)
    (root : GroundType C) (decides : ℕ → P → Name P → Prop)
    extends GuardActionTables C D K root where
  forcingGraph : GroundType C
  forcesExact : ∀ n r a {y : Name P}, CodeReach C root.val a → C.decode a=some y →
    (ZFSet.pair (natSet n) (ZFSet.pair (C.condCode r) a)∈forcingGraph.val ↔ decides n r y)

abbrev GuardTables (C : CodedGround P) (D : RootCoding C) (K : Subgroup G)
    (pool : Set (Name P)) (root : GroundType C) (_p : P) (E : Name P)
    (f : ℕ → Name P) (η : Name P) :=
  TestGuardTables C D K root
    (fun n r y => FirstOrder.Forces pool imageMemberF r (Fin.cons y (tripleEnv E (f n) η)))

/-- Variable layout before binding: candidate, block number,
conditions, subgroup, root, guard, order, condition action, name
action, forcing table. After the six existential binders the layout
starts with translated condition, translated child, original child,
forcing condition, guarded strengthening, group element. -/
def guardTableFormula : Formula 10 :=
  .ex (.ex (.ex (.ex (.ex (.ex (
    .and (.mem 5 9)
    (.and (.mem 4 8) (.and (.mem 3 8) (.and (.mem 0 8)
    (.and (reachAt 10 2 8) (.and (reachAt 10 1 8)
    (.and (pairAt 6 0 1)
    (.and (tripleMemAt 13 5 4 0)
    (.and (tripleMemAt 14 5 2 1)
    (.and (pairMemAt 12 4 3)
    (.and (pairMemAt 12 4 11) (tripleMemAt 15 7 3 2)))))))))))))))))

def guardParamsBy (C : CodedGround P) (D : RootCoding C) {K : Subgroup G}
    {root : GroundType C} {decides : ℕ → P → Name P → Prop}
    (p : P) (S : TestGuardTables C D K root decides) :
    Fin 8 → GroundType C :=
  ![⟨D.conditionSet,D.conditionGround⟩,S.groups,root,
    ⟨C.condCode p,C.transitive (D.conditionMem p) D.conditionGround⟩,
    S.orderGraph,S.condAction,S.nameAction,S.forcingGraph]

omit [Preorder P] in
private theorem guardReach (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    {n : ℕ} (root a cond : Fin n) (ρ : Fin n → GroundType C)
    (hc : (ρ cond).val=D.conditionSet) (he : ∀ x∈D.conditionSet, ∃ p, C.condCode p=x) :
    realize GroundMem (reachAt root a cond) ρ ↔ CodeReach C (ρ root).val (ρ a).val :=
  realize_reachAt C M root a cond ρ (fun p => hc.symm ▸ D.conditionMem p) (fun _ h => he _ (hc ▸ h))

theorem realize_guardTableFormulaBy (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (nojunk : PowerNames.NoJunk C) {K : Subgroup G}
    {root : GroundType C} (p : P) {E : Name P}
    {decides : ℕ → P → Name P → Prop} (S : TestGuardTables C D K root decides)
    (hroot : C.decode root.val=some E)
    (n : ℕ) (i t : GroundType C) (hi : i.val=natSet n) :
    realize GroundMem guardTableFormula (extend t (extend i (guardParamsBy C D p S))) ↔
      GuardedRootBy C K (decides n) root.val p t.val := by
  have shape :
      realize GroundMem guardTableFormula (extend t (extend i (guardParamsBy C D p S))) ↔
      ∃ g q r a b s : GroundType C, g.val ∈ S.groups.val ∧ q.val∈D.conditionSet ∧
        r.val∈D.conditionSet ∧ s.val∈D.conditionSet ∧
        CodeReach C root.val a.val ∧ CodeReach C root.val b.val ∧
        t.val=ZFSet.pair s.val b.val ∧
        ZFSet.pair g.val (ZFSet.pair q.val s.val)∈S.condAction.val ∧
        ZFSet.pair g.val (ZFSet.pair a.val b.val)∈S.nameAction.val ∧
        ZFSet.pair q.val r.val∈S.orderGraph.val ∧
        ZFSet.pair q.val (C.condCode p)∈S.orderGraph.val ∧
        ZFSet.pair i.val (ZFSet.pair r.val a.val)∈S.forcingGraph.val := by
    simp only [guardTableFormula,realize,realize_pairMemAt C M,ground_realize_pairAt C M,
      realize_tripleMemAt C M]
    apply exists_congr; intro g
    apply exists_congr; intro q
    apply exists_congr; intro r
    apply exists_congr; intro a
    apply exists_congr; intro b
    apply exists_congr; intro s
    refine Iff.rfl.and (Iff.rfl.and (Iff.rfl.and (Iff.rfl.and (Iff.and ?_ (Iff.and ?_ Iff.rfl)))))
    · exact guardReach C M D 10 2 8 _ rfl S.conditions_exact
    · exact guardReach C M D 10 1 8 _ rfl S.conditions_exact
  rw [shape,hi]
  constructor
  · rintro ⟨g,q,r,a,b,s,hg,hq,hr,hs,ha,hb,ht,hActionP,hActionN,hqr,hqp,hF⟩
    obtain ⟨g₀,hg₀⟩ := S.groupExact g.val hg
    obtain ⟨q₀,hq₀⟩ := S.conditions_exact q.val hq
    obtain ⟨r₀,hr₀⟩ := S.conditions_exact r.val hr
    obtain ⟨s₀,hs₀⟩ := S.conditions_exact s.val hs
    obtain ⟨x,hx,_⟩ := reach_decode C nojunk hroot ha
    obtain ⟨y,hy,_⟩ := reach_decode C nojunk hroot hb
    rw [←hg₀,←hq₀,←hs₀] at hActionP
    rw [←hg₀] at hActionN
    rw [←hq₀,←hr₀] at hqr
    rw [←hq₀] at hqp
    rw [←hr₀] at hF
    have hP := (S.actsP g₀ q₀ s₀).mp hActionP
    have hN := (S.actsName g₀ _ _ ha hb hx hy).mp hActionN
    exact ⟨g₀,q₀,r₀,a.val,b.val,x,by rw [ht,hP,hs₀],ha,hb,hx,hN.symm ▸ hy,
      (S.ord q₀ r₀).mp hqr,(S.ord q₀ p).mp hqp,(S.forcesExact n r₀ _ ha hx).mp hF⟩
  · rintro ⟨g,q,r,a,b,y,ht,ha,hb,hay,hby,hqr,hqp,hF⟩
    have aq (s : P) : C.condCode s∈C.ground :=
      C.transitive (D.conditionMem s) D.conditionGround
    exact ⟨S.groupCode g,⟨C.condCode q,aq q⟩,⟨C.condCode r,aq r⟩,
      ⟨a,reach_ground C root.property ha⟩,⟨b,reach_ground C root.property hb⟩,
      ⟨C.condCode (g.val • q),aq (g.val • q)⟩,
      S.groupMem g,D.conditionMem q,D.conditionMem r,D.conditionMem _,ha,hb,ht,
      (S.actsP g q _).mpr rfl,(S.actsName g a b ha hb hay hby).mpr rfl,
      (S.ord q r).mpr hqr,(S.ord q p).mpr hqp,(S.forcesExact n r a ha hay).mpr hF⟩

set_option maxHeartbeats 1600000 in
theorem realize_guardTableFormula (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (nojunk : PowerNames.NoJunk C) {K : Subgroup G} {pool : Set (Name P)}
    {root : GroundType C} {p : P} {E : Name P}
    {f : ℕ → Name P} {η : Name P} (S : GuardTables C D K pool root p E f η)
    (hroot : C.decode root.val=some E)
    (n : ℕ) (i t : GroundType C) (hi : i.val=natSet n) :
    realize GroundMem guardTableFormula (extend t (extend i (guardParamsBy C D p S))) ↔
      GuardedRoot C K pool root.val p E (f n) η t.val :=
  realize_guardTableFormulaBy C M D nojunk p
    (decides := fun j r y => FirstOrder.Forces pool imageMemberF r (Fin.cons y (tripleEnv E (f j) η)))
    S hroot n i t hi

private def guardLift : Fin 10 → Fin 12 :=
  Fin.cases 0 (Fin.cases 1 (fun j => j.succ.succ.succ.succ))

private theorem guardLift_env {T : Type u} (x i q B : T) (ρ : Fin 8 → T) :
    extend x (extend i (extend q (extend B ρ))) ∘ guardLift = extend x (extend i ρ) := by
  funext j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j

/-- Ordinary ground ZF, a syntax decoder and the exact bounded tables
admit the actual orbit sequence. Of these tables, it is the ordinary
forcing graph for the single fixed formula that requires a separate
ground forcing-definability proof. -/
theorem orbitSeq_ground_of_guardTablesBy (C : CodedGround P) (M : GroundModelZF C)
    (D : RootCoding C) (nojunk : PowerNames.NoJunk C)
    {K : Subgroup G} {root : GroundType C} (p : P) {E : Name P}
    {decides : ℕ → P → Name P → Prop} (S : TestGuardTables C D K root decides)
    (top : P) (hω : KYFinalRank.ωSet∈C.ground) (B : GroundType C)
    (hB : B.val.IsTransitive) (hrootB : root.val∈B.val)
    (hroot : C.decode root.val=some E) (fixE : ∀ g : K, g.val • E=E) :
    C.arena.admits (actualSeqName top natSet
      (fun n => Name.glue K (descendantName E (decides n)) p)) := by
  let q : GroundType C := ⟨C.condCode top,C.transitive (D.conditionMem top) D.conditionGround⟩
  let prodB : GroundType C := ⟨_,prod_ground C M D.conditionGround B.property⟩
  apply orbitSeq_ground_from_uniform_guardBy C M D nojunk K decides top p hω hroot hB hrootB fixE
    (extend q (extend prodB (guardParamsBy C D p S))) 0 1 rfl rfl (relabel guardLift guardTableFormula)
  intro n i t hi _
  rw [realize_relabel,guardLift_env]
  exact realize_guardTableFormulaBy C M D nojunk p S hroot n i t hi

set_option maxHeartbeats 1600000 in
theorem orbitSeq_ground_of_guardTables (C : CodedGround P) (M : GroundModelZF C)
    (D : RootCoding C) (nojunk : PowerNames.NoJunk C)
    {K : Subgroup G} {pool : Set (Name P)} {root : GroundType C} {p : P} {E : Name P}
    {f : ℕ → Name P} {η : Name P} (S : GuardTables C D K pool root p E f η)
    (top : P) (hω : KYFinalRank.ωSet∈C.ground) (B : GroundType C)
    (hB : B.val.IsTransitive) (hrootB : root.val∈B.val)
    (hroot : C.decode root.val=some E) (fixE : ∀ g : K, g.val • E=E) :
    C.arena.admits (actualSeqName top natSet
      (fun n => Name.glue K (nestedValueName pool E (f n) η) p)) :=
  orbitSeq_ground_of_guardTablesBy C M D nojunk p
    (decides := fun j r y => FirstOrder.Forces pool imageMemberF r (Fin.cons y (tripleEnv E (f j) η)))
    S top hω B hB hrootB hroot fixE

#print axioms KYGroundModel.GroundOrbit.realize_guardTableFormulaBy
#print axioms KYGroundModel.GroundOrbit.realize_guardTableFormula
#print axioms KYGroundModel.GroundOrbit.orbitSeq_ground_of_guardTablesBy
#print axioms KYGroundModel.GroundOrbit.orbitSeq_ground_of_guardTables

/-- The actual fixed forcing predicate at the coded triple. Only decoded
children of the fixed root are queried; this is not a predicate on
arbitrary ambient names. -/
def codedForceBitBy (C : CodedGround P) (root : ZFSet.{u}) (decides : ℕ → P → Name P → Prop) (t : ZFSet.{u}) : Prop :=
  ∃ (n : ℕ) (r : P) (a : ZFSet.{u}) (y : Name P),
    t = ZFSet.pair (natSet n) (ZFSet.pair (C.condCode r) a) ∧
    CodeReach C root a ∧ C.decode a=some y ∧
    decides n r y

def codedForceBit (C : CodedGround P) (root : ZFSet.{u}) (pool : Set (Name P))
    (E : Name P) (f : ℕ → Name P) (η : Name P) (t : ZFSet.{u}) : Prop :=
  codedForceBitBy C root (fun n r y => FirstOrder.Forces pool imageMemberF r (Fin.cons y (tripleEnv E (f n) η))) t

omit [Preorder P] in
/-- Build the required *set* of forcing bits by ordinary internal ground
Separation. The sole forcing-logic input is definability of the actual
predicate, not admission of its extension as an independent assumption. -/
theorem forceBits_ground_of_definableBy (C : CodedGround P) (M : GroundModelZF C)
    (D : RootCoding C) (root B : GroundType C) (hB : B.val.IsTransitive)
    (hroot : root.val∈B.val) (hω : KYFinalRank.ωSet∈C.ground)
    (decides : ℕ → P → Name P → Prop)
    (hDef : DefinableOn C (ZFSet.prod KYFinalRank.ωSet (ZFSet.prod D.conditionSet B.val))
      (codedForceBitBy C root.val decides)) :
    ∃ F : GroundType C, ∀ n r a {y : Name P}, CodeReach C root.val a → C.decode a=some y →
      (ZFSet.pair (natSet n) (ZFSet.pair (C.condCode r) a)∈F.val ↔
        decides n r y) := by
  let X := ZFSet.prod KYFinalRank.ωSet (ZFSet.prod D.conditionSet B.val)
  let test := codedForceBitBy C root.val decides
  have hX : X∈C.ground := prod_ground C M hω (prod_ground C M D.conditionGround B.property)
  refine ⟨⟨X.sep test,sep_ground_of_definable C M hX hDef⟩, ?_⟩
  intro n r a y ha hy
  have hab : a∈B.val := reach_mem_transitive_bound C hB hroot ha
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, m,s,b,z,hpair,_,hz,hforce⟩
    obtain ⟨hmn, hrest⟩ := ZFSet.pair_injective hpair
    obtain ⟨hps, hab⟩ := ZFSet.pair_injective hrest
    have hm : n=m := KYFinalRank.natSet_inj hmn
    have hs : r=s := D.conditionInjective hps
    have hz' : y=z := Option.some.inj (hy.symm.trans (hab.symm ▸ hz))
    simpa only [hm,hs,hz'] using hforce
  · intro hf
    exact ⟨ZFSet.mem_prod.mpr ⟨_,(KYFinalRank.mem_ωSet _).mpr ⟨n,rfl⟩,_,
      ZFSet.mem_prod.mpr ⟨_,D.conditionMem r,_,hab,rfl⟩,rfl⟩,⟨n,r,a,y,rfl,ha,hy,hf⟩⟩

set_option maxHeartbeats 1600000 in
theorem forceBits_ground_of_definable (C : CodedGround P) (M : GroundModelZF C)
    (D : RootCoding C) (root B : GroundType C) (hB : B.val.IsTransitive)
    (hroot : root.val∈B.val) (hω : KYFinalRank.ωSet∈C.ground)
    (pool : Set (Name P)) (E : Name P) (f : ℕ → Name P) (η : Name P)
    (hDef : DefinableOn C (ZFSet.prod KYFinalRank.ωSet (ZFSet.prod D.conditionSet B.val))
      (codedForceBit C root.val pool E f η)) :
    ∃ F : GroundType C, ∀ n r a {y : Name P}, CodeReach C root.val a → C.decode a=some y →
      (ZFSet.pair (natSet n) (ZFSet.pair (C.condCode r) a)∈F.val ↔
        FirstOrder.Forces pool imageMemberF r (Fin.cons y (tripleEnv E (f n) η))) :=
  forceBits_ground_of_definableBy C M D root B hB hroot hω
    (fun j r y => FirstOrder.Forces pool imageMemberF r (Fin.cons y (tripleEnv E (f j) η))) hDef

/-- Sequence admission with no assumed forcing-bit set. Given the
concrete ground group, order and action coding, it suffices to
represent one fixed forcing predicate by one finite formula on its
actual ground candidate product. -/
theorem orbitSeq_ground_of_forceDefinableBy (C : CodedGround P) (M : GroundModelZF C)
    (D : RootCoding C) (nojunk : PowerNames.NoJunk C)
    {K : Subgroup G} {root : GroundType C} (p : P) {E : Name P}
    {decides : ℕ → P → Name P → Prop} (S : GuardActionTables C D K root)
    (top : P) (hω : KYFinalRank.ωSet∈C.ground) (B : GroundType C)
    (hB : B.val.IsTransitive) (hrootB : root.val∈B.val)
    (hroot : C.decode root.val=some E) (fixE : ∀ g : K, g.val • E=E)
    (hDef : DefinableOn C (ZFSet.prod KYFinalRank.ωSet (ZFSet.prod D.conditionSet B.val))
      (codedForceBitBy C root.val decides)) :
    C.arena.admits (actualSeqName top natSet
      (fun n => Name.glue K (descendantName E (decides n)) p)) := by
  obtain ⟨F,hF⟩ := forceBits_ground_of_definableBy C M D root B hB hrootB hω decides hDef
  exact orbitSeq_ground_of_guardTablesBy C M D nojunk p
    { toGuardActionTables := S, forcingGraph := F, forcesExact := hF }
    top hω B hB hrootB hroot fixE

set_option maxHeartbeats 1600000 in
theorem orbitSeq_ground_of_forceDefinable (C : CodedGround P) (M : GroundModelZF C)
    (D : RootCoding C) (nojunk : PowerNames.NoJunk C)
    {K : Subgroup G} {pool : Set (Name P)} {root : GroundType C} {p : P} {E : Name P}
    {f : ℕ → Name P} {η : Name P} (S : GuardActionTables C D K root)
    (top : P) (hω : KYFinalRank.ωSet∈C.ground) (B : GroundType C)
    (hB : B.val.IsTransitive) (hrootB : root.val∈B.val)
    (hroot : C.decode root.val=some E) (fixE : ∀ g : K, g.val • E=E)
    (hDef : DefinableOn C (ZFSet.prod KYFinalRank.ωSet (ZFSet.prod D.conditionSet B.val))
      (codedForceBit C root.val pool E f η)) :
    C.arena.admits (actualSeqName top natSet
      (fun n => Name.glue K (nestedValueName pool E (f n) η) p)) :=
  orbitSeq_ground_of_forceDefinableBy C M D nojunk p
    (decides := fun j r y => FirstOrder.Forces pool imageMemberF r (Fin.cons y (tripleEnv E (f j) η)))
    S top hω B hB hrootB hroot fixE hDef

#print axioms KYGroundModel.GroundOrbit.forceBits_ground_of_definableBy
#print axioms KYGroundModel.GroundOrbit.forceBits_ground_of_definable
#print axioms KYGroundModel.GroundOrbit.orbitSeq_ground_of_forceDefinableBy
#print axioms KYGroundModel.GroundOrbit.orbitSeq_ground_of_forceDefinable


end KYGroundModel.GroundOrbit

