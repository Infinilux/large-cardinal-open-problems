import KYGroundForcingDefinability
import KYGroundGuardTables

/-! Concrete GuardActionTables from the same actual ground poset and
support data. Both the subgroup set and the bounded name-action graph
are obtained by internal Separation, not passed in as external mixtures. -/
namespace KYGroundModel.GroundForcing

open KYForcingNames GroundDischarge GroundHS GroundNameAction
open GroundOrbit (GuardActionTables reach_mem_transitive_bound)
open KaragilaYuan.InternalLos

universe u v
variable {P G : Type u} [Preorder P] [Group G] [MulAction G P]

omit [Preorder P] in
private theorem pair_components (C : CodedGround P) {a b : ZFSet.{u}}
    (h : ZFSet.pair a b ∈ C.ground) : a ∈ C.ground ∧ b ∈ C.ground := by
  have hg : ({a,b} : ZFSet.{u}) ∈ C.ground := C.transitive (ZFSet.mem_pair.mpr (.inr rfl)) h
  exact ⟨C.transitive (ZFSet.mem_pair.mpr (.inl rfl)) hg,
    C.transitive (ZFSet.mem_pair.mpr (.inr rfl)) hg⟩

omit [Preorder P] [MulAction G P] in
theorem ground_subgroup_codes (C : CodedGround P) (M : GroundModelZF C)
    (H : ℕ → Subgroup G) (S : SupportCodes C H) (n : ℕ) :
    ∃ A : GroundType C,
      (∀ g : H n, (S.groupCode g.1).1 ∈ A.1) ∧
      (∀ x ∈ A.1, ∃ g : H n, (S.groupCode g.1).1 = x) := by
  let cut := fun x : ZFSet.{u} ↦ ZFSet.pair (S.indexCode n).1 x ∈ S.incidence.1
  let R := S.groups.1.sep cut
  have hR : R ∈ C.ground := sep_ground_of_definable C M S.groups.2
    ⟨2,pairMemAt 2 1 0,![S.indexCode n,S.incidence],fun z _ ↦
      (realize_pairMemAt C M 2 1 0 (extend z ![S.indexCode n,S.incidence])).symm⟩
  refine ⟨⟨R,hR⟩,?_,?_⟩
  · intro g
    exact ZFSet.mem_sep.mpr ⟨S.group_mem g.1,(S.incidence_correct n g.1).mpr g.2⟩
  · intro x hx
    obtain ⟨hxG,hxI⟩ := ZFSet.mem_sep.mp hx
    let x' : GroundType C := ⟨x,C.transitive hxG S.groups.2⟩
    obtain ⟨g,hg⟩ := S.group_exact x' hxG
    have he : (S.groupCode g).1 = x := congrArg Subtype.val hg
    exact ⟨⟨g,(S.incidence_correct n g).mp (he.symm ▸ hxI)⟩,he⟩

private def actionTripleAt : Formula 5 :=
  .ex (.ex (.ex (.ex (.and (.mem 3 5)
    (.and (pairAt 0 2 1) (.and (pairAt 4 3 0)
      (.and (CanonicalDecoder.decodesAt 2 6) (.and (CanonicalDecoder.decodesAt 1 6)
        (moveQueryAt 2 1 6 7 3 8)))))))))

private def GraphPredicate (C : CodedGround P) (enc : P → ZFSet.{u})
    (inj : Function.Injective enc) (H : ℕ → Subgroup G) (S : SupportCodes C H)
    (n : ℕ) (z : ZFSet.{u}) : Prop :=
  ∃ (g : H n) (a b : ZFSet.{u}) (x y : Name P),
    z = ZFSet.pair (S.groupCode g.1).1 (ZFSet.pair a b) ∧
      CanonicalDecoder.decode enc inj a = some x ∧ CanonicalDecoder.decode enc inj b = some y ∧
      g.1 • x = y

private theorem realize_actionTripleAt (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
    (n : ℕ) (A z : GroundType (CanonicalDecoder.codedGround enc inj V hV))
    (hMem : ∀ g : H n, (D.supports.groupCode g.1).1 ∈ A.1)
    (hExact : ∀ x ∈ A.1, ∃ g : H n, (D.supports.groupCode g.1).1 = x) :
    realize GroundMem actionTripleAt
      (extend z ![A,D.actions.conditions,D.actions.actions,⟨∅,empty_ground _ M⟩]) ↔
      GraphPredicate _ enc inj H D.supports n z.1 := by
  let C := CanonicalDecoder.codedGround enc inj V hV
  let ρ : Fin 5 → GroundType C := extend z ![A,D.actions.conditions,D.actions.actions,⟨∅,empty_ground C M⟩]
  let E := fun g a b t : GroundType C ↦ extend t (extend b (extend a (extend g ρ)))
  have dl (g a b t : GroundType C) :
      realize GroundMem (CanonicalDecoder.decodesAt 2 6) (E g a b t) ↔
        ∃ x, CanonicalDecoder.decode enc inj a.1 = some x :=
    CanonicalDecoder.realize_decodesAt enc inj V hV M 2 6 _ D.actions.complete D.actions.exactCode
  have dr (g a b t : GroundType C) :
      realize GroundMem (CanonicalDecoder.decodesAt 1 6) (E g a b t) ↔
        ∃ y, CanonicalDecoder.decode enc inj b.1 = some y :=
    CanonicalDecoder.realize_decodesAt enc inj V hV M 1 6 _ D.actions.complete D.actions.exactCode
  have query (g a b t : GroundType C) (s : G) (hs : g = D.supports.groupCode s)
      {x y : Name P} (hx : CanonicalDecoder.decode enc inj a.1 = some x)
      (hy : CanonicalDecoder.decode enc inj b.1 = some y) :
      realize GroundMem (moveQueryAt 2 1 6 7 3 8) (E g a b t) ↔ s • x = y :=
    realize_moveQueryAt C M enc inj s (D.actions.specialize C enc H D.supports s) rfl
      2 1 6 7 3 8 (E g a b t) rfl hs rfl rfl hx hy
  simp only [actionTripleAt,realize,ground_realize_pairAt C M]
  change (∃ g a b t : GroundType C, g.1 ∈ A.1 ∧ t.1 = ZFSet.pair a.1 b.1 ∧
    z.1 = ZFSet.pair g.1 t.1 ∧
    realize GroundMem (CanonicalDecoder.decodesAt 2 6) (E g a b t) ∧
    realize GroundMem (CanonicalDecoder.decodesAt 1 6) (E g a b t) ∧
    realize GroundMem (moveQueryAt 2 1 6 7 3 8) (E g a b t)) ↔ _
  constructor
  · rintro ⟨g,a,b,t,hg,ht,hz,ha,hb,hm⟩
    obtain ⟨s,hs⟩ := hExact g.1 hg
    obtain ⟨x,hx⟩ := (dl g a b t).mp ha
    obtain ⟨y,hy⟩ := (dr g a b t).mp hb
    exact ⟨s,a.1,b.1,x,y,hs.symm ▸ ht ▸ hz,hx,hy,
      (query g a b t s.1 (Subtype.ext hs.symm) hx hy).mp hm⟩
  · rintro ⟨g,a,b,x,y,hz,hx,hy,hm⟩
    have htG : ZFSet.pair a b ∈ C.ground := (pair_components C (hz ▸ z.2)).2
    obtain ⟨ha,hb⟩ := pair_components C htG
    let ac : GroundType C := ⟨a,ha⟩
    let bc : GroundType C := ⟨b,hb⟩
    let t : GroundType C := ⟨ZFSet.pair a b,htG⟩
    let gc := D.supports.groupCode g.1
    exact ⟨gc,ac,bc,t,hMem g,rfl,hz,(dl gc ac bc t).mpr ⟨x,hx⟩,
      (dr gc ac bc t).mpr ⟨y,hy⟩,(query gc ac bc t g.1 rfl hx hy).mpr hm⟩

/-- The ground selector/orbit action tables for the actual support
subgroup H n and any rooted canonical name. The caller supplies
injectivity of group codes to interpret a triple's first component. -/
theorem guardActionTables_from_groundZF (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
    (groupInj : Function.Injective D.supports.groupCode)
    (n : ℕ) (root : GroundType (CanonicalDecoder.codedGround enc inj V hV)) :
    Nonempty (GuardActionTables (CanonicalDecoder.codedGround enc inj V hV)
      (CanonicalDecoder.rootCoding enc inj V hV D.poset.conditions.1 D.poset.conditions.2 D.poset.complete)
      (H n) root) := by
  let C := CanonicalDecoder.codedGround enc inj V hV
  obtain ⟨A,hMem,hExact⟩ := ground_subgroup_codes C M H D.supports n
  obtain ⟨B,hrB,hB,_⟩ := GroundRank.exists_least_ground_transitive C M root
  let E := ZFSet.prod A.1 (ZFSet.prod B.1 B.1)
  have hE : E ∈ C.ground := prod_ground C M A.2 (prod_ground C M B.2 B.2)
  let cut := GraphPredicate C enc inj H D.supports n
  let T := E.sep cut
  have hT : T ∈ C.ground := sep_ground_of_definable C M hE
    ⟨4,actionTripleAt,![A,D.actions.conditions,D.actions.actions,⟨∅,empty_ground C M⟩],fun z _ ↦
      (realize_actionTripleAt enc inj V hV M H D n A z hMem hExact).symm⟩
  refine ⟨⟨D.poset.exactCode,A,fun g ↦ D.supports.groupCode g.1,hMem,hExact,
    D.poset.order,D.poset.correct,D.actions.actions,fun g ↦ D.actions.actionCorrect g.1,
    ⟨T,hT⟩,?_⟩⟩
  intro g a b x y hra hrb hx hy
  constructor
  · intro ht
    obtain ⟨s,c,d,x',y',he,hcx,hdy,hmove⟩ := (ZFSet.mem_sep.mp ht).2
    obtain ⟨hg,hab⟩ := ZFSet.pair_inj.mp he
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hab
    have hgs : g = s := Subtype.ext (groupInj (Subtype.ext hg))
    subst s
    have heX : x = x' := Option.some.inj (hx.symm.trans hcx)
    have heY : y = y' := Option.some.inj (hy.symm.trans hdy)
    exact heX.symm ▸ heY.symm ▸ hmove
  · intro hmove
    have haB := reach_mem_transitive_bound C hB hrB hra
    have hbB := reach_mem_transitive_bound C hB hrB hrb
    exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hMem g,ZFSet.pair_mem_prod.mpr ⟨haB,hbB⟩⟩,
      g,a,b,x,y,rfl,hx,hy,hmove⟩

#print axioms ground_subgroup_codes
#print axioms guardActionTables_from_groundZF

end KYGroundModel.GroundForcing
