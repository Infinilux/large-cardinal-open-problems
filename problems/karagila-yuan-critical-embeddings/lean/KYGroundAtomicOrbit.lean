
import KYGroundGuardTables
import KYAtomicNestedImage

/-! Build the exact bounded atomic cut from a single internal atomic
membership-forcing formula over actual name codes. The finite two
Kuratowski-pair operations and descendant certificates are explicitly
written in the ground membership language. -/
namespace KYGroundModel.GroundOrbit

open KYForcingNames KYForcingNames.Name KYForcingNames.Atomic
open GroundDischarge GroundHS KaragilaYuan.InternalLos
open KYFinalRank (natSet)
open UniformSupportChoice.ActualNameBridge (actualSeqName kpairName)
open Relation
open scoped Classical

universe u
variable {P : Type u} [Preorder P]

structure AtomicMemFormula (C : CodedGround P) where
  arity : ℕ
  params : Fin arity → GroundType C
  test : Formula (arity+3)
  correct : ∀ (q x y : GroundType C) (p : P) (a b : Name P),
    q.val=C.condCode p → C.decode x.val=some a → C.decode y.val=some b →
    (realize GroundMem test (extend q (extend x (extend y params))) ↔ MemForce p a b)

/-- Membership forcing need only be correct on one actual query
domain, for example the product of two sets of ground name codes
closed under child names. -/
structure BoundedAtomicMemFormula (C : CodedGround P) where
  arity : ℕ
  params : Fin arity → GroundType C
  test : Formula (arity+3)
  domain : ZFSet.{u} → ZFSet.{u} → Prop
  correct : ∀ (q x y : GroundType C) (p : P) (a b : Name P),
    q.val=C.condCode p → C.decode x.val=some a → C.decode y.val=some b →
    domain x.val y.val →
    (realize GroundMem test (extend q (extend x (extend y params))) ↔ MemForce p a b)

def AtomicMemFormula.bounded {C : CodedGround P} (A : AtomicMemFormula C) :
    BoundedAtomicMemFormula C :=
  ⟨A.arity,A.params,A.test,fun _ _ => True,fun q x y p a b hq hx hy _ =>
    A.correct q x y p a b hq hx hy⟩

structure FamilyCodeTable (C : CodedGround P) (f : ℕ → Name P) where
  table : GroundType C
  defined : ∀ n, ∃ c, ZFSet.pair (natSet n) c∈table.val
  correct : ∀ i c, ZFSet.pair i c∈table.val → ∃ n, i=natSet n ∧ C.decode c=some (f n)

/-- These are the three concrete code pairs that the finite cut asks
its atomic test. Covering precisely these is enough for the same
syntax and proof at every n. -/
def CoversAtomicCut (C : CodedGround P) (A : BoundedAtomicMemFormula C)
    (root τ : GroundType C) (top : P) {f : ℕ → Name P} (F : FamilyCodeTable C f) : Prop :=
  ∀ n c b X y, ZFSet.pair (natSet n) c∈F.table.val →
    CodeReach C root.val b → CodeReach C root.val X → CodeReach C root.val y →
    A.domain (kpairRootCode (C.condCode top) c X) root.val ∧
    A.domain (kpairRootCode (C.condCode top) τ.val y) X ∧ A.domain b y

def kpairRootAt {n : ℕ} (z q a b : Fin n) : Formula n :=
  .ex (.ex (.and
    (pairRootAt 1 q.succ.succ a.succ.succ a.succ.succ)
    (.and (pairRootAt 0 q.succ.succ a.succ.succ b.succ.succ)
      (pairRootAt z.succ.succ q.succ.succ 1 0))))

omit [Preorder P] in
theorem realize_kpairRootAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (z q a b : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (kpairRootAt z q a b) ρ ↔
      (ρ z).val=kpairRootCode (ρ q).val (ρ a).val (ρ b).val := by
  simp only [kpairRootAt,realize,realize_pairRootAt C M]
  constructor
  · rintro ⟨s,t,hs,ht,hz⟩
    change (ρ z).val=pairRootCode (ρ q).val s.val t.val at hz
    change s.val=pairRootCode (ρ q).val (ρ a).val (ρ a).val at hs
    change t.val=pairRootCode (ρ q).val (ρ a).val (ρ b).val at ht
    rw [hz,hs,ht]
    rfl
  · intro h
    let s : GroundType C := ⟨_,pairRoot_ground C M (ρ q).property (ρ a).property (ρ a).property⟩
    let t : GroundType C := ⟨_,pairRoot_ground C M (ρ q).property (ρ a).property (ρ b).property⟩
    exact ⟨s,t,rfl,rfl,h⟩

private def tripleRename {m n : ℕ} (p a b : Fin n) (ι : Fin m → Fin n) : Fin (m+3) → Fin n :=
  Fin.cases p (Fin.cases a (Fin.cases b ι))

private def recurVars {m : ℕ} (j : Fin m) : Fin (m+15) := j.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ

private theorem comp_tripleRename {T : Type u} {m n : ℕ}
    (p a b : Fin n) (ι : Fin m → Fin n) (ρ : Fin n → T) :
    ρ ∘ tripleRename p a b ι =
      extend (ρ p) (extend (ρ a) (extend (ρ b) (ρ ∘ ι))) := by
  funext j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.cases rfl (fun _ => rfl) l) k) j

def atomCutFormula {m : ℕ} (atom : Formula (m+3)) : Formula (m+6) :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.and (pairAt 9 8 5)
      (.and (pairAt 5 7 6)
      (.and (.mem 7 10)
      (.and (pairMemAt 13 8 4)
      (.and (reachAt 11 6 10)
      (.and (reachAt 11 3 10)
      (.and (reachAt 11 2 10)
      (.and (kpairRootAt 1 14 4 3)
      (.and (kpairRootAt 0 14 12 2)
      (.and (relabel (tripleRename 7 1 11 recurVars) atom)
      (.and (relabel (tripleRename 7 0 3 recurVars) atom)
      (relabel (tripleRename 7 6 2 recurVars) atom))))))))))))))))))))

private def atomParams (C : CodedGround P) (D : RootCoding C) (A : BoundedAtomicMemFormula C)
    {f : ℕ → Name P} (F : FamilyCodeTable C f) (root η : GroundType C) (top : P) :
    Fin (A.arity+5) → GroundType C :=
  extend ⟨D.conditionSet,D.conditionGround⟩
    (extend root (extend η (extend F.table
    (extend ⟨C.condCode top,C.transitive (D.conditionMem top) D.conditionGround⟩ A.params))))

omit [Preorder P] in
private theorem atomReach (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    {n : ℕ} (root a cond : Fin n) (ρ : Fin n → GroundType C)
    (hc : (ρ cond).val=D.conditionSet) (he : ∀ x∈D.conditionSet, ∃ p, C.condCode p=x) :
    realize GroundMem (reachAt root a cond) ρ ↔ CodeReach C (ρ root).val (ρ a).val :=
  realize_reachAt C M root a cond ρ (fun p => hc.symm ▸ D.conditionMem p) (fun _ h => he _ (hc ▸ h))

set_option maxHeartbeats 3000000 in
theorem realize_boundedAtomicCut (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (nojunk : PowerNames.NoJunk C) (he : ∀ x∈D.conditionSet, ∃ p, C.condCode p=x)
    (A : BoundedAtomicMemFormula C) {f : ℕ → Name P} (F : FamilyCodeTable C f)
    {root τ : GroundType C} {E η : Name P} (hroot : C.decode root.val=some E)
    (hτ : C.decode τ.val=some η) (top : P) (cover : CoversAtomicCut C A root τ top F) (t : GroundType C) :
    realize GroundMem (atomCutFormula A.test) (extend t (atomParams C D A F root τ top)) ↔
      codedForceBitBy C root.val (fun n => atomicImageMember top E (f n) η) t.val := by
  let qt : GroundType C := ⟨C.condCode top,C.transitive (D.conditionMem top) D.conditionGround⟩
  have shape :
      realize GroundMem (atomCutFormula A.test) (extend t (atomParams C D A F root τ top)) ↔
      ∃ i r b s c X y l k : GroundType C,
        t.val=ZFSet.pair i.val s.val ∧ s.val=ZFSet.pair r.val b.val ∧ r.val∈D.conditionSet ∧
        ZFSet.pair i.val c.val∈F.table.val ∧ CodeReach C root.val b.val ∧
        CodeReach C root.val X.val ∧ CodeReach C root.val y.val ∧
        l.val=kpairRootCode qt.val c.val X.val ∧ k.val=kpairRootCode qt.val τ.val y.val ∧
        realize GroundMem A.test (extend r (extend l (extend root A.params))) ∧
        realize GroundMem A.test (extend r (extend k (extend X A.params))) ∧
        realize GroundMem A.test (extend r (extend b (extend y A.params))) := by
    simp only [atomCutFormula,realize,ground_realize_pairAt C M,realize_pairMemAt C M,
      realize_kpairRootAt C M,realize_relabel,comp_tripleRename]
    apply exists_congr; intro i
    apply exists_congr; intro r
    apply exists_congr; intro b
    apply exists_congr; intro s
    apply exists_congr; intro c
    apply exists_congr; intro X
    apply exists_congr; intro y
    apply exists_congr; intro l
    apply exists_congr; intro k
    refine Iff.rfl.and (Iff.rfl.and (Iff.rfl.and (Iff.rfl.and
      (Iff.and ?_ (Iff.and ?_ (Iff.and ?_ Iff.rfl))))))
    · exact atomReach C M D 11 6 10 _ rfl he
    · exact atomReach C M D 11 3 10 _ rfl he
    · exact atomReach C M D 11 2 10 _ rfl he
  rw [shape]
  constructor
  · rintro ⟨i,r,b,s,c,X,y,l,k,ht,hs,hr,hf,hb,hX,hy,hl,hk,h₁,h₂,h₃⟩
    obtain ⟨p,hp⟩ := he r.val hr
    obtain ⟨n,hi,hc⟩ := F.correct _ _ hf
    obtain ⟨u,hu,_⟩ := reach_decode C nojunk hroot hb
    obtain ⟨U,hU,hdU⟩ := reach_decode C nojunk hroot hX
    obtain ⟨a,ha,hda⟩ := reach_decode C nojunk hroot hy
    have hcovers := cover n c.val b.val X.val y.val (hi ▸ hf) hb hX hy
    have hd₁ : C.decode l.val=some (kpairName top (f n) U) := hl.symm ▸
      decode_kpairRoot C M D top c.property X.property hc hU
    have hd₂ : C.decode k.val=some (kpairName top η a) := hk.symm ▸
      decode_kpairRoot C M D top τ.property y.property hτ ha
    exact ⟨n,p,b.val,u,by rw [ht,hs,hi,hp],hb,hu,
      ⟨U,Relation.reflTransGen_swap.mpr hdU,a,Relation.reflTransGen_swap.mpr hda,
        (A.correct r l root p _ _ hp.symm hd₁ hroot (hl.symm ▸ hcovers.1)).mp h₁,
        (A.correct r k X p _ _ hp.symm hd₂ hU (hk.symm ▸ hcovers.2.1)).mp h₂,
        (A.correct r b y p _ _ hp.symm hu ha hcovers.2.2).mp h₃⟩⟩
  · rintro ⟨n,p,b,u,ht,hb,hu,U,hU,a,ha,h₁,h₂,h₃⟩
    obtain ⟨code,hcode⟩ := F.defined n
    obtain ⟨m,hm,hdec⟩ := F.correct _ _ hcode
    have hmn : m=n := (KYFinalRank.natSet_inj hm).symm
    subst m
    obtain ⟨X,hX,hreachX⟩ := reach_code C hroot (Relation.reflTransGen_swap.mpr hU)
    obtain ⟨y,hy,hreachy⟩ := reach_code C hroot (Relation.reflTransGen_swap.mpr ha)
    have hh := pair_components_ground C F.table.property hcode
    let i : GroundType C := ⟨natSet n,hh.1⟩
    let c : GroundType C := ⟨code,hh.2⟩
    let r : GroundType C := ⟨C.condCode p,C.transitive (D.conditionMem p) D.conditionGround⟩
    let b' : GroundType C := ⟨b,reach_ground C root.property hb⟩
    let X' : GroundType C := ⟨X,reach_ground C root.property hreachX⟩
    let y' : GroundType C := ⟨y,reach_ground C root.property hreachy⟩
    let s : GroundType C := ⟨_,rawPair_ground C M r.property b'.property⟩
    let l : GroundType C := ⟨_,kpairRoot_ground C M qt.property c.property X'.property⟩
    let k : GroundType C := ⟨_,kpairRoot_ground C M qt.property τ.property y'.property⟩
    have hcovers := cover n code b X y hcode hb hreachX hreachy
    exact ⟨i,r,b',s,c,X',y',l,k,ht,rfl,D.conditionMem p,hcode,hb,hreachX,hreachy,rfl,rfl,
      (A.correct r l root p _ _ rfl (decode_kpairRoot C M D top c.property X'.property hdec hX) hroot hcovers.1).mpr h₁,
      (A.correct r k X' p _ _ rfl (decode_kpairRoot C M D top τ.property y'.property hτ hy) hX hcovers.2.1).mpr h₂,
      (A.correct r b' y' p _ _ rfl hu hy hcovers.2.2).mpr h₃⟩

set_option maxHeartbeats 1500000 in
theorem realize_atomicCut (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (nojunk : PowerNames.NoJunk C) (he : ∀ x∈D.conditionSet, ∃ p, C.condCode p=x)
    (A : AtomicMemFormula C) {f : ℕ → Name P} (F : FamilyCodeTable C f)
    {root τ : GroundType C} {E η : Name P} (hroot : C.decode root.val=some E)
    (hτ : C.decode τ.val=some η) (top : P) (t : GroundType C) :
    realize GroundMem (atomCutFormula A.test) (extend t (atomParams C D A.bounded F root τ top)) ↔
      codedForceBitBy C root.val (fun n => atomicImageMember top E (f n) η) t.val :=
  realize_boundedAtomicCut C M D nojunk he A.bounded F hroot hτ top
    (fun _ _ _ _ _ _ _ _ _ => ⟨trivial,trivial,trivial⟩) t

variable {G : Type u} [Group G] [MulAction G P]

/-- Actual atomic orbit sequence is in the ground. No uniform formula for
general first-order forcing (nor even for the image-cut formula) is an
input: three applications of one atomic membership formula suffice. -/
theorem orbitSeq_ground_of_boundedAtomicMemFormula (C : CodedGround P) (M : GroundModelZF C)
    (D : RootCoding C) (nojunk : PowerNames.NoJunk C)
    {K : Subgroup G} {root τ : GroundType C} {E η : Name P} (p top : P)
    (S : GuardActionTables C D K root) (A : BoundedAtomicMemFormula C)
    {f : ℕ → Name P} (F : FamilyCodeTable C f)
    (hω : KYFinalRank.ωSet∈C.ground) (B : GroundType C)
    (hB : B.val.IsTransitive) (hrootB : root.val∈B.val)
    (hroot : C.decode root.val=some E) (hτ : C.decode τ.val=some η)
    (fixE : ∀ g : K, g.val • E=E) (cover : CoversAtomicCut C A root τ top F) :
    C.arena.admits (actualSeqName top natSet
      (fun n => Name.glue K (atomicNestedValueName top E (f n) η) p)) := by
  apply orbitSeq_ground_of_forceDefinableBy C M D nojunk p
    (decides := fun n => atomicImageMember top E (f n) η) S top hω B hB hrootB hroot fixE
  refine ⟨A.arity+5,atomCutFormula A.test,atomParams C D A F root τ top,?_⟩
  intro z _
  exact (realize_boundedAtomicCut C M D nojunk S.conditions_exact A F hroot hτ top cover z).symm

theorem orbitSeq_ground_of_atomicMemFormula (C : CodedGround P) (M : GroundModelZF C)
    (D : RootCoding C) (nojunk : PowerNames.NoJunk C)
    {K : Subgroup G} {root τ : GroundType C} {E η : Name P} (p top : P)
    (S : GuardActionTables C D K root) (A : AtomicMemFormula C)
    {f : ℕ → Name P} (F : FamilyCodeTable C f)
    (hω : KYFinalRank.ωSet∈C.ground) (B : GroundType C)
    (hB : B.val.IsTransitive) (hrootB : root.val∈B.val)
    (hroot : C.decode root.val=some E) (hτ : C.decode τ.val=some η)
    (fixE : ∀ g : K, g.val • E=E) :
    C.arena.admits (actualSeqName top natSet
      (fun n => Name.glue K (atomicNestedValueName top E (f n) η) p)) :=
  orbitSeq_ground_of_boundedAtomicMemFormula C M D nojunk p top S A.bounded F hω B hB hrootB
    hroot hτ fixE (fun _ _ _ _ _ _ _ _ _ => ⟨trivial,trivial,trivial⟩)

#print axioms KYGroundModel.GroundOrbit.realize_boundedAtomicCut
#print axioms KYGroundModel.GroundOrbit.orbitSeq_ground_of_boundedAtomicMemFormula
#print axioms KYGroundModel.GroundOrbit.realize_atomicCut
#print axioms KYGroundModel.GroundOrbit.orbitSeq_ground_of_atomicMemFormula

private def appendFamilyEntry {m : ℕ} (row : Formula (m+2)) : Formula (m+2) :=
  .ex (.and (relabel (Fin.cases 0 (fun i => i.succ.succ)) row) (pairAt 1 2 0))

omit [Preorder P] in
private theorem realize_appendFamilyEntry (C : CodedGround P) (M : GroundModelZF C)
    {m : ℕ} (row : Formula (m+2)) (ρ : Fin m → GroundType C) (i t : GroundType C) :
    realize GroundMem (appendFamilyEntry row) (extend t (extend i ρ)) ↔
      ∃ a : GroundType C, realize GroundMem row (extend a (extend i ρ)) ∧
        t.val=ZFSet.pair i.val a.val := by
  simp only [appendFamilyEntry,realize,realize_relabel,ground_realize_pairAt C M]
  apply exists_congr
  intro a
  have he : extend a (extend t (extend i ρ)) ∘ Fin.cases 0 (fun j => j.succ.succ) =
      extend a (extend i ρ) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [he]
  rfl

omit [Preorder P] in
/-- A definable individual canonical selector code yields the whole
ground code table by an internal Replacement instance. In particular,
individual ground admissibility alone is not used to collect f_n. -/
theorem familyCodeTable_of_uniformCode (C : CodedGround P) (M : GroundModelZF C)
    (hω : KYFinalRank.ωSet∈C.ground) (f : ℕ → Name P)
    {m : ℕ} (row : Formula (m+2)) (ρ : Fin m → GroundType C)
    (one : ∀ n (i : GroundType C), i.val=natSet n →
      ∃ a : GroundType C, realize GroundMem row (extend a (extend i ρ)) ∧
        ∀ z : GroundType C, realize GroundMem row (extend z (extend i ρ)) → z=a)
    (correct : ∀ n (i a : GroundType C), i.val=natSet n →
      realize GroundMem row (extend a (extend i ρ)) → C.decode a.val=some (f n)) :
    Nonempty (FamilyCodeTable C f) := by
  let Ω : GroundType C := ⟨_,hω⟩
  obtain ⟨R,hR,hmem⟩ := replace_ground_range C M Ω (appendFamilyEntry row) ρ (by
    intro i hi
    obtain ⟨n,hn⟩ := (KYFinalRank.mem_ωSet _).mp hi
    obtain ⟨a,ha,hu⟩ := one n i hn
    let u : GroundType C := ⟨_,rawPair_ground C M i.property a.property⟩
    refine ⟨u,(realize_appendFamilyEntry C M row ρ i u).mpr ⟨a,ha,rfl⟩,?_⟩
    intro v hv
    obtain ⟨b,hb,he⟩ := (realize_appendFamilyEntry C M row ρ i v).mp hv
    rw [hu b hb] at he
    exact Subtype.ext he)
  refine ⟨⟨⟨R,hR⟩,?_,?_⟩⟩
  · intro n
    have hn := (KYFinalRank.mem_ωSet _).mpr ⟨n,rfl⟩
    let i : GroundType C := ⟨natSet n,C.transitive hn hω⟩
    obtain ⟨a,ha,_⟩ := one n i rfl
    let u : GroundType C := ⟨_,rawPair_ground C M i.property a.property⟩
    exact ⟨a.val,(hmem u).mpr ⟨i,hn,(realize_appendFamilyEntry C M row ρ i u).mpr ⟨a,ha,rfl⟩⟩⟩
  · intro i a ha
    let u : GroundType C := ⟨_,C.transitive ha hR⟩
    obtain ⟨j,hj,hφ⟩ := (hmem u).mp ha
    obtain ⟨b,hb,hp⟩ := (realize_appendFamilyEntry C M row ρ j u).mp hφ
    obtain ⟨n,hn⟩ := (KYFinalRank.mem_ωSet _).mp hj
    obtain ⟨hi,hab⟩ := ZFSet.pair_injective hp
    exact ⟨n,hi.trans hn,hab.symm ▸ correct n j b hn hb⟩

#print axioms KYGroundModel.GroundOrbit.familyCodeTable_of_uniformCode


end KYGroundModel.GroundOrbit

