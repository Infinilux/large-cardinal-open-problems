import KYGroundRankedCollection
import KYGroundForcingDefinability
import KYGroundActionAdmission

/-! The concrete ground Replacement input: ranked forcing witnesses,
translated name-code bounds, and exact image root by Separation. -/
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace KYGroundModel.GroundCollection

open KYForcingNames GroundDischarge GroundHS GroundForcing GroundNameAction GroundOrbit
open KaragilaYuan.InternalLos
open scoped Classical

universe u v
variable {P : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]

def hsAtQuery {m} (b : Fin m) (v : Fin 11 → Fin m) : Formula m :=
  admittedHSAt b (v 0) (v 6) (v 7) (v 8) (v 9) (v 10)

def branchAt {n m} (φ : FirstOrder.Formula (n+2)) (p r a b : Fin m)
    (ρ : Fin n → Fin m) (v : Fin 11 → Fin m) : Formula m :=
  (pairMemAt (v 1) p r).and (compile φ p (binaryEnv a b ρ) v)

def taskAt {n m} (φ : FirstOrder.Formula (n+2)) (b z x : Fin m)
    (ρ : Fin n → Fin m) (v : Fin 11 → Fin m) : Formula m :=
  .ex (.ex (.ex (.ex
    ((Formula.mem 3 (v 0).succ.succ.succ.succ).and
      ((Formula.mem 1 (v 0).succ.succ.succ.succ).and
      ((pairAt z.succ.succ.succ.succ 3 2).and ((pairAt 2 1 0).and
      ((Formula.mem 2 x.succ.succ.succ.succ).and
      ((hsAtQuery b.succ.succ.succ.succ (fun i => (v i).succ.succ.succ.succ)).and
       (branchAt φ 3 1 0 b.succ.succ.succ.succ
        (fun i => (ρ i).succ.succ.succ.succ) (fun i => (v i).succ.succ.succ.succ)))))))))))

section Actual

variable (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
variable (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)

local notation "C" => CanonicalDecoder.codedGround enc inj V hV
local notation "T" => GroundType (CanonicalDecoder.codedGround enc inj V hV)

variable (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV)) (H : ℕ → Subgroup G)
variable (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)

theorem hsAtQuery_correct {m} (b : Fin m) (v : Fin 11 → Fin m) (η : Fin m → T)
    (_hD : ∀ i, η (v i) = ctxParams C M enc H D i) :
    realize GroundMem (hsAtQuery b v) η ↔
      ∃ y, CanonicalDecoder.decode enc inj (η b).val = some y ∧ Name.HS (Generated H) y :=
  realize_admittedHSAt enc inj V hV M H D.supports D.actions b _ _ _ _ _ _ η
    ((_hD 0).trans D.conditions_agree.symm) (_hD 6) (_hD 7) (_hD 8) (_hD 9)
    (congrArg Subtype.val (_hD 10))

theorem branchAt_correct {n m} (φ : FirstOrder.Formula (n+2)) (p r a b : Fin m)
    (ρ : Fin n → Fin m) (v : Fin 11 → Fin m) (η : Fin m → T)
    (_hD : ∀ i, η (v i) = ctxParams C M enc H D i)
    (q s : P) (_hq : (η p).val = enc q) (_hs : (η r).val = enc s)
    (names : Fin n → Name P) (_hNames : ∀ i, CanonicalDecoder.decode enc inj (η (ρ i)).val = some (names i))
    (y w : Name P) (_hy : CanonicalDecoder.decode enc inj (η a).val = some y)
    (_hw : CanonicalDecoder.decode enc inj (η b).val = some w) :
    realize GroundMem (branchAt φ p r a b ρ v) η ↔
      q ≤ s ∧ FirstOrder.Forces (ZFPool C H) φ q (binaryEnv y w names) := by
  unfold branchAt
  simp only [realize,realize_pairMemAt C M,_hq,_hs,_hD 1]
  apply and_congr (D.poset.correct q s)
  exact compile_correct enc inj V hV M H D φ p (binaryEnv a b ρ) v η _hD q _hq
    (binaryEnv y w names) (by
      intro i
      exact Fin.cases _hw (fun j => Fin.cases _hy (fun k => _hNames k) j) i)

def TaskSpec {n} (φ : FirstOrder.Formula (n+2)) (ρ : Fin n → Name P)
    (b z x : ZFSet.{u}) : Prop :=
  ∃ (p r : P) (a : ZFSet.{u}) (y w : Name P),
    z = ZFSet.pair (enc p) (ZFSet.pair (enc r) a) ∧
    ZFSet.pair (enc r) a ∈ x ∧ CanonicalDecoder.decode enc inj a = some y ∧
    CanonicalDecoder.decode enc inj b = some w ∧ Name.HS (Generated H) w ∧
    p ≤ r ∧ FirstOrder.Forces (ZFPool C H) φ p (binaryEnv y w ρ)

theorem taskAt_correct {n m} (φ : FirstOrder.Formula (n+2)) (b z x : Fin m)
    (ρ : Fin n → Fin m) (v : Fin 11 → Fin m) (η : Fin m → T)
    (_hD : ∀ i, η (v i) = ctxParams C M enc H D i)
    (names : Fin n → Name P) (_hNames : ∀ i, CanonicalDecoder.decode enc inj (η (ρ i)).val = some (names i))
    (X : Name P) (_hx : CanonicalDecoder.decode enc inj (η x).val = some X) :
    realize GroundMem (taskAt φ b z x ρ v) η ↔
      TaskSpec enc inj V hV H φ names (η b).val (η z).val (η x).val := by
  let E (p e r a : T) := extend a (extend r (extend e (extend p η)))
  have hhs (p e r a : T) :=
    hsAtQuery_correct enc inj V hV M H D b.succ.succ.succ.succ
      (fun i => (v i).succ.succ.succ.succ) (E p e r a) _hD
  have branch (p e r a : T) (q s : P) (_hq : p.val = enc q) (_hs : r.val = enc s)
      (y w : Name P) (_hy : CanonicalDecoder.decode enc inj a.val = some y)
      (_hw : CanonicalDecoder.decode enc inj (η b).val = some w) :=
    branchAt_correct enc inj V hV M H D φ 3 1 0 b.succ.succ.succ.succ
      (fun i => (ρ i).succ.succ.succ.succ) (fun i => (v i).succ.succ.succ.succ)
      (E p e r a) _hD q s _hq _hs names _hNames y w _hy _hw
  simp only [taskAt,realize,ground_realize_pairAt C M]
  change (∃ p e r a : T, p.val ∈ (η (v 0)).val ∧ r.val ∈ (η (v 0)).val ∧
    (η z).val = ZFSet.pair p.val e.val ∧ e.val = ZFSet.pair r.val a.val ∧
    e.val ∈ (η x).val ∧
    realize GroundMem (hsAtQuery b.succ.succ.succ.succ (fun i => (v i).succ.succ.succ.succ)) (E p e r a) ∧
    realize GroundMem (branchAt φ 3 1 0 b.succ.succ.succ.succ
      (fun i => (ρ i).succ.succ.succ.succ) (fun i => (v i).succ.succ.succ.succ)) (E p e r a)) ↔ _
  rw [_hD 0]
  constructor
  · rintro ⟨p,e,r,a,hp,hr,hz,he,hm,hh,hh'⟩
    obtain ⟨q,_hq⟩ := D.poset.exactCode p.val hp
    obtain ⟨s,_hs⟩ := D.poset.exactCode r.val hr
    obtain ⟨t,a',y,he',_hy⟩ := ((CanonicalDecoder.decode_complete_iff enc inj (η x).val).1 ⟨X,_hx⟩) _ hm
    obtain ⟨_,ha⟩ := ZFSet.pair_inj.1 (he.symm.trans he')
    have _hy' : CanonicalDecoder.decode enc inj a.val = some y := ha ▸ _hy
    obtain ⟨w,_hw,hsym⟩ := (hhs p e r a).1 hh
    have hforce := (branch p e r a q s _hq.symm _hs.symm y w _hy' _hw).1 hh'
    exact ⟨q,s,a.val,y,w, _hq ▸ _hs ▸ he ▸ hz,_hs ▸ he ▸ hm,_hy',_hw,hsym,hforce⟩
  · rintro ⟨q,s,a,y,w,hz,hm,_hy,_hw,hsym,hqs,hforce⟩
    let p : T := ⟨enc q,(C).transitive (D.poset.complete q) D.poset.conditions.2⟩
    let r : T := ⟨enc s,(C).transitive (D.poset.complete s) D.poset.conditions.2⟩
    let e : T := ⟨_,(C).transitive hm (η x).2⟩
    let a' : T := ⟨_,(C).transitive (ZFSet.mem_pair.2 (.inr rfl))
      ((C).transitive (ZFSet.mem_pair.2 (.inr rfl)) e.2)⟩
    exact ⟨p,e,r,a',D.poset.complete q,D.poset.complete s,hz,rfl,hm,
      (hhs p e r a').2 ⟨w,_hw,hsym⟩,(branch p e r a' q s rfl rfl y w _hy _hw).2 ⟨hqs,hforce⟩⟩

end Actual


section Pool

variable (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
variable (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
local notation "C" => CanonicalDecoder.codedGround enc inj V hV
local notation "T" => GroundType (CanonicalDecoder.codedGround enc inj V hV)
variable (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV)) (H : ℕ → Subgroup G)
variable (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)

def codedPool (B : T) : Set (Name P) :=
  {y | ∃ b ∈ B.val, CanonicalDecoder.decode enc inj b = some y ∧ Name.HS (Generated H) y}

omit [Preorder P] in
theorem codedPool_small (B : T) : Small.{u} (codedPool enc inj V hV H B) := by
  choose b hb hd _ using
    (fun y : codedPool enc inj V hV H B => y.2 :
      ∀ y : codedPool enc inj V hV H B,
      ∃ b ∈ B.val, CanonicalDecoder.decode enc inj b = some y.val ∧ Name.HS (Generated H) y.val)
  refine small_of_injective (f := fun y : codedPool enc inj V hV H B =>
    (⟨b y,hb y⟩ : {z // z ∈ B.val})) ?_
  intro y z hz
  have he : b y = b z := congrArg Subtype.val hz
  exact Subtype.ext (Option.some.inj ((hd y).symm.trans (he.symm ▸ hd z)))

omit [Preorder P] in
theorem codedPool_admitted (B : T) : codedPool enc inj V hV H B ⊆ ZFPool C H := by
  rintro y ⟨b,hb,hy,hhs⟩
  exact ⟨⟨b,(C).transitive hb B.property,hy⟩,hhs⟩

def taskF {n} (φ : FirstOrder.Formula (n+2)) : Formula (n+14) :=
  taskAt φ 0 1 2 (fun i => (Fin.castAdd 11 i).succ.succ.succ)
    (fun i => (Fin.natAdd n i).succ.succ.succ)

include M D in
theorem witness_pool_ground {n} (φ : FirstOrder.Formula (n+2))
    (ρ : Fin n → Name P) (ρc : Fin n → T)
    (_hρ : ∀ i, CanonicalDecoder.decode enc inj (ρc i).val = some (ρ i))
    (x : Name P) (xc : T) (_hx : CanonicalDecoder.decode enc inj xc.val = some x) :
    ∃ B : T, WitnessCollection (ZFPool C H) (codedPool enc inj V hV H B) φ ρ x := by
  let ps := Fin.append ρc (ctxParams C M enc H D)
  let env (b z : T) := extend b (extend z (extend xc ps))
  have Correct (b z : T) :
      realize GroundMem (taskF φ) (env b z) ↔
        TaskSpec enc inj V hV H φ ρ b.val z.val xc.val := by
    unfold taskF
    refine taskAt_correct enc inj V hV M H D φ _ _ _ _ _ _ ?_ ρ ?_ x _hx
    · intro i
      change ps (Fin.natAdd n i) = _
      exact Fin.append_right _ _ _
    · intro i
      change CanonicalDecoder.decode enc inj (ps (Fin.castAdd 11 i)).val = some (ρ i)
      rw [show ps (Fin.castAdd 11 i) = ρc i from Fin.append_left _ _ _]
      exact _hρ i
  let A : T := ⟨_,prod_ground C M D.poset.conditions.2 xc.2⟩
  obtain ⟨B,hB⟩ := ranked_collection C M (taskF φ) (extend xc ps) A
  refine ⟨B,?_⟩
  intro r a ha p hpr hExist
  obtain ⟨child,hchild,hDec⟩ := (CanonicalDecoder.decode_entries enc inj _hx r a).1 ha
  let z : T := ⟨ZFSet.pair (enc p) (ZFSet.pair (enc r) child),
    rawPair_ground C M ((C).transitive (D.poset.complete p) D.poset.conditions.property)
      ((C).transitive hchild xc.property)⟩
  have hz : z.val ∈ A.val := ZFSet.pair_mem_prod.2 ⟨D.poset.complete p,hchild⟩
  obtain ⟨name,⟨⟨code,hcode,hd⟩,hs⟩,hf⟩ := hExist
  let g : T := ⟨code,hcode⟩
  have hTest : realize GroundMem (taskF φ) (env g z) :=
    (Correct g z).2 ⟨p,r,child,a,name,rfl,hchild,hDec,hd,hs,hpr,hf⟩
  obtain ⟨b,hb,hT⟩ := hB z hz ⟨g,hTest⟩
  obtain ⟨p',r',c,y,w,he,_,hc,hw,hws,_,hforce⟩ := (Correct b z).1 hT
  obtain ⟨hp,hrc⟩ := ZFSet.pair_inj.1 he
  obtain ⟨hr,hc'⟩ := ZFSet.pair_inj.1 hrc
  have hp' : p = p' := inj hp
  have hr' : r = r' := inj hr
  subst p'
  subst r'
  subst c
  have hy : a = y := Option.some.inj (hDec.symm.trans hc)
  subst y
  exact ⟨w,⟨b.val,hb,hw,hws⟩,hforce⟩

end Pool


section OrbitBound

variable (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
variable (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
local notation "C" => CanonicalDecoder.codedGround enc inj V hV
local notation "T" => GroundType (CanonicalDecoder.codedGround enc inj V hV)
variable (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV)) (H : ℕ → Subgroup G)
variable (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)

def moveWitnessAt {m} (g a b : Fin m) (v : Fin 11 → Fin m) : Formula m :=
  (hsAtQuery a v).and ((CanonicalDecoder.decodesAt b (v 0)).and
    (moveQueryAt a b (v 0) (v 9) g (v 10)))

def MoveSpec (g : G) (a b : ZFSet.{u}) : Prop :=
  ∃ w : Name P, CanonicalDecoder.decode enc inj a = some w ∧ Name.HS (Generated H) w ∧
    CanonicalDecoder.decode enc inj b = some (g • w)

theorem moveWitnessAt_correct {m} (g a b : Fin m) (v : Fin 11 → Fin m) (η : Fin m → T)
    (_hD : ∀ i, η (v i) = ctxParams C M enc H D i)
    (t : G) (_ht : η g = D.supports.groupCode t) :
    realize GroundMem (moveWitnessAt g a b v) η ↔
      MoveSpec enc inj H t (η a).val (η b).val := by
  have hs := hsAtQuery_correct enc inj V hV M H D a v η _hD
  have hd : realize GroundMem (CanonicalDecoder.decodesAt b (v 0)) η ↔
      ∃ y, CanonicalDecoder.decode enc inj (η b).val = some y := by
    refine CanonicalDecoder.realize_decodesAt enc inj V hV M b (v 0) η ?_ ?_
    · intro p
      rw [_hD 0]
      exact D.poset.complete p
    · intro z hz
      rw [_hD 0] at hz
      exact D.poset.exactCode z hz
  have hm (w y : Name P) (hw : CanonicalDecoder.decode enc inj (η a).val = some w)
      (hy : CanonicalDecoder.decode enc inj (η b).val = some y) :
      realize GroundMem (moveQueryAt a b (v 0) (v 9) g (v 10)) η ↔ t • w = y :=
    realize_moveQueryAt C M enc inj t (D.actions.specialize C enc H D.supports t) rfl
      a b _ _ _ _ η ((_hD 0).trans D.conditions_agree.symm) _ht (_hD 9)
      (congrArg Subtype.val (_hD 10)) hw hy
  simp only [moveWitnessAt,realize,hs,hd]
  constructor
  · rintro ⟨⟨w,hw,hsw⟩,⟨y,hy⟩,hq⟩
    rw [← (hm w y hw hy).1 hq] at hy
    exact ⟨w,hw,hsw,hy⟩
  · rintro ⟨w,hw,hsw,hy⟩
    exact ⟨⟨w,hw,hsw⟩,⟨t • w,hy⟩,(hm w (t • w) hw hy).2 rfl⟩

/-- Same orbit expression for both rank bounding and image separation.
The optional tag forces the witness to use exactly the supplied pair
of group code and ground name code. -/
def orbitAt {m} (b B k : Fin m) (v : Fin 11 → Fin m) (tag : Option (Fin m)) : Formula m :=
  .ex (.ex
    ((Formula.mem 1 (v 6).succ.succ).and
      ((Formula.mem 0 B.succ.succ).and
      ((pairMemAt (v 8).succ.succ k.succ.succ 1).and
      ((match tag with
        | some z => pairAt z.succ.succ 1 0
        | none => Formula.eq 0 0).and
        (moveWitnessAt 1 0 b.succ.succ (fun i => (v i).succ.succ)))))))

theorem orbitAt_correct {m} (b B k : Fin m) (v : Fin 11 → Fin m) (tag : Option (Fin m))
    (η : Fin m → T) (_hD : ∀ i, η (v i) = ctxParams C M enc H D i)
    (j : ℕ) (_hj : η k = D.supports.indexCode j) :
    realize GroundMem (orbitAt b B k v tag) η ↔
      ∃ (g : G) (a : T), a.val ∈ (η B).val ∧ g ∈ H j ∧
        (∀ z ∈ tag, (η z).val = ZFSet.pair (D.supports.groupCode g).val a.val) ∧
        MoveSpec enc inj H g a.val (η b).val := by
  have tagCorrect (g a : T) :
      realize GroundMem (match tag with
        | some z => pairAt z.succ.succ 1 0
        | none => Formula.eq 0 0) (extend a (extend g η)) ↔
      ∀ z ∈ tag, (η z).val = ZFSet.pair g.val a.val := by
    cases tag with
    | none => simp [realize]
    | some z =>
      rw [ground_realize_pairAt C M]
      change (η z).val = ZFSet.pair g.val a.val ↔ _
      exact ⟨fun h i hi => (Option.mem_some_iff.1 hi) ▸ h, fun h => h z (Option.mem_some_iff.2 rfl)⟩
  simp only [orbitAt,realize,realize_pairMemAt C M,tagCorrect]
  change (∃ g a : T, g.val ∈ (η (v 6)).val ∧ a.val ∈ (η B).val ∧
    ZFSet.pair (η k).val g.val ∈ (η (v 8)).val ∧
    (∀ z ∈ tag, (η z).val = ZFSet.pair g.val a.val) ∧
    realize GroundMem (moveWitnessAt 1 0 b.succ.succ (fun i => (v i).succ.succ))
      (extend a (extend g η))) ↔ _
  rw [_hD 6,_hD 8,_hj]
  have move (g a : T) (t : G) (ht : g = D.supports.groupCode t) :=
    moveWitnessAt_correct enc inj V hV M H D 1 0 b.succ.succ (fun i => (v i).succ.succ)
      (extend a (extend g η)) _hD t ht
  constructor
  · rintro ⟨g,a,hg,ha,hi,he,hw⟩
    obtain ⟨t,rfl⟩ := D.supports.group_exact g hg
    exact ⟨t,a,ha,(D.supports.incidence_correct j t).1 hi,he,(move _ a t rfl).1 hw⟩
  · rintro ⟨g,a,ha,hg,he,hw⟩
    exact ⟨D.supports.groupCode g,a,D.supports.group_mem g,ha,
      (D.supports.incidence_correct j g).2 hg,he,(move _ a g rfl).2 hw⟩

def orbitTaskF : Formula 15 :=
  orbitAt 0 2 3 (fun i => i.succ.succ.succ.succ) (some 1)

include M D in
theorem orbit_bound_ground (B : T) (j : ℕ) :
    ∃ B' : T, ∀ y ∈ orbitPool (H j) (codedPool enc inj V hV H B),
      ∃ b ∈ B'.val, CanonicalDecoder.decode enc inj b = some y := by
  let ps := extend B (extend (D.supports.indexCode j) (ctxParams C M enc H D))
  let env (b z : T) := extend b (extend z ps)
  have query (b z : T) :
      realize GroundMem orbitTaskF (env b z) ↔
        ∃ (g : G) (a : T), a.val ∈ B.val ∧ g ∈ H j ∧
          z.val = ZFSet.pair (D.supports.groupCode g).val a.val ∧
          MoveSpec enc inj H g a.val b.val := by
    unfold orbitTaskF
    exact (orbitAt_correct enc inj V hV M H D 0 2 3
      (fun i => i.succ.succ.succ.succ) (some 1) (env b z) (fun _ => rfl) j rfl).trans (by
        simp only [Option.mem_some_iff,forall_eq',env,ps]
        rfl)
  let A : T := ⟨_,prod_ground C M D.supports.groups.property B.property⟩
  obtain ⟨B',hB'⟩ := ranked_collection C M orbitTaskF ps A
  refine ⟨B',?_⟩
  intro y hy
  obtain ⟨g,w,⟨a,ha,haw,hs⟩,rfl⟩ := Set.mem_iUnion.1 hy
  let ac : T := ⟨a,(C).transitive ha B.property⟩
  let z : T := ⟨ZFSet.pair (D.supports.groupCode g.val).val a,
    rawPair_ground C M (D.supports.groupCode g.val).property ac.property⟩
  have hz : z.val ∈ A.val := ZFSet.pair_mem_prod.2 ⟨D.supports.group_mem g.val,ha⟩
  have aw : (C).arena.admits w := ⟨a,ac.2,haw⟩
  obtain ⟨b,hb,hdb⟩ := canonicalGround_smul_admitted enc inj V hV M g.val
    (D.actions.specialize C enc H D.supports g.val) w aw
  let bc : T := ⟨b,hb⟩
  obtain ⟨c,hc,hd⟩ := hB' z hz ⟨bc,(query bc z).2 ⟨g.val,ac,ha,g.2,rfl,w,haw,hs,hdb⟩⟩
  obtain ⟨g',a',_,hg',he,w',hda,_,hdc⟩ := (query c z).1 hd
  have he' := ZFSet.pair_inj.1 he
  have hp (p : P) : g.val • p = g' • p := (D.actions.actionCorrect g.val p (g' • p)).1 (by
    rw [he'.1]
    exact (D.actions.actionCorrect g' p (g' • p)).2 rfl)
  have moveEq (w : Name P) : g.val • w = g' • w := by
    change Name.relabel (g.val • ·) w = Name.relabel (g' • ·) w
    exact congrArg (fun f : P → P => Name.relabel f w) (funext hp)
  have hca : a = a'.val := he'.2
  have hw : w = w' := Option.some.inj (haw.symm.trans (hca.symm ▸ hda))
  refine ⟨c.val,hc,?_⟩
  change CanonicalDecoder.decode enc inj c.val = some (g.val • w)
  rw [moveEq w,hw]
  exact hdc

end OrbitBound


section Image

variable (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
variable (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
local notation "C" => CanonicalDecoder.codedGround enc inj V hV
local notation "T" => GroundType (CanonicalDecoder.codedGround enc inj V hV)
variable (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV)) (H : ℕ → Subgroup G)
variable (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)

def imageAt {n m} (φ : FirstOrder.Formula (n+2)) (z B k x : Fin m)
    (ρ : Fin n → Fin m) (v : Fin 11 → Fin m) : Formula m :=
  .ex (.ex (.ex (.ex
    ((Formula.mem 3 (v 0).succ.succ.succ.succ).and
      ((Formula.mem 1 (v 0).succ.succ.succ.succ).and
      ((pairAt z.succ.succ.succ.succ 3 2).and
      ((pairMemAt x.succ.succ.succ.succ 1 0).and
      ((orbitAt 2 B.succ.succ.succ.succ k.succ.succ.succ.succ
        (fun i => (v i).succ.succ.succ.succ) none).and
       (branchAt φ 3 1 0 2
        (fun i => (ρ i).succ.succ.succ.succ) (fun i => (v i).succ.succ.succ.succ))))))))))

def ImageSpec {n} (φ : FirstOrder.Formula (n+2)) (ρ : Fin n → Name P)
    (j : ℕ) (z : ZFSet.{u}) (B : T) (X : Name P) : Prop :=
  ∃ (p : P) (b : ZFSet.{u}) (w : Name P), z = ZFSet.pair (enc p) b ∧
    CanonicalDecoder.decode enc inj b = some w ∧
    (p,w) ∈ imageEntries (ZFPool C H) (orbitPool (H j) (codedPool enc inj V hV H B)) φ ρ X

set_option linter.unusedVariables false in
theorem imageAt_correct {n m} (φ : FirstOrder.Formula (n+2)) (z B k x : Fin m)
    (ρ : Fin n → Fin m) (v : Fin 11 → Fin m) (η : Fin m → T)
    (hD : ∀ i, η (v i) = ctxParams C M enc H D i)
    (names : Fin n → Name P) (hNames : ∀ i, CanonicalDecoder.decode enc inj (η (ρ i)).val = some (names i))
    (X : Name P) (hx : CanonicalDecoder.decode enc inj (η x).val = some X)
    (j : ℕ) (hj : η k = D.supports.indexCode j)
    (B' : T) (hzBound : (η z).val ∈ ZFSet.prod D.poset.conditions.val B'.val)
    :
    realize GroundMem (imageAt φ z B k x ρ v) η ↔
      ImageSpec enc inj V hV H φ names j (η z).val (η B) X := by
  let E (p b r a : T) := extend a (extend r (extend b (extend p η)))
  have orbit (p b r a : T) :=
    orbitAt_correct enc inj V hV M H D 2 B.succ.succ.succ.succ k.succ.succ.succ.succ
      (fun i => (v i).succ.succ.succ.succ) none (E p b r a) hD j hj
  have branch (p b r a : T) (q s : P) (hq : p.val = enc q) (hs : r.val = enc s)
      (y w : Name P) (hy : CanonicalDecoder.decode enc inj a.val = some y)
      (hw : CanonicalDecoder.decode enc inj b.val = some w) :=
    branchAt_correct enc inj V hV M H D φ 3 1 0 2
      (fun i => (ρ i).succ.succ.succ.succ) (fun i => (v i).succ.succ.succ.succ)
      (E p b r a) hD q s hq hs names hNames y w hy hw
  simp only [imageAt,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
  change (∃ p b r a : T, p.val ∈ (η (v 0)).val ∧ r.val ∈ (η (v 0)).val ∧
    (η z).val = ZFSet.pair p.val b.val ∧ ZFSet.pair r.val a.val ∈ (η x).val ∧
    realize GroundMem (orbitAt 2 B.succ.succ.succ.succ k.succ.succ.succ.succ
      (fun i => (v i).succ.succ.succ.succ) none) (E p b r a) ∧
    realize GroundMem (branchAt φ 3 1 0 2
      (fun i => (ρ i).succ.succ.succ.succ) (fun i => (v i).succ.succ.succ.succ)) (E p b r a)) ↔ _
  rw [hD 0]
  constructor
  · rintro ⟨p,b,r,a,hp,hr,hz,hm,ho,hh⟩
    obtain ⟨q,hq⟩ := D.poset.exactCode p.val hp
    obtain ⟨s,hs⟩ := D.poset.exactCode r.val hr
    obtain ⟨t,a',y,he,hy⟩ := ((CanonicalDecoder.decode_complete_iff enc inj (η x).val).1 ⟨X,hx⟩) _ hm
    obtain ⟨_,ha⟩ := ZFSet.pair_inj.1 he
    have hy' : CanonicalDecoder.decode enc inj a.val = some y := ha ▸ hy
    obtain ⟨g,c,hc,hg,_,w,hw,hsym,hd⟩ := (orbit p b r a).1 ho
    have hforce := (branch p b r a q s hq.symm hs.symm y (g • w) hy' hd).1 hh
    have entry := (CanonicalDecoder.decode_entries enc inj hx s y).2 ⟨a.val,hs ▸ hm,hy'⟩
    exact ⟨q,b.val,g • w,hq ▸ hz,hd,
      Set.mem_iUnion.2 ⟨⟨g,hg⟩,w,⟨c.val,hc,hw,hsym⟩,rfl⟩,s,y,entry,hforce⟩
  · rintro ⟨q,b,w,hz,hw,ho,s,y,hy,hqs,hforce⟩
    obtain ⟨a,ha,hda⟩ := (CanonicalDecoder.decode_entries enc inj hx s y).1 hy
    have hB : b ∈ B'.val := (ZFSet.pair_mem_prod.1 (hz ▸ hzBound)).2
    have hbc := (C).transitive hB B'.property
    let p : T := ⟨enc q,(C).transitive (D.poset.complete q) D.poset.conditions.2⟩
    let r : T := ⟨enc s,(C).transitive (D.poset.complete s) D.poset.conditions.2⟩
    let bc : T := ⟨b,hbc⟩
    let ec : T := ⟨_,(C).transitive ha (η x).2⟩
    let a' : T := ⟨_,(C).transitive (ZFSet.mem_pair.2 (.inr rfl))
      ((C).transitive (ZFSet.mem_pair.2 (.inr rfl)) ec.2)⟩
    obtain ⟨g,d,⟨c,hc,hdc,hsym⟩,hgd⟩ := Set.mem_iUnion.1 ho
    let c' : T := ⟨c,(C).transitive hc (η B).property⟩
    refine ⟨p,bc,r,a',D.poset.complete q,D.poset.complete s,hz,ha,?_,
      (branch p bc r a' q s rfl rfl y w hda hw).2 ⟨hqs,hforce⟩⟩
    have hgd' : g.val • d = w := hgd
    have hdb : CanonicalDecoder.decode enc inj b = some (g.val • d) := by rw [hgd']; exact hw
    exact (orbit p bc r a').2 ⟨g.val,c',hc,g.2,by simp,d,hdc,hsym,hdb⟩

end Image

section Assembly

variable [Small.{u} G]
variable (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
variable (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
local notation "C" => CanonicalDecoder.codedGround enc inj V hV
local notation "T" => GroundType (CanonicalDecoder.codedGround enc inj V hV)
variable (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV)) (H : ℕ → Subgroup G)
variable (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)

def imageF {n} (φ : FirstOrder.Formula (n+2)) : Formula (n+15) :=
  imageAt φ 0 1 2 3 (fun i => (Fin.castAdd 11 i).succ.succ.succ.succ)
    (fun i => (Fin.natAdd n i).succ.succ.succ.succ)

include M D in
theorem image_admitted_ground {n} (φ : FirstOrder.Formula (n+2))
    (ρ : Fin n → Name P) (ρc : Fin n → T)
    (_hρ : ∀ i, CanonicalDecoder.decode enc inj (ρc i).val = some (ρ i))
    (x : Name P) (xc : T) (_hx : CanonicalDecoder.decode enc inj xc.val = some x)
    (B : T) [_small : Small.{u} (codedPool enc inj V hV H B)] (j : ℕ) :
    (C).arena.admits (imageName (ZFPool C H) (orbitPool (H j) (codedPool enc inj V hV H B)) φ ρ x) := by
  obtain ⟨B', hB'⟩ := orbit_bound_ground enc inj V hV M H D B j
  let bound := ZFSet.prod D.poset.conditions.val B'.val
  have hBound : bound ∈ V := prod_ground C M D.poset.conditions.property B'.property
  let ps := Fin.append ρc (ctxParams C M enc H D)
  let η := extend B (extend (D.supports.indexCode j) (extend xc ps))
  let test (z : ZFSet.{u}) := ImageSpec enc inj V hV H φ ρ j z B x
  have correct (z : T) (hz : z.val ∈ bound) :
      realize GroundMem (imageF φ) (extend z η) ↔ test z.val := by
    unfold imageF
    refine imageAt_correct enc inj V hV M H D φ 0 1 2 3 _ _ (extend z η) ?_ ρ ?_ x _hx j rfl B' hz
    · intro i
      change ps (Fin.natAdd n i) = _
      exact Fin.append_right _ _ _
    · intro i
      change CanonicalDecoder.decode enc inj (ps (Fin.castAdd 11 i)).val = some (ρ i)
      rw [show ps (Fin.castAdd 11 i) = ρc i from Fin.append_left _ _ _]
      exact _hρ i
  let root := bound.sep test
  have hRoot : root ∈ V := sep_ground_of_definable C M hBound
    ⟨n+14,imageF φ,η,fun z hz => (correct z hz).symm⟩
  let R := CanonicalDecoder.rootCoding enc inj V hV D.poset.conditions.val D.poset.conditions.property
    D.poset.complete
  let out := imageName (ZFPool C H) (orbitPool (H j) (codedPool enc inj V hV H B)) φ ρ x
  refine ⟨root,hRoot,?_⟩
  refine decode_literal_root C R hRoot ?_ out ?_
  · intro z hz
    obtain ⟨q,b,w,he,hd,_⟩ := (ZFSet.mem_sep.1 hz).2
    exact ⟨q,b,w,he,hd⟩
  · intro q w
    rw [show Name.entries out =
      imageEntries (ZFPool C H) (orbitPool (H j) (codedPool enc inj V hV H B)) φ ρ x
      from entries_imageName _ _ _ _ _]
    constructor
    · intro hw
      obtain ⟨b,hb,hd⟩ := hB' w hw.1
      exact ⟨b,ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2 ⟨D.poset.complete q,hb⟩,q,b,w,rfl,hd,hw⟩,hd⟩
    · rintro ⟨b,hb,hd⟩
      obtain ⟨p,d,y,he,hy,hw⟩ := (ZFSet.mem_sep.1 hb).2
      obtain ⟨hq,hd'⟩ := ZFSet.pair_inj.1 he
      have hqp : q = p := inj hq
      have hwy : w = y := Option.some.inj (hd.symm.trans (hd'.symm ▸ hy))
      exact hqp ▸ hwy ▸ hw

include M D in
/-- Concrete ground Replacement input, derived from the true first-order
forcing definitions and the actual transitive ground's ZF. -/
theorem ground_collect (n : ℕ) (φ : FirstOrder.Formula (n+2))
    (ρ : Fin n → Name P) (x : Name P)
    (_hρ : FirstOrder.EnvIn (ZFPool C H) ρ) (_hx : x ∈ ZFPool C H) :
    Nonempty (GroundReplacementInput C H φ ρ x) := by
  obtain ⟨a,ha,hd⟩ := _hx.1
  choose ac hac hρCode using fun i => (_hρ i).1
  let ρc (i : Fin n) : T := ⟨ac i,hac i⟩
  let xc : T := ⟨a,ha⟩
  obtain ⟨B,hB⟩ := witness_pool_ground enc inj V hV M H D φ ρ ρc hρCode x xc hd
  let pool := codedPool enc inj V hV H B
  have hs : Small.{u} pool := codedPool_small enc inj V hV H B
  refine ⟨⟨pool,hs,codedPool_admitted enc inj V hV H B,hB,?_⟩⟩
  intro j
  exact image_admitted_ground enc inj V hV M H D φ ρ ρc hρCode x xc hd B j

end Assembly

#print axioms witness_pool_ground
#print axioms orbit_bound_ground
#print axioms image_admitted_ground
#print axioms ground_collect

end KYGroundModel.GroundCollection
