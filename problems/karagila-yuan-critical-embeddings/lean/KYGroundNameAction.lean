import KYGroundAtomicDefinability

/-! Ground-coded name action, computed by comparing the moved left root
against the right root recursively. No set of actual name-action pairs is
an input: the only action parameter is the ground graph on conditions. -/
namespace KYGroundModel.GroundNameAction

open KYForcingNames GroundDischarge GroundHS GroundTables GroundAtomic
open KaragilaYuan.InternalLos
open scoped Classical

universe u v
variable {P : Type u} {G : Type v} [Group G] [MulAction G P]

structure ConditionActionCodes (C : CodedGround P) (enc : P → ZFSet.{u}) (g : G) where
  gCode : GroundType C
  conditions : GroundType C
  actions : GroundType C
  complete : ∀ p, enc p ∈ conditions.1
  exactCode : ∀ c ∈ conditions.1, ∃ p, enc p = c
  actionCorrect : ∀ p q, ZFSet.pair gCode.1 (ZFSet.pair (enc p) (enc q)) ∈ actions.1 ↔ g • p = q

def moveLookup (T a b : ZFSet.{u}) : Prop := ZFSet.pair (ZFSet.pair a b) ∅ ∈ T

def moveRow (enc : P → ZFSet.{u}) (g : G) (T a b : ZFSet.{u}) : Prop :=
  (∀ p c, ZFSet.pair (enc p) c ∈ a →
    ∃ q d, ZFSet.pair (enc q) d ∈ b ∧ g • p = q ∧ moveLookup T c d) ∧
  (∀ q d, ZFSet.pair (enc q) d ∈ b →
    ∃ p c, ZFSet.pair (enc p) c ∈ a ∧ g • p = q ∧ moveLookup T c d)

def moveLower (enc : P → ZFSet.{u}) (z w : ZFSet.{u}) : Prop :=
  ∃ a b c d, z = ZFSet.pair c d ∧ w = ZFSet.pair a b ∧ Edge enc a c ∧ Edge enc b d

private noncomputable def leftRank (z : ZFSet.{u}) : Ordinal.{u} :=
  if h : ∃ a b, z = ZFSet.pair a b then h.choose.rank else 0

private theorem leftRank_pair (a b : ZFSet.{u}) : leftRank (ZFSet.pair a b) = a.rank := by
  have h : ∃ x y, ZFSet.pair a b = ZFSet.pair x y := ⟨a,b,rfl⟩
  rw [leftRank, dite_eq_left h]
  exact congrArg ZFSet.rank (ZFSet.pair_inj.mp h.choose_spec.choose_spec).1.symm

theorem moveLower_wf (enc : P → ZFSet.{u}) : WellFounded (moveLower enc) := by
  refine Subrelation.wf (r := InvImage _ leftRank) ?_ (InvImage.wf leftRank wellFounded_lt)
  rintro _ _ ⟨a,b,c,d,rfl,rfl,⟨p,hp⟩,_⟩
  change leftRank (ZFSet.pair c d) < leftRank (ZFSet.pair a b)
  rw [leftRank_pair, leftRank_pair]
  exact CanonicalDecoder.child_rank_lt hp

def moveBit (enc : P → ZFSet.{u}) (g : G) (node T key : ZFSet.{u}) : Prop :=
  ∃ a b, node = ZFSet.pair a b ∧ key = ∅ ∧ moveRow enc g T a b

theorem moveBit_pair (enc : P → ZFSet.{u}) (g : G) (T a b : ZFSet.{u}) :
    moveBit enc g (ZFSet.pair a b) T ∅ ↔ moveRow enc g T a b := by
  constructor
  · rintro ⟨a',b',he,_,h⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp he
    exact h
  · exact fun h ↦ ⟨a,b,rfl,rfl,h⟩

/-- A one-key local recursion comparing translated left child codes to
right child codes, requiring rank reduction on both sides. -/
def moveRule (enc : P → ZFSet.{u}) (g : G) (B : Bounds enc) : Rule.{u} where
  nodes := ZFSet.prod B.left B.right
  keys := {∅}
  lower := moveLower enc
  wf := moveLower_wf enc
  bit := moveBit enc g
  localRule := by
    intro z hz k hk T U agree
    obtain ⟨a,ha,b,hb,rfl⟩ := ZFSet.mem_prod.mp hz
    obtain rfl := ZFSet.mem_singleton.mp hk
    simp only [moveBit_pair]
    have transfer (p q : P) (c d : ZFSet.{u}) (hc : ZFSet.pair (enc p) c ∈ a)
        (hd : ZFSet.pair (enc q) d ∈ b) : moveLookup T c d ↔ moveLookup U c d :=
      agree (ZFSet.pair c d) (ZFSet.pair_mem_prod.mpr
        ⟨B.left_closed a ha c ⟨p,hc⟩,B.right_closed b hb d ⟨q,hd⟩⟩)
        ⟨a,b,c,d,rfl,rfl,⟨p,hc⟩,⟨q,hd⟩⟩ ∅ (ZFSet.mem_singleton.mpr rfl)
    constructor
    · rintro ⟨hL,hR⟩
      constructor
      · intro p c hc
        obtain ⟨q,d,hd,he,h⟩ := hL p c hc
        exact ⟨q,d,hd,he,(transfer p q c d hc hd).mp h⟩
      · intro q d hd
        obtain ⟨p,c,hc,he,h⟩ := hR q d hd
        exact ⟨p,c,hc,he,(transfer p q c d hc hd).mp h⟩
    · rintro ⟨hL,hR⟩
      constructor
      · intro p c hc
        obtain ⟨q,d,hd,he,h⟩ := hL p c hc
        exact ⟨q,d,hd,he,(transfer p q c d hc hd).mpr h⟩
      · intro q d hd
        obtain ⟨p,c,hc,he,h⟩ := hR q d hd
        exact ⟨p,c,hc,he,(transfer p q c d hc hd).mpr h⟩

private theorem child_decodes (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    {a c : ZFSet.{u}} {x : Name P} (ha : CanonicalDecoder.decode enc inj a = some x)
    {r : P} (hr : ZFSet.pair (enc r) c ∈ a) :
    ∃ y, CanonicalDecoder.decode enc inj c = some y := by
  obtain ⟨s,d,y,h,hy⟩ := ((CanonicalDecoder.decode_complete_iff enc inj a).mp ⟨x,ha⟩) _ hr
  have he : c = d := (ZFSet.pair_inj.mp h).2
  exact ⟨y,he.symm ▸ hy⟩

/-- The bits compute actual equality after the given name action.
This uses genuine name recursion, not a presumed equivalence of codes. -/
theorem move_table_agrees (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (g : G) (B : Bounds enc) (T : ZFSet.{u})
    (good : Good (moveRule enc g B) (ZFSet.prod B.left B.right) T)
    {a b : ZFSet.{u}} (ha : a ∈ B.left) (hb : b ∈ B.right) {x y : Name P}
    (hax : CanonicalDecoder.decode enc inj a = some x)
    (hby : CanonicalDecoder.decode enc inj b = some y) :
    moveLookup T a b ↔ g • x = y := by
  have hAll : ∀ a : ZFSet.{u}, a ∈ B.left → ∀ b ∈ B.right, ∀ x y,
      CanonicalDecoder.decode enc inj a = some x → CanonicalDecoder.decode enc inj b = some y →
      (moveLookup T a b ↔ g • x = y) := by
    intro a
    induction a using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
    | h a ih =>
      intro ha b hb x y hax hby
      have sub (p q : P) (c d : ZFSet.{u}) (hc : ZFSet.pair (enc p) c ∈ a)
          (hd : ZFSet.pair (enc q) d ∈ b) (x' y' : Name P)
          (hx' : CanonicalDecoder.decode enc inj c = some x')
          (hy' : CanonicalDecoder.decode enc inj d = some y') :
          moveLookup T c d ↔ g • x' = y' :=
        ih c (CanonicalDecoder.child_rank_lt hc) (B.left_closed a ha c ⟨p,hc⟩)
          d (B.right_closed b hb d ⟨q,hd⟩) x' y' hx' hy'
      refine ((good.exactBit _ (ZFSet.pair_mem_prod.mpr ⟨ha,hb⟩) _
        (ZFSet.mem_singleton.mpr rfl)).trans (moveBit_pair enc g T a b)).trans ?_
      rw [Name.eq_iff_entries, Name.entries_smul]
      constructor
      · rintro ⟨hL,hR⟩
        ext ⟨q,z⟩
        constructor
        · rintro ⟨⟨p,w⟩,hw,he⟩
          obtain ⟨c,hc,hw'⟩ := (CanonicalDecoder.decode_entries enc inj hax p w).mp hw
          obtain ⟨q',d,hd,hq,hh⟩ := hL p c hc
          obtain ⟨w',hw''⟩ := child_decodes enc inj hby hd
          have hm := (CanonicalDecoder.decode_entries enc inj hby q' w').mpr ⟨d,hd,hw''⟩
          have hs := (sub p q' c d hc hd w w' hw' hw'').mp hh
          have he' : (q',w') = (q,z) := (Prod.ext hq hs).symm.trans he
          exact he' ▸ hm
        · intro hz
          obtain ⟨d,hd,hz'⟩ := (CanonicalDecoder.decode_entries enc inj hby q z).mp hz
          obtain ⟨p,c,hc,hq,hh⟩ := hR q d hd
          obtain ⟨w,hw⟩ := child_decodes enc inj hax hc
          exact ⟨(p,w),(CanonicalDecoder.decode_entries enc inj hax p w).mpr ⟨c,hc,hw⟩,
            Prod.ext hq ((sub p q c d hc hd w z hw hz').mp hh)⟩
      · intro h
        constructor
        · intro p c hc
          obtain ⟨w,hw⟩ := child_decodes enc inj hax hc
          have hmem : (g • p,g • w) ∈ y.entries := h ▸
            Set.mem_image_of_mem _ ((CanonicalDecoder.decode_entries enc inj hax p w).mpr ⟨c,hc,hw⟩)
          obtain ⟨d,hd,hd'⟩ := (CanonicalDecoder.decode_entries enc inj hby _ _).mp hmem
          exact ⟨g • p,d,hd,rfl,(sub p (g • p) c d hc hd w (g • w) hw hd').mpr rfl⟩
        · intro q d hd
          obtain ⟨z,hz⟩ := child_decodes enc inj hby hd
          have hm := (CanonicalDecoder.decode_entries enc inj hby q z).mpr ⟨d,hd,hz⟩
          obtain ⟨⟨p,w⟩,hw,he⟩ := h.symm ▸ hm
          obtain ⟨c,hc,hc'⟩ := (CanonicalDecoder.decode_entries enc inj hax p w).mp hw
          exact ⟨p,c,hc,(Prod.mk.inj he).1,
            (sub p q c d hc hd w z hc' hz).mpr (Prod.mk.inj he).2⟩
  exact hAll a ha b hb x y hax hby

#print axioms moveRule
#print axioms move_table_agrees


private theorem kpair_ground (C : CodedGround P) (M : GroundModelZF C)
    {a b : ZFSet.{u}} (ha : a ∈ C.ground) (hb : b ∈ C.ground) :
    ZFSet.pair a b ∈ C.ground :=
  pair_ground C M (singleton_ground C M ha) (pair_ground C M ha hb)

private theorem kpair_components (C : CodedGround P) {a b : ZFSet.{u}}
    (h : ZFSet.pair a b ∈ C.ground) : a ∈ C.ground ∧ b ∈ C.ground := by
  have hg : ({a,b} : ZFSet.{u}) ∈ C.ground := C.transitive (ZFSet.mem_pair.mpr (.inr rfl)) h
  exact ⟨C.transitive (ZFSet.mem_pair.mpr (.inl rfl)) hg,
    C.transitive (ZFSet.mem_pair.mpr (.inr rfl)) hg⟩

def innerPairAt {n : ℕ} (Ggraph g p q : Fin n) : Formula n :=
  .ex (.and (pairAt 0 p.succ q.succ) (pairMemAt Ggraph.succ g.succ 0))

theorem realize_innerPairAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (Ggraph g p q : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (innerPairAt Ggraph g p q) ρ ↔
      ZFSet.pair (ρ g).1 (ZFSet.pair (ρ p).1 (ρ q).1) ∈ (ρ Ggraph).1 := by
  simp only [innerPairAt, realize, ground_realize_pairAt C M, realize_pairMemAt C M]
  constructor
  · rintro ⟨z,hz,h⟩
    exact hz ▸ h
  · intro h
    exact ⟨⟨_,kpair_ground C M (ρ p).2 (ρ q).2⟩,rfl,h⟩

def lookupAt {n : ℕ} (T a b zero : Fin n) : Formula n :=
  .ex (.and (pairAt 0 a.succ b.succ) (pairMemAt T.succ 0 zero.succ))

theorem realize_lookupAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (T a b zero : Fin n) (ρ : Fin n → GroundType C) (hz : (ρ zero).1 = ∅) :
    realize GroundMem (lookupAt T a b zero) ρ ↔ moveLookup (ρ T).1 (ρ a).1 (ρ b).1 := by
  simp only [lookupAt, realize, ground_realize_pairAt C M, realize_pairMemAt C M]
  constructor
  · rintro ⟨z,hz',h⟩
    change ZFSet.pair z.1 (ρ zero).1 ∈ (ρ T).1 at h
    change z.1 = ZFSet.pair (ρ a).1 (ρ b).1 at hz'
    rwa [hz',hz] at h
  · intro h
    refine ⟨⟨_,kpair_ground C M (ρ a).2 (ρ b).2⟩,rfl,?_⟩
    change ZFSet.pair (ZFSet.pair (ρ a).1 (ρ b).1) (ρ zero).1 ∈ (ρ T).1
    rwa [hz]

def moveLowerAt {n : ℕ} (lo hi conditions : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (.and (pairAt lo.succ.succ.succ.succ 1 0)
    (.and (pairAt hi.succ.succ.succ.succ 3 2)
      (.and (childAt 3 1 conditions.succ.succ.succ.succ)
        (childAt 2 0 conditions.succ.succ.succ.succ)))))))

theorem realize_moveLowerAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (g : G) (D : ConditionActionCodes C enc g) {n : ℕ}
    (lo hi conditions : Fin n) (ρ : Fin n → GroundType C)
    (hc : ρ conditions = D.conditions) (he : C.condCode = enc) :
    realize GroundMem (moveLowerAt lo hi conditions) ρ ↔ moveLower enc (ρ lo).1 (ρ hi).1 := by
  simp only [moveLowerAt,realize,ground_realize_pairAt C M]
  have htest (a b c d : GroundType C) :
      let e := extend d (extend c (extend b (extend a ρ)))
      (realize GroundMem (childAt 3 1 conditions.succ.succ.succ.succ) e ↔ Edge enc a.1 c.1) ∧
      (realize GroundMem (childAt 2 0 conditions.succ.succ.succ.succ) e ↔ Edge enc b.1 d.1) := by
    let e := extend d (extend c (extend b (extend a ρ)))
    have hc' : (e conditions.succ.succ.succ.succ).1 = D.conditions.1 := congrArg Subtype.val hc
    have h1 p : C.condCode p ∈ (e conditions.succ.succ.succ.succ).1 := by
      rw [he,hc']; exact D.complete p
    have h2 x (hx : x ∈ (e conditions.succ.succ.succ.succ).1) : ∃ p, C.condCode p = x := by
      rw [he]; exact D.exactCode x (hc' ▸ hx)
    exact ⟨(realize_childAt C M 3 1 conditions.succ.succ.succ.succ e h1 h2).trans
      (by simp only [CodeChild, Edge, he]; rfl),
      (realize_childAt C M 2 0 conditions.succ.succ.succ.succ e h1 h2).trans
      (by simp only [CodeChild, Edge, he]; rfl)⟩
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hl,hr⟩
    exact ⟨a.1,b.1,c.1,d.1,ha,hb,(htest a b c d).1.mp hl,(htest a b c d).2.mp hr⟩
  · rintro ⟨a,b,c,d,ha,hb,hl,hr⟩
    obtain ⟨hc,hd⟩ := kpair_components C (ha ▸ (ρ lo).2)
    obtain ⟨hx,hy⟩ := kpair_components C (hb ▸ (ρ hi).2)
    let a' : GroundType C := ⟨a,hx⟩
    let b' : GroundType C := ⟨b,hy⟩
    let c' : GroundType C := ⟨c,hc⟩
    let d' : GroundType C := ⟨d,hd⟩
    exact ⟨a',b',c',d',ha,hb,(htest a' b' c' d').1.mpr hl,(htest a' b' c' d').2.mpr hr⟩

private def moveSliceAt {n : ℕ} (forward : Bool)
    (T a b conditions actions g zero : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.imp
    (.and (.mem 1 conditions.succ.succ)
      (pairMemAt (if forward then a.succ.succ else b.succ.succ) 1 0))
    (.ex (.ex (.and (.mem 1 conditions.succ.succ.succ.succ)
      (.and (pairMemAt (if forward then b.succ.succ.succ.succ else a.succ.succ.succ.succ) 1 0)
        (.and (innerPairAt actions.succ.succ.succ.succ g.succ.succ.succ.succ
          (if forward then 3 else 1) (if forward then 1 else 3))
          (lookupAt T.succ.succ.succ.succ (if forward then 2 else 0)
            (if forward then 0 else 2) zero.succ.succ.succ.succ))))))))

private theorem realize_moveSliceAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (g : G) (D : ConditionActionCodes C enc g)
    {n : ℕ} (forward : Bool) (T a b conditions actions gi zero : Fin n)
    (ρ : Fin n → GroundType C) (hc : ρ conditions = D.conditions)
    (hg : ρ gi = D.gCode) (hA : ρ actions = D.actions) (hz : (ρ zero).1 = ∅) :
    realize GroundMem (moveSliceAt forward T a b conditions actions gi zero) ρ ↔
      (if forward then
        ∀ p c, ZFSet.pair (enc p) c ∈ (ρ a).1 →
          ∃ q d, ZFSet.pair (enc q) d ∈ (ρ b).1 ∧ g • p = q ∧ moveLookup (ρ T).1 c d
      else
        ∀ q d, ZFSet.pair (enc q) d ∈ (ρ b).1 →
          ∃ p c, ZFSet.pair (enc p) c ∈ (ρ a).1 ∧ g • p = q ∧ moveLookup (ρ T).1 c d) := by
  have shape :
      realize GroundMem (moveSliceAt forward T a b conditions actions gi zero) ρ ↔
      ∀ p c : GroundType C, p.1 ∈ D.conditions.1 ∧
        ZFSet.pair p.1 c.1 ∈ (if forward then (ρ a).1 else (ρ b).1) →
        ∃ q d : GroundType C, q.1 ∈ D.conditions.1 ∧
          ZFSet.pair q.1 d.1 ∈ (if forward then (ρ b).1 else (ρ a).1) ∧
          ZFSet.pair D.gCode.1 (ZFSet.pair (if forward then p.1 else q.1) (if forward then q.1 else p.1))
            ∈ D.actions.1 ∧
          moveLookup (ρ T).1 (if forward then c.1 else d.1) (if forward then d.1 else c.1) := by
    cases forward <;>
      simp only [moveSliceAt, Axioms.realize_all, Axioms.realize_imp, realize_pairMemAt C M,
        realize_innerPairAt C M, Bool.false_eq_true, ↓reduceIte, realize] <;>
      apply forall_congr' <;> intro p <;>
      apply forall_congr' <;> intro c <;>
      apply imp_congr <;>
      first
      | change (p.1 ∈ (ρ conditions).1 ∧ _) ↔ _
        rw [hc]
        rfl
      | apply exists_congr
        intro q
        apply exists_congr
        intro d
        refine and_congr ?_ (Iff.rfl.and (and_congr ?_ ?_))
        · change q.1 ∈ (ρ conditions).1 ↔ _
          rw [hc]
        · change ZFSet.pair (ρ gi).1 _ ∈ (ρ actions).1 ↔ _
          rw [hg,hA]
          rfl
        · exact realize_lookupAt C M _ _ _ _ _ hz
  rw [shape]
  have cground {a p c : ZFSet.{u}} (ha : a ∈ C.ground) (h : ZFSet.pair p c ∈ a) : c ∈ C.ground :=
    (kpair_components C (C.transitive h ha)).2
  cases forward
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h q d hd
      let qo : GroundType C := ⟨enc q,C.transitive (D.complete q) D.conditions.2⟩
      let dd : GroundType C := ⟨d,cground (ρ b).2 hd⟩
      obtain ⟨p,c,hp,hc,hact,ht⟩ := h qo dd ⟨D.complete q,hd⟩
      obtain ⟨r,hr⟩ := D.exactCode p.1 hp
      refine ⟨r,c.1,hr.symm ▸ hc,(D.actionCorrect r q).mp ?_,ht⟩
      rwa [hr]
    · intro h q d hh
      obtain ⟨s,hs⟩ := D.exactCode q.1 hh.1
      have hd : ZFSet.pair (enc s) d.1 ∈ (ρ b).1 := hs.symm ▸ hh.2
      obtain ⟨r,c,hc,hact,ht⟩ := h s d.1 hd
      refine ⟨⟨enc r,C.transitive (D.complete r) D.conditions.2⟩,
        ⟨c,cground (ρ a).2 hc⟩,D.complete r,hc,?_,ht⟩
      exact hs ▸ (D.actionCorrect r s).mpr hact
  · simp only [↓reduceIte]
    constructor
    · intro h p c hc
      let po : GroundType C := ⟨enc p,C.transitive (D.complete p) D.conditions.2⟩
      let cc : GroundType C := ⟨c,cground (ρ a).2 hc⟩
      obtain ⟨q,d,hq,hd,hact,ht⟩ := h po cc ⟨D.complete p,hc⟩
      obtain ⟨s,hs⟩ := D.exactCode q.1 hq
      refine ⟨s,d.1,hs.symm ▸ hd,(D.actionCorrect p s).mp ?_,ht⟩
      rwa [hs]
    · intro h p c hh
      obtain ⟨r,hr⟩ := D.exactCode p.1 hh.1
      have hc : ZFSet.pair (enc r) c.1 ∈ (ρ a).1 := hr.symm ▸ hh.2
      obtain ⟨s,d,hd,hact,ht⟩ := h r c.1 hc
      refine ⟨⟨enc s,C.transitive (D.complete s) D.conditions.2⟩,
        ⟨d,cground (ρ b).2 hd⟩,D.complete s,hd,?_,ht⟩
      exact hr ▸ (D.actionCorrect r s).mpr hact


def moveRowAt {n : ℕ} (node T key conditions actions g zero : Fin n) : Formula n :=
  .and (.eq key zero)
    (.ex (.ex (.and (pairAt node.succ.succ 1 0)
      (.and
        (moveSliceAt true T.succ.succ 1 0 conditions.succ.succ actions.succ.succ g.succ.succ zero.succ.succ)
        (moveSliceAt false T.succ.succ 1 0 conditions.succ.succ actions.succ.succ g.succ.succ zero.succ.succ)))))

theorem realize_moveRowAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (g : G) (D : ConditionActionCodes C enc g)
    {n : ℕ} (node T key conditions actions gi zero : Fin n)
    (ρ : Fin n → GroundType C) (hc : ρ conditions = D.conditions)
    (hg : ρ gi = D.gCode) (hA : ρ actions = D.actions) (hz : (ρ zero).1 = ∅) :
    realize GroundMem (moveRowAt node T key conditions actions gi zero) ρ ↔
      moveBit enc g (ρ node).1 (ρ T).1 (ρ key).1 := by
  rw [show realize GroundMem (moveRowAt node T key conditions actions gi zero) ρ ↔
    (ρ key).1 = ∅ ∧ ∃ a b : GroundType C, (ρ node).1 = ZFSet.pair a.1 b.1 ∧
      moveRow enc g (ρ T).1 a.1 b.1 by
    simp only [moveRowAt,realize,ground_realize_pairAt C M]
    apply and_congr
    · exact ⟨fun h ↦ (congrArg Subtype.val h).trans hz, fun h ↦ Subtype.ext (h.trans hz.symm)⟩
    · apply exists_congr
      intro a
      apply exists_congr
      intro b
      refine Iff.rfl.and (Iff.and ?_ ?_)
      · exact realize_moveSliceAt C M enc g D true _ _ _ _ _ _ _ _ hc hg hA hz
      · exact realize_moveSliceAt C M enc g D false _ _ _ _ _ _ _ _ hc hg hA hz]
  constructor
  · rintro ⟨hk,a,b,hn,h⟩
    exact ⟨a.1,b.1,hn,hk,h⟩
  · rintro ⟨a,b,hn,hk,h⟩
    obtain ⟨ha,hb⟩ := kpair_components C (hn ▸ (ρ node).2)
    exact ⟨hk,⟨a,ha⟩,⟨b,hb⟩,hn,h⟩

private def moveParams (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (g : G) (D : ConditionActionCodes C enc g) : Fin 4 → GroundType C :=
  extend D.conditions (extend D.actions (extend D.gCode
    (extend ⟨∅,empty_ground C M⟩ Axioms.emptyEnv)))

def movePresentation (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (g : G) (B : Bounds enc)
    (D : ConditionActionCodes C enc g) (he : C.condCode = enc) : RulePresentation C (moveRule enc g B) where
  parameters := 4
  env := moveParams C M enc g D
  lowerFormula := moveLowerAt 0 1 2
  bitFormula := moveRowAt 0 1 2 3 4 5 6
  lower_correct a b :=
    realize_moveLowerAt C M enc g D 0 1 2
      (extend a (extend b (moveParams C M enc g D))) rfl he
  bit_correct a T i :=
    realize_moveRowAt C M enc g D 0 1 2 3 4 5 6
      (extend a (extend T (extend i (moveParams C M enc g D)))) rfl rfl rfl rfl

theorem moveGroundRules (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (g : G) (B : Bounds enc)
    (D : ConditionActionCodes C enc g) (he : C.condCode = enc)
    (hL : B.left ∈ C.ground) (hR : B.right ∈ C.ground) :
    GroundRules C (moveRule enc g B) :=
  groundRulesOfPresentation C M _ (movePresentation C M enc g B D he)
    (prod_ground C M hL hR) (singleton_ground C M (empty_ground C M))

/-- Constructs the actual move table in the transitive coded ground from
the condition action alone; its entries agree with moving both names. -/
theorem move_table_in_ground (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (g : G) (B : Bounds enc)
    (D : ConditionActionCodes C enc g) (he : C.condCode = enc)
    (hL : B.left ∈ C.ground) (hR : B.right ∈ C.ground) :
    ∃ T ∈ C.ground, ∀ a ∈ B.left, ∀ b ∈ B.right, ∀ x y,
      CanonicalDecoder.decode enc inj a = some x → CanonicalDecoder.decode enc inj b = some y →
      (moveLookup T a b ↔ g • x = y) := by
  obtain ⟨T,hg,good⟩ := total_ground_table C M _ (moveGroundRules C M enc g B D he hL hR)
  exact ⟨T,hg,fun _ ha _ hb _ _ hx hy ↦ move_table_agrees enc inj g B T good ha hb hx hy⟩

#print axioms realize_moveRowAt
#print axioms move_table_in_ground


def moveTableAt {n : ℕ} (nodes T conditions actions gi zero : Fin n) : Formula n :=
  .and (Axioms.all (Axioms.imp (.mem 0 T.succ)
    (.ex (.and (.mem 0 nodes.succ.succ) (pairAt 1 0 zero.succ.succ)))))
    (Axioms.all (Axioms.imp (.mem 0 nodes.succ)
      (Axioms.equiv (pairMemAt T.succ 0 zero.succ)
        (moveRowAt 0 T.succ zero.succ conditions.succ actions.succ gi.succ zero.succ))))

theorem realize_moveTableAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (g : G) (D : ConditionActionCodes C enc g)
    (B : Bounds enc) {n : ℕ} (nodes T conditions actions gi zero : Fin n)
    (ρ : Fin n → GroundType C)
    (hn : (ρ nodes).1 = ZFSet.prod B.left B.right)
    (hc : ρ conditions = D.conditions) (hg : ρ gi = D.gCode)
    (hA : ρ actions = D.actions) (hz : (ρ zero).1 = ∅) :
    realize GroundMem (moveTableAt nodes T conditions actions gi zero) ρ ↔
      Good (moveRule enc g B) (ZFSet.prod B.left B.right) (ρ T).1 := by
  rw [show realize GroundMem (moveTableAt nodes T conditions actions gi zero) ρ ↔
    (∀ r : GroundType C, r.1 ∈ (ρ T).1 → ∃ a : GroundType C, a.1 ∈ (ρ nodes).1 ∧
      r.1 = ZFSet.pair a.1 ∅) ∧
    (∀ a : GroundType C, a.1 ∈ (ρ nodes).1 →
      (ZFSet.pair a.1 ∅ ∈ (ρ T).1 ↔ moveBit enc g a.1 (ρ T).1 ∅)) by
    simp only [moveTableAt, Axioms.realize_all, Axioms.realize_imp, Axioms.realize_equiv,
      realize_pairMemAt C M, ground_realize_pairAt C M, realize]
    apply and_congr
    · apply forall_congr'
      intro r
      apply imp_congr_right
      intro _
      apply exists_congr
      intro a
      apply Iff.rfl.and
      change r.1 = ZFSet.pair a.1 (ρ zero).1 ↔ _
      rw [hz]
    · apply forall_congr'
      intro a
      apply imp_congr_right
      intro _
      have h := realize_moveRowAt C M enc g D 0 T.succ zero.succ conditions.succ actions.succ
        gi.succ zero.succ (extend a ρ) hc hg hA hz
      change (ZFSet.pair a.1 (ρ zero).1 ∈ (ρ T).1 ↔ _) ↔ _
      rw [h]
      change (_ ↔ moveBit enc g a.1 (ρ T).1 (ρ zero).1) ↔ _
      rw [hz]]
  constructor
  · rintro ⟨hbound,hbit⟩
    refine ⟨fun _ h => h, ?_, fun _ _ _ h _ => h, ?_⟩
    · intro x hx
      obtain ⟨a,ha,hx'⟩ := hbound ⟨x,C.transitive hx (ρ T).2⟩ hx
      exact ZFSet.mem_prod.mpr ⟨a.1,hn ▸ ha,∅,ZFSet.mem_singleton.mpr rfl,hx'⟩
    · intro a ha i hi
      have he : i = ∅ := ZFSet.mem_singleton.mp hi
      subst i
      have ha' : a ∈ (ρ nodes).1 := hn.symm ▸ ha
      exact hbit ⟨a,C.transitive ha' (ρ nodes).2⟩ ha'
  · intro h
    constructor
    · intro x hx
      obtain ⟨a,ha,i,hi,hxe⟩ := ZFSet.mem_prod.mp (h.bounded hx)
      have hei : i = ∅ := ZFSet.mem_singleton.mp hi
      have ha' : a ∈ (ρ nodes).1 := hn.symm ▸ ha
      exact ⟨⟨a,C.transitive ha' (ρ nodes).2⟩,ha',hei ▸ hxe⟩
    · intro a ha
      exact h.exactBit _ (hn ▸ ha) ∅ (ZFSet.mem_singleton.mpr rfl)

private def moveBounds (C : CodedGround P) (enc : P → ZFSet.{u}) (g : G)
    (D : ConditionActionCodes C enc g) (B : GroundType C) (hB : B.1.IsTransitive) : Bounds enc where
  left := B.1
  right := B.1
  conditions := D.conditions.1
  left_closed := by
    rintro a ha b ⟨r,hr⟩
    have h1 := hB.mem_trans hr ha
    have h2 := hB.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) h1
    exact hB.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) h2
  right_closed := by
    rintro a ha b ⟨r,hr⟩
    have h1 := hB.mem_trans hr ha
    have h2 := hB.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) h1
    exact hB.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) h2
  cond_mem := D.complete
  cond_exact := D.exactCode

/-- Ground formula for the entire action comparison. Every quantified
object, including the recursion table, is a ground set. -/
def moveQueryAt {n : ℕ} (a b conditions actions gi zero : Fin n) : Formula n :=
  let A := a.succ.succ.succ
  let B := b.succ.succ.succ
  .ex (.ex (.ex (.and (GroundRank.transAt 2)
    (.and (.mem A 2) (.and (.mem B 2) (.and (prodAt 1 2 2)
      (.and (moveTableAt 1 0 conditions.succ.succ.succ actions.succ.succ.succ gi.succ.succ.succ zero.succ.succ.succ)
        (lookupAt 0 A B zero.succ.succ.succ))))))))

theorem realize_moveQueryAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (g : G)
    (D : ConditionActionCodes C enc g) (he : C.condCode = enc)
    {n : ℕ} (a b conditions actions gi zero : Fin n) (ρ : Fin n → GroundType C)
    (hc : ρ conditions = D.conditions) (hg : ρ gi = D.gCode)
    (hA : ρ actions = D.actions) (hz : (ρ zero).1 = ∅)
    {x y : Name P} (hax : CanonicalDecoder.decode enc inj (ρ a).1 = some x)
    (hby : CanonicalDecoder.decode enc inj (ρ b).1 = some y) :
    realize GroundMem (moveQueryAt a b conditions actions gi zero) ρ ↔ g • x = y := by
  rw [show realize GroundMem (moveQueryAt a b conditions actions gi zero) ρ ↔
    ∃ B N T : GroundType C, B.1.IsTransitive ∧ (ρ a).1 ∈ B.1 ∧ (ρ b).1 ∈ B.1 ∧
      N.1 = ZFSet.prod B.1 B.1 ∧
      realize GroundMem (moveTableAt 1 0 conditions.succ.succ.succ actions.succ.succ.succ
        gi.succ.succ.succ zero.succ.succ.succ) (extend T (extend N (extend B ρ))) ∧
      moveLookup T.1 (ρ a).1 (ρ b).1 by
    simp only [moveQueryAt,realize, GroundRank.realize_transAt C, realize_prodAt C M]
    apply exists_congr
    intro B
    apply exists_congr
    intro N
    apply exists_congr
    intro T
    exact Iff.rfl.and (Iff.rfl.and (Iff.rfl.and (Iff.rfl.and (Iff.rfl.and
      (realize_lookupAt C M 0 a.succ.succ.succ b.succ.succ.succ zero.succ.succ.succ _ hz)))))]
  constructor
  · rintro ⟨B,N,T,hB,ha,hb,hN,hT,hm⟩
    let Bd := moveBounds C enc g D B hB
    have good := (realize_moveTableAt C M enc g D Bd 1 0 conditions.succ.succ.succ actions.succ.succ.succ gi.succ.succ.succ zero.succ.succ.succ
      (extend T (extend N (extend B ρ))) hN hc hg hA hz).mp hT
    exact (move_table_agrees enc inj g Bd T.1 good ha hb hax hby).mp hm
  · intro hmm
    let ab : GroundType C := ⟨{(ρ a).1,(ρ b).1},pair_ground C M (ρ a).2 (ρ b).2⟩
    obtain ⟨B,hab,hB,_⟩ := GroundRank.exists_least_ground_transitive C M ab
    have ha : (ρ a).1 ∈ B.1 := hB.mem_trans (ZFSet.mem_pair.mpr (.inl rfl)) hab
    have hb : (ρ b).1 ∈ B.1 := hB.mem_trans (ZFSet.mem_pair.mpr (.inr rfl)) hab
    let Bd := moveBounds C enc g D B hB
    obtain ⟨T,hTg,good⟩ := total_ground_table C M _ (moveGroundRules C M enc g Bd D he B.2 B.2)
    let Tc : GroundType C := ⟨T,hTg⟩
    let N : GroundType C := ⟨ZFSet.prod B.1 B.1,prod_ground C M B.2 B.2⟩
    exact ⟨B,N,Tc,hB,ha,hb,rfl,(realize_moveTableAt C M enc g D Bd 1 0 conditions.succ.succ.succ actions.succ.succ.succ gi.succ.succ.succ zero.succ.succ.succ
      (extend Tc (extend N (extend B ρ))) rfl hc hg hA hz).mpr good,
      (move_table_agrees enc inj g Bd T good ha hb hax hby).mpr hmm⟩

#print axioms realize_moveQueryAt

end KYGroundModel.GroundNameAction
