import KYGroundRank
import KYWBaseClosure

set_option maxHeartbeats 350000
set_option Elab.async false

/-! Internal well-foundedness of a ground-coded relation suffices for
external well-foundedness once the rank table is constructed in the ground.
Unlike an ambient descending sequence, the bad sets in the induction below
are exact ground Separation sets. -/
namespace KYGroundModel.GroundRelationRecursion
open KYForcingNames GroundDischarge GroundHS GroundCollection
open KaragilaYuan.InternalLos
open KYGroundModel.WBaseClosure
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def Edge (R : T) (b a : T) : Prop :=
  ZFSet.pair b.val a.val ∈ R.val

def InternalWF (D R : T) : Prop :=
  ∀ B : T, B.val ⊆ D.val → (∃ a : T, a.val ∈ B.val) →
    ∃ a : T, a.val ∈ B.val ∧ ∀ b : T, b.val ∈ B.val → ¬ Edge C R b a

include M in
/-- Exact induction for a pure ground formula, not an arbitrary external
subset of the carrier. Separation supplies the actual counterexample set. -/
theorem internal_induction {D R : T} (wf : InternalWF C D R)
    {n} (φ : Formula (n+1)) (ρ : Fin n → T)
    (progress : ∀ a : T, a.val ∈ D.val →
      (∀ b : T, b.val ∈ D.val → Edge C R b a → realize GroundMem φ (extend b ρ)) →
      realize GroundMem φ (extend a ρ)) :
    ∀ a : T, a.val ∈ D.val → realize GroundMem φ (extend a ρ) := by
  obtain ⟨B,hB⟩ := modelSep C M (Formula.not φ) ρ D
  have hBD : B.val ⊆ D.val := by
    intro z hz
    exact ((hB ⟨z,C.transitive hz B.property⟩).1 hz).1
  intro a ha
  by_contra hBad
  obtain ⟨x,hx,hxmin⟩ := wf B hBD ⟨a,(hB a).2 ⟨ha,hBad⟩⟩
  refine ((hB x).1 hx).2 (progress x (hBD hx) ?_)
  intro y hy hyx
  by_contra h
  exact hxmin y ((hB y).2 ⟨hy,h⟩) hyx

def subsetsAt {n} (a b : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 a.succ) (.mem 0 b.succ))

theorem realize_subsetsAt {n} (a b : Fin n) (ρ : Fin n → T) :
    realize GroundMem (subsetsAt a b) ρ ↔ (ρ a).val ⊆ (ρ b).val := by
  simp only [subsetsAt,Axioms.realize_all,Axioms.realize_imp,realize]
  exact ⟨fun h _ hz => h ⟨_,C.transitive hz (ρ a).property⟩ hz,fun h _ hz => h hz⟩

def Down (D R E : T) : Prop :=
  E.val ⊆ D.val ∧ ∀ a : T, a.val ∈ E.val →
    ∀ b : T, b.val ∈ D.val → Edge C R b a → b.val ∈ E.val

def downAt {n} (D R E : Fin n) : Formula n :=
  .and (subsetsAt E D)
    (Axioms.all (Axioms.imp (.mem 0 E.succ)
      (Axioms.all (Axioms.imp (.and (.mem 0 D.succ.succ) (pairMemAt R.succ.succ 0 1))
        (.mem 0 E.succ.succ)))))

include M in
theorem realize_downAt {n} (D R E : Fin n) (ρ : Fin n → T) :
    realize GroundMem (downAt D R E) ρ ↔ Down C (ρ D) (ρ R) (ρ E) := by
  simp only [downAt,Down,realize_subsetsAt C,Axioms.realize_all,Axioms.realize_imp,
    realize_pairMemAt C M,realize,Edge]
  exact and_congr_right fun _ => ⟨fun h a ha b hb hr => h a ha b ⟨hb,hr⟩,
    fun h a ha b hr => h a ha b hr.1 hr.2⟩

def leastDownAt {n} (D R a E : Fin n) : Formula n :=
  .and (downAt D R E) (.and (.mem a E)
    (Axioms.all (Axioms.imp (.and (downAt D.succ R.succ 0) (.mem a.succ 0))
      (subsetsAt E.succ 0))))

def LeastDown (D R a E : T) : Prop :=
  Down C D R E ∧ a.val ∈ E.val ∧
    ∀ B : T, Down C D R B → a.val ∈ B.val → E.val ⊆ B.val

include M in
theorem realize_leastDownAt {n} (D R a E : Fin n) (ρ : Fin n → T) :
    realize GroundMem (leastDownAt D R a E) ρ ↔ LeastDown C (ρ D) (ρ R) (ρ a) (ρ E) := by
  simp only [leastDownAt,LeastDown,Axioms.realize_all,Axioms.realize_imp,
    realize_downAt (M:=M),realize_subsetsAt C,realize]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h B hD ha => h B ⟨hD,ha⟩,fun h B hB => h B hB.1 hB.2⟩

theorem leastDown_unique {D R a E F : T}
    (hE : LeastDown C D R a E) (hF : LeastDown C D R a F) : E = F :=
  Subtype.ext (ZFSet.ext fun _z =>
    ⟨fun hz => hE.2.2 F hF.1 hF.2.1 hz,fun hz => hF.2.2 E hE.1 hE.2.1 hz⟩)

include M in
theorem exists_leastDown (D R a : T) (ha : a.val ∈ D.val) :
    ∃ E : T, LeastDown C D R a E := by
  let φ : Formula 4 := Axioms.all (Axioms.imp (.and (downAt 2 3 0) (.mem 4 0)) (.mem 1 0))
  obtain ⟨E,hE⟩ := modelSep (n:=3) C M φ ![D,R,a] D
  have exact (x : T) : x.val ∈ E.val ↔
      x.val ∈ D.val ∧ ∀ B : T, Down C D R B → a.val ∈ B.val → x.val ∈ B.val := by
    refine (hE x).trans ((Iff.rfl).and ?_)
    simp only [φ,Axioms.realize_all,Axioms.realize_imp,realize_downAt (M:=M),realize]
    change (∀ B : T, Down C D R B ∧ a.val ∈ B.val → x.val ∈ B.val) ↔ _
    exact ⟨fun h B hD ha => h B ⟨hD,ha⟩,fun h B hB => h B hB.1 hB.2⟩
  refine ⟨E,⟨?_,?_⟩,(exact a).2 ⟨ha,fun _ _ h => h⟩,?_⟩
  · intro z hz
    exact ((exact ⟨z,C.transitive hz E.property⟩).1 hz).1
  · intro x hx b hb hbx
    exact (exact b).2 ⟨hb,fun B hBD haB => hBD.2 x (((exact x).1 hx).2 B hBD haB) b hb hbx⟩
  · intro B hBD haB z hz
    exact ((exact ⟨z,C.transitive hz E.property⟩).1 hz).2 B hBD haB

/-- Exact partial membership-rank recursion. If a table of this kind is
total, an actual membership rank witnesses external well-foundedness. -/
structure RankTable (R E F : T) : Prop where
  total : ∀ a : T, a.val ∈ E.val → ∃ v : T, Edge C F a v
  shape : ∀ p : T, p.val ∈ F.val →
    ∃ a v : T, a.val ∈ E.val ∧ p.val = ZFSet.pair a.val v.val
  step : ∀ a v : T, a.val ∈ E.val → Edge C F a v →
    ∀ z : T, z.val ∈ v.val ↔ ∃ b : T, b.val ∈ E.val ∧ Edge C R b a ∧ Edge C F b z

def rankTableAt {n} (R E F : Fin n) : Formula n :=
  .and (Axioms.all (Axioms.imp (.mem 0 E.succ) (.ex (pairMemAt F.succ.succ 1 0))))
    (.and (Axioms.all (Axioms.imp (.mem 0 F.succ)
      (.ex (.ex (.and (.mem 1 E.succ.succ.succ) (pairAt 2 1 0))))))
    (Axioms.all (Axioms.all (Axioms.imp
      (.and (.mem 1 E.succ.succ) (pairMemAt F.succ.succ 1 0))
      (Axioms.all (Axioms.equiv (.mem 0 1)
        (.ex (.and (.mem 0 E.succ.succ.succ.succ)
          (.and (pairMemAt R.succ.succ.succ.succ 0 3)
            (pairMemAt F.succ.succ.succ.succ 0 1))))))))))

include M in
theorem realize_rankTableAt {n} (R E F : Fin n) (ρ : Fin n → T) :
    realize GroundMem (rankTableAt R E F) ρ ↔ RankTable C (ρ R) (ρ E) (ρ F) := by
  simp only [rankTableAt, Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,realize,
    realize_pairMemAt C M,ground_realize_pairAt C M]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,fun x v hx hv => c x v ⟨hx,hv⟩⟩,
    fun h => ⟨h.total,h.shape,fun x v hv => h.step x v hv.1 hv.2⟩⟩

include M in
theorem agree {D R E F H J : T} (wf : InternalWF C D R)
    (hE : Down C D R E) (hH : Down C D R H)
    (hF : RankTable C R E F) (hJ : RankTable C R H J) :
    ∀ a v w : T, a.val ∈ E.val → a.val ∈ H.val →
      Edge C F a v → Edge C J a w → v = w := by
  let φ : Formula 5 := .ex (.ex (.and (.mem 2 3) (.and (pairMemAt 4 2 1)
    (.and (pairMemAt 5 2 0) (.not (.eq 1 0))))))
  have bad (x : T) : realize GroundMem φ (extend x ![H,F,J, D]) ↔
      ∃ v w : T, x.val ∈ H.val ∧ Edge C F x v ∧ Edge C J x w ∧ v ≠ w := by
    simp only [φ,realize,realize_pairMemAt C M,Edge]
    rfl
  obtain ⟨B,hB⟩ := modelSep (n:=4) C M φ ![H,F,J,D] E
  have hBsub : B.val ⊆ D.val := by
    intro z hz
    exact hE.1 (((hB ⟨z,C.transitive hz B.property⟩).1 hz).1)
  intro a v w ha haH hv hw
  by_contra hne
  obtain ⟨x,hx,hxmin⟩ := wf B hBsub ⟨a,(hB a).2 ⟨ha,(bad a).2 ⟨v,w,haH,hv,hw,hne⟩⟩⟩
  obtain ⟨hxE,hbad⟩ := (hB x).1 hx
  obtain ⟨v',w',hxH,hv',hw',hne'⟩ := (bad x).1 hbad
  have hpred (b u t : T) (hb : b.val ∈ D.val) (he : Edge C R b x)
      (hu : Edge C F b u) (ht : Edge C J b t) : u = t := by
    by_contra h
    exact hxmin b ((hB b).2 ⟨hE.2 x hxE b hb he,
      (bad b).2 ⟨u,t,hH.2 x hxH b hb he,hu,ht,h⟩⟩) he
  apply hne'
  apply Subtype.ext
  ext z
  constructor
  · intro hz
    let z' : T := ⟨z,C.transitive hz v'.property⟩
    obtain ⟨b,hb,he,hp⟩ := (hF.step x v' hxE hv' z').1 hz
    have hbH := hH.2 x hxH b (hE.1 hb) he
    obtain ⟨t,ht⟩ := hJ.total b hbH
    exact (hJ.step x w' hxH hw' z').2 ⟨b,hbH,he,(hpred b z' t (hE.1 hb) he hp ht).symm ▸ ht⟩
  · intro hz
    let z' : T := ⟨z,C.transitive hz w'.property⟩
    obtain ⟨b,hb,he,hp⟩ := (hJ.step x w' hxH hw' z').1 hz
    have hbE := hE.2 x hxE b (hH.1 hb) he
    obtain ⟨t,ht⟩ := hF.total b hbE
    exact (hF.step x v' hxE hv' z').2 ⟨b,hbE,he,(hpred b t z' (hH.1 hb) he ht hp) ▸ ht⟩

#print axioms agree

def Local (D R a E F : T) : Prop :=
  LeastDown C D R a E ∧ RankTable C R E F

def localAt {n} (D R a E F : Fin n) : Formula n :=
  .and (leastDownAt D R a E) (rankTableAt R E F)

include M in
theorem realize_localAt {n} (D R a E F : Fin n) (ρ : Fin n → T) :
    realize GroundMem (localAt D R a E F) ρ ↔ Local C (ρ D) (ρ R) (ρ a) (ρ E) (ρ F) :=
  (realize_leastDownAt C (M:=M) D R a E ρ).and (realize_rankTableAt C (M:=M) R E F ρ)

def graphF : Formula 4 := .ex (localAt 3 4 2 0 1)
def valueF : Formula 4 := .ex (.ex ((localAt 4 5 3 1 0).and (pairMemAt 0 3 2)))
def hasLocalF : Formula 3 := .ex (.ex (localAt 3 4 2 1 0))

include M in
theorem realize_graphF (a g D R : T) :
    realize GroundMem graphF (extend g (extend a ![D,R])) ↔ ∃ E : T, Local C D R a E g := by
  simp only [graphF,realize,realize_localAt C (M:=M)]
  rfl

include M in
theorem realize_valueF (a z D R : T) :
    realize GroundMem valueF (extend z (extend a ![D,R])) ↔
      ∃ E F : T, Local C D R a E F ∧ Edge C F a z := by
  simp only [valueF,realize,realize_localAt C (M:=M),realize_pairMemAt C M,Edge]
  rfl

include M in
theorem realize_hasLocalF (a D R : T) :
    realize GroundMem hasLocalF (extend a ![D,R]) ↔ ∃ E F : T, Local C D R a E F := by
  simp only [hasLocalF,realize,realize_localAt C (M:=M)]
  rfl

include M in
theorem table_unique {D R E F J : T} (wf : InternalWF C D R)
    (hD : Down C D R E) (hF : RankTable C R E F) (hJ : RankTable C R E J) : F = J := by
  apply Subtype.ext
  ext z
  constructor
  · intro hz
    let p : T := ⟨z,C.transitive hz F.property⟩
    obtain ⟨a,v,ha,hp⟩ := hF.shape p hz
    obtain ⟨w,hw⟩ := hJ.total a ha
    have hv : Edge C F a v := by
      change ZFSet.pair a.val v.val ∈ F.val
      rw [← hp]
      exact hz
    have he := agree C (M:=M) wf hD hD hF hJ a v w ha ha hv hw
    change p.val ∈ J.val
    rw [hp,he]
    exact hw
  · intro hz
    let p : T := ⟨z,C.transitive hz J.property⟩
    obtain ⟨a,v,ha,hp⟩ := hJ.shape p hz
    obtain ⟨w,hw⟩ := hF.total a ha
    have hv : Edge C J a v := by
      change ZFSet.pair a.val v.val ∈ J.val
      rw [← hp]
      exact hz
    have he := agree C (M:=M) wf hD hD hJ hF a v w ha ha hv hw
    change p.val ∈ F.val
    rw [hp,he]
    exact hw

include M in
theorem restrict_table {D R H J E : T} (hH : Down C D R H)
    (hJ : RankTable C R H J) (hE : Down C D R E) (hle : E.val ⊆ H.val) :
    ∃ F : T, RankTable C R E F := by
  let φ : Formula 2 := .ex (.ex (.and (.mem 1 3) (pairAt 2 1 0)))
  obtain ⟨F,hF⟩ := modelSep (n:=1) C M φ (fun _ => E) J
  have hExact (p : T) : p.val ∈ F.val ↔
      p.val ∈ J.val ∧ ∃ a v : T, a.val ∈ E.val ∧ p.val = ZFSet.pair a.val v.val := by
    have hh := hF p
    simp only [φ,realize,ground_realize_pairAt C M] at hh
    exact hh
  have edge (a v : T) : Edge C F a v ↔ a.val ∈ E.val ∧ Edge C J a v := by
    constructor
    · intro h
      let p : T := ⟨_,C.transitive h F.property⟩
      obtain ⟨hj,b,w,hb,he⟩ := (hExact p).1 h
      exact ⟨(ZFSet.pair_inj.1 he).1.symm ▸ hb,hj⟩
    · rintro ⟨ha,hj⟩
      let p : T := ⟨_,C.transitive hj J.property⟩
      exact (hExact p).2 ⟨hj,a,v,ha,rfl⟩
  refine ⟨F,⟨?_,fun p hp => ((hExact p).1 hp).2,?_⟩⟩
  · intro a ha
    obtain ⟨v,hv⟩ := hJ.total a (hle ha)
    exact ⟨v,(edge a v).2 ⟨ha,hv⟩⟩
  · intro a v ha hv z
    rw [hJ.step a v (hle ha) ((edge a v).1 hv).2 z]
    constructor
    · rintro ⟨b,hb,he,hz⟩
      have hbE := hE.2 a ha b (hH.1 hb) he
      exact ⟨b,hbE,he,(edge b z).2 ⟨hbE,hz⟩⟩
    · rintro ⟨b,hb,he,hz⟩
      exact ⟨b,hle hb,he,((edge b z).1 hz).2⟩

include M in
private theorem collect (D R B : T) (φ : Formula 4) (Q : T → T → Prop)
    (correct : ∀ a v : T, realize GroundMem φ (extend v (extend a ![D,R])) ↔ Q a v)
    (h : ∀ a : T, a.val ∈ B.val → ∃! v : T, Q a v) :
    ∃ Y : T, ∀ v : T, v.val ∈ Y.val ↔ ∃ a : T, a.val ∈ B.val ∧ Q a v := by
  obtain ⟨Y,hY,hm⟩ := GroundOrbit.replace_ground_range C M B φ ![D,R] (by
    intro a ha
    obtain ⟨v,hv,hu⟩ := h a ha
    exact ⟨v,(correct a v).2 hv,fun w hw => hu w ((correct a w).1 hw)⟩)
  exact ⟨⟨Y,hY⟩,fun v => (hm v).trans (exists_congr fun a => and_congr_right' (correct a v))⟩

include M in
private theorem insert_ground {a E : ZFSet.{u}} (ha : a∈C.ground) (hE : E∈C.ground) :
    insert a E∈C.ground := by
  have hh := sUnion_ground C M (pair_ground C M (singleton_ground C M ha) hE)
  convert hh using 1
  exact ZFSet.ext (fun _ => by simp [ZFSet.mem_insert_iff,ZFSet.mem_singleton])

#print axioms restrict_table

def domainF : Formula 4 := .ex (localAt 3 4 2 1 0)
include M in
theorem realize_domainF (a E D R : T) :
    realize GroundMem domainF (extend E (extend a ![D,R])) ↔ ∃ F : T, Local C D R a E F := by
  simp only [domainF,realize,realize_localAt C (M:=M)]
  rfl

include M in
theorem local_rank_exists {D R : T} (wf : InternalWF C D R) :
    ∀ a : T, a.val ∈ D.val → ∃ E F : T, Local C D R a E F := by
  apply fun a ha => (realize_hasLocalF C (M:=M) a D R).1
    (internal_induction C M wf hasLocalF ![D,R] ?_ a ha)
  intro x hx ih
  apply (realize_hasLocalF C (M:=M) x D R).2
  obtain ⟨B,hB⟩ := modelSep (n:=2) C M (pairMemAt 1 0 2) ![R,x] D
  have pred (a : T) : a.val ∈ B.val ↔ a.val ∈ D.val ∧ Edge C R a x :=
    (hB a).trans ((Iff.rfl).and (realize_pairMemAt C M 1 0 2 (extend a ![R,x])))
  have child (a : T) (ha : a.val ∈ B.val) : ∃ E F : T, Local C D R a E F :=
    (realize_hasLocalF C (M:=M) a D R).1 (ih a ((pred a).1 ha).1 ((pred a).1 ha).2)
  by_cases hOld : ∃ a E F : T, a.val ∈ B.val ∧ Local C D R a E F ∧ x.val ∈ E.val
  · obtain ⟨a,H,J,_,hLocal,hxH⟩ := hOld
    obtain ⟨E,hE⟩ := exists_leastDown C (M:=M) D R x hx
    obtain ⟨F,hF⟩ := restrict_table C (M:=M) hLocal.1.1 hLocal.2 hE.1
      (hE.2.2 H hLocal.1.1 hxH)
    exact ⟨E,F,hE,hF⟩
  have noOld (a E F : T) (ha : a.val ∈ B.val) (h : Local C D R a E F) :
      x.val ∉ E.val := fun hxE => hOld ⟨a,E,F,ha,h,hxE⟩
  obtain ⟨DS,hDS⟩ := collect C (M:=M) D R B domainF (fun a E => ∃ F : T, Local C D R a E F)
    (fun a E => realize_domainF C (M:=M) a E D R) (by
      intro a ha
      obtain ⟨E,F,h⟩ := child a ha
      exact ⟨E,⟨F,h⟩,fun E' ⟨F',h'⟩ => leastDown_unique C h'.1 h.1⟩)
  obtain ⟨FS,hFS⟩ := collect C (M:=M) D R B graphF (fun a F => ∃ E : T, Local C D R a E F)
    (fun a F => realize_graphF C (M:=M) a F D R) (by
      intro a ha
      obtain ⟨E,F,h⟩ := child a ha
      refine ⟨F,⟨E,h⟩,?_⟩
      rintro F' ⟨E',h'⟩
      have he := leastDown_unique C h'.1 h.1
      subst E'
      exact table_unique C (M:=M) wf h.1.1 h'.2 h.2)
  obtain ⟨Y,hY⟩ := collect C (M:=M) D R B valueF
    (fun a v => ∃ E F : T, Local C D R a E F ∧ Edge C F a v)
    (fun a v => realize_valueF C (M:=M) a v D R) (by
      intro a ha
      obtain ⟨E,F,h⟩ := child a ha
      obtain ⟨v,hv⟩ := h.2.total a h.1.2.1
      exact ⟨v,⟨E,F,h,hv⟩,fun w ⟨E',F',h',hw⟩ =>
        agree C (M:=M) wf h'.1.1 h.1.1 h'.2 h.2 a w v h'.1.2.1 h.1.2.1 hw hv⟩)
  let E : T := ⟨insert x.val (ZFSet.sUnion DS.val),
    insert_ground C (M:=M) x.property (sUnion_ground C M DS.property)⟩
  have hE (a : T) : a.val ∈ E.val ↔ a = x ∨
      ∃ b H J : T, b.val ∈ B.val ∧ Local C D R b H J ∧ a.val ∈ H.val := by
    change a.val ∈ insert x.val (ZFSet.sUnion DS.val) ↔ _
    rw [ZFSet.mem_insert_iff,ZFSet.mem_sUnion]
    constructor
    · rintro (he|⟨e,he,hea⟩)
      · exact .inl (Subtype.ext he)
      · let H : T := ⟨e,C.transitive he DS.property⟩
        obtain ⟨b,hb,J,hJ⟩ := (hDS H).1 he
        exact .inr ⟨b,H,J,hb,hJ,hea⟩
    · rintro (rfl|⟨b,H,J,hb,hJ,ha⟩)
      · exact .inl rfl
      · exact .inr ⟨H.val,(hDS H).2 ⟨b,hb,J,hJ⟩,ha⟩
  have hxE := (hE x).2 (.inl rfl)
  have root : LeastDown C D R x E := by
    refine ⟨⟨?_,?_⟩,hxE,?_⟩
    · intro z hz
      rcases (hE ⟨z,C.transitive hz E.property⟩).1 hz with h|⟨_,_,_,_,hl,hm⟩
      · rw [show z = x.val from congrArg Subtype.val h]
        exact hx
      · exact hl.1.1.1 hm
    · intro a ha b hb he
      rcases (hE a).1 ha with rfl|⟨c,H,J,hc,hj,hm⟩
      · have hbB := (pred b).2 ⟨hb,he⟩
        obtain ⟨H,J,hj⟩ := child b hbB
        exact (hE b).2 (.inr ⟨b,H,J,hbB,hj,hj.1.2.1⟩)
      · exact (hE b).2 (.inr ⟨c,H,J,hc,hj,hj.1.1.2 a hm b hb he⟩)
    · intro H hH hxH z hz
      rcases (hE ⟨z,C.transitive hz E.property⟩).1 hz with he|⟨b,J,F,hb,hf,hz'⟩
      · rw [show z = x.val from congrArg Subtype.val he]
        exact hxH
      · exact hf.1.2.2 H hH (hH.2 x hxH b ((pred b).1 hb).1 ((pred b).1 hb).2) hz'
  let G : T := ⟨insert (ZFSet.pair x.val Y.val) (ZFSet.sUnion FS.val),
    insert_ground C (M:=M) (GroundOrbit.rawPair_ground C M x.property Y.property)
      (sUnion_ground C M FS.property)⟩
  have hG (p : T) : p.val ∈ G.val ↔ p.val = ZFSet.pair x.val Y.val ∨
      ∃ b H J : T, b.val ∈ B.val ∧ Local C D R b H J ∧ p.val ∈ J.val := by
    change p.val ∈ insert (ZFSet.pair x.val Y.val) (ZFSet.sUnion FS.val) ↔ _
    rw [ZFSet.mem_insert_iff,ZFSet.mem_sUnion]
    constructor
    · rintro (he|⟨f,hf,hp⟩)
      · exact .inl he
      · let J : T := ⟨f,C.transitive hf FS.property⟩
        obtain ⟨b,hb,H,hJ⟩ := (hFS J).1 hf
        exact .inr ⟨b,H,J,hb,hJ,hp⟩
    · rintro (he|⟨b,H,J,hb,hJ,hp⟩)
      · exact .inl he
      · exact .inr ⟨J.val,(hFS J).2 ⟨b,hb,H,hJ⟩,hp⟩
  have edge (a v : T) : Edge C G a v ↔ (a = x ∧ v = Y) ∨
      ∃ b H J : T, b.val ∈ B.val ∧ Local C D R b H J ∧ Edge C J a v := by
    constructor
    · intro h
      let p : T := ⟨_,C.transitive h G.property⟩
      rcases (hG p).1 h with he|hh
      · have h' := ZFSet.pair_inj.1 he
        exact .inl ⟨Subtype.ext h'.1,Subtype.ext h'.2⟩
      · exact .inr hh
    · rintro (⟨rfl,rfl⟩|⟨b,H,J,hb,hJ,hp⟩)
      · exact ZFSet.mem_insert_iff.2 (.inl rfl)
      · let p : T := ⟨_,C.transitive hp J.property⟩
        exact (hG p).2 (.inr ⟨b,H,J,hb,hJ,hp⟩)
  have edgeDomain {H J a v : T} (hJ : RankTable C R H J) (h : Edge C J a v) :
      a.val ∈ H.val := by
    let p : T := ⟨_,C.transitive h J.property⟩
    obtain ⟨b,w,hb,hp⟩ := hJ.shape p h
    exact (ZFSet.pair_inj.1 hp).1.symm ▸ hb
  have oldEdge {b H J a v : T} (hb : b.val ∈ B.val) (hJ : Local C D R b H J)
      (ha : a.val ∈ H.val) : Edge C G a v ↔ Edge C J a v := by
    constructor
    · intro hg
      rcases (edge a v).1 hg with ⟨rfl,_⟩|⟨d,I,F,_,hF,hv⟩
      · exact (noOld b H J hb hJ ha).elim
      · obtain ⟨w,hw⟩ := hJ.2.total a ha
        have he := agree C (M:=M) wf hF.1.1 hJ.1.1 hF.2 hJ.2 a v w
          (edgeDomain hF.2 hv) ha hv hw
        exact he.symm ▸ hw
    · exact fun h => (edge a v).2 (.inr ⟨b,H,J,hb,hJ,h⟩)
  refine ⟨E,G,root,⟨?_,?_,?_⟩⟩
  · intro a ha
    rcases (hE a).1 ha with hax|⟨b,H,J,hb,hJ,ha⟩
    · subst a
      exact ⟨Y,(edge x Y).2 (.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨v,hv⟩ := hJ.2.total a ha
      exact ⟨v,(oldEdge hb hJ ha).2 hv⟩
  · intro p hp
    rcases (hG p).1 hp with he|⟨b,H,J,hb,hJ,hp'⟩
    · exact ⟨x,Y,hxE,he⟩
    · obtain ⟨a,v,ha,he⟩ := hJ.2.shape p hp'
      exact ⟨a,v,(hE a).2 (.inr ⟨b,H,J,hb,hJ,ha⟩),he⟩
  · intro a v ha hv z
    rcases (hE a).1 ha with hax|⟨b,H,J,hb,hJ,haH⟩
    · subst a
      have he : v = Y := by
        rcases (edge x v).1 hv with h|⟨b,H,J,hb,hJ,hv'⟩
        · exact h.2
        · exact (noOld b H J hb hJ (edgeDomain hJ.2 hv')).elim
      subst v
      constructor
      · intro hz
        obtain ⟨b,hb,H,J,hJ,hz'⟩ := (hY z).1 hz
        exact ⟨b,(hE b).2 (.inr ⟨b,H,J,hb,hJ,hJ.1.2.1⟩),((pred b).1 hb).2,
          (oldEdge hb hJ hJ.1.2.1).2 hz'⟩
      · rintro ⟨b,hb,hbx,hz⟩
        have hbB := (pred b).2 ⟨root.1.1 hb,hbx⟩
        obtain ⟨H,J,hJ⟩ := child b hbB
        exact (hY z).2 ⟨b,hbB,H,J,hJ,(oldEdge hbB hJ hJ.1.2.1).1 hz⟩
    · rw [hJ.2.step a v haH ((oldEdge hb hJ haH).1 hv) z]
      constructor
      · rintro ⟨d,hd,he,hz⟩
        exact ⟨d,(hE d).2 (.inr ⟨b,H,J,hb,hJ,hd⟩),he,(oldEdge hb hJ hd).2 hz⟩
      · rintro ⟨d,hd,he,hz⟩
        have hdH := hJ.1.1.2 a haH d (root.1.1 hd) he
        exact ⟨d,hdH,he,(oldEdge hb hJ hdH).1 hz⟩

#print axioms local_rank_exists

include M in
theorem ground_rank_exists {D R : T} (wf : InternalWF C D R) :
    ∃ F : T, RankTable C R D F := by
  have child := local_rank_exists C (M:=M) wf
  obtain ⟨FS,hFS⟩ := collect C (M:=M) D R D graphF (fun a F => ∃ E : T, Local C D R a E F)
    (fun a F => realize_graphF C (M:=M) a F D R) (by
      intro a ha
      obtain ⟨E,F,h⟩ := child a ha
      refine ⟨F,⟨E,h⟩,?_⟩
      rintro F' ⟨E',h'⟩
      have he := leastDown_unique C h'.1 h.1
      subst E'
      exact table_unique C (M:=M) wf h.1.1 h'.2 h.2)
  let F : T := ⟨ZFSet.sUnion FS.val,sUnion_ground C M FS.property⟩
  have hF (p : T) : p.val ∈ F.val ↔
      ∃ a E G : T, a.val ∈ D.val ∧ Local C D R a E G ∧ p.val ∈ G.val := by
    change p.val ∈ ZFSet.sUnion FS.val ↔ _
    rw [ZFSet.mem_sUnion]
    constructor
    · rintro ⟨g,hg,hp⟩
      let G : T := ⟨g,C.transitive hg FS.property⟩
      obtain ⟨a,ha,E,h⟩ := (hFS G).1 hg
      exact ⟨a,E,G,ha,h,hp⟩
    · rintro ⟨a,E,G,ha,h,hp⟩
      exact ⟨G.val,(hFS G).2 ⟨a,ha,E,h⟩,hp⟩
  have embed (a E G x v : T) (ha : a.val ∈ D.val) (hG : Local C D R a E G)
      (hx : x.val ∈ E.val) : Edge C F x v ↔ Edge C G x v := by
    constructor
    · intro h
      let p : T := ⟨_,C.transitive h F.property⟩
      obtain ⟨b,H,J,_,hJ,hp⟩ := (hF p).1 h
      obtain ⟨y,w,hy,he⟩ := hJ.2.shape p hp
      have hxy : x = y := Subtype.ext (ZFSet.pair_inj.1 he).1
      obtain ⟨v',hv'⟩ := hG.2.total x hx
      have hEq := agree C (M:=M) wf hJ.1.1 hG.1.1 hJ.2 hG.2 x v v'
        (hxy.symm ▸ hy) hx hp hv'
      exact hEq.symm ▸ hv'
    · intro h
      let p : T := ⟨_,C.transitive h G.property⟩
      exact (hF p).2 ⟨a,E,G,ha,hG,h⟩
  refine ⟨F,⟨?_,?_,?_⟩⟩
  · intro a ha
    obtain ⟨E,G,hG⟩ := child a ha
    obtain ⟨v,hv⟩ := hG.2.total a hG.1.2.1
    exact ⟨v,(embed a E G a v ha hG hG.1.2.1).2 hv⟩
  · intro p hp
    obtain ⟨a,E,G,_,hG,hp'⟩ := (hF p).1 hp
    obtain ⟨b,v,hb,he⟩ := hG.2.shape p hp'
    exact ⟨b,v,hG.1.1.1 hb,he⟩
  · intro a v ha hv z
    obtain ⟨E,G,hG⟩ := child a ha
    rw [hG.2.step a v hG.1.2.1 ((embed a E G a v ha hG hG.1.2.1).1 hv) z]
    constructor
    · rintro ⟨b,hb,he,hz⟩
      exact ⟨b,hG.1.1.1 hb,he,(embed a E G b z ha hG hb).2 hz⟩
    · rintro ⟨b,hb,he,hz⟩
      have hbE := hG.1.1.2 a hG.1.2.1 b hb he
      exact ⟨b,hbE,he,(embed a E G b z ha hG hbE).1 hz⟩

include M in
/-- The rank function is a genuine ground set, and ambient Foundation
establishes the external well-foundedness with no external sequence closure. -/
theorem external_wf_of_internal {D R : T} (wf : InternalWF C D R) :
    WellFounded (fun (a b : {d : T // d.val ∈ D.val}) => Edge C R a.val b.val) := by
  obtain ⟨F,hF⟩ := ground_rank_exists C (M:=M) wf
  choose f hf using fun a : {d : T // d.val ∈ D.val} => hF.total a.val a.property
  let v (a : {d : T // d.val ∈ D.val}) := (f a).val
  apply Subrelation.wf (r:=InvImage (fun a b : ZFSet.{u} => a ∈ b) v)
    (fun {a b} he => ?_) (InvImage.wf v ZFSet.mem_wf)
  exact (hF.step b.val (f b) b.property (hf b) (f a)).2
    ⟨a.val,a.property,he,hf a⟩

#print axioms ground_rank_exists
#print axioms external_wf_of_internal

end KYGroundModel.GroundRelationRecursion
