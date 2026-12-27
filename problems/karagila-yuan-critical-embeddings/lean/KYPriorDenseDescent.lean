import KYBoundedGroundRecursion
import KYPriorDenseCandidates

set_option maxHeartbeats 1200000
set_option Elab.async false

/-! A genuine prior-owned descending recursion meeting a coded enumeration.
The table is formed using the prior model's Power and Separation. -/
namespace KYGroundModel.PriorDenseDescent

open Set
open GroundDischarge GroundHS
open GroundTables (Rule Good GroundRules total_ground_table)
open KaragilaYuan.InternalLos
open UltrapowerSentence (boundedAll boundedEx realize_boundedAll realize_boundedEx)
open GroundRelationRecursion (subsetsAt realize_subsetsAt)
open PriorGroundUltrapower (GroundWellOrdering)
open PriorDenseCandidates (DenseSubset)
open CriticalSentenceParts (GraphFunction)
open WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def Candidate (a p F E R : T) : Prop :=
  (∃ d : T, ZFSet.pair a.val d.val ∈ E.val ∧ p.val ∈ d.val) ∧
  ∀ b : T, b.val ∈ a.val → ∀ q : T, q.val ∈ R.val →
    ZFSet.pair b.val q.val ∈ F.val → q.val ⊆ p.val

def candidateAt {n} (a p F E R : Fin n) : Formula n :=
  (Formula.ex ((pairMemAt E.succ a.succ 0).and (.mem p.succ 0))).and
    (boundedAll a (boundedAll R.succ (Axioms.imp (pairMemAt F.succ.succ 1 0)
      (subsetsAt 0 p.succ.succ))))

include M in
theorem realize_candidateAt {n} (a p F E R : Fin n) (env : Fin n → T) :
    realize GroundMem (candidateAt a p F E R) env ↔
      Candidate C (env a) (env p) (env F) (env E) (env R) := by
  simp only [candidateAt,Candidate,realize_boundedAll C,realize_pairMemAt C M,
    realize_subsetsAt C,Axioms.realize_imp,realize]
  rfl

def LeastCandidate (a p F E R W : T) : Prop :=
  Candidate C a p F E R ∧ ∀ q : T, q.val ∈ R.val →
    Candidate C a q F E R → q = p ∨ ZFSet.pair p.val q.val ∈ W.val

def leastCandidateAt {n} (a p F E R W : Fin n) : Formula n :=
  (candidateAt a p F E R).and
  (boundedAll R (Axioms.imp (candidateAt a.succ 0 F.succ E.succ R.succ)
    (Axioms.disj (.eq 0 p.succ) (pairMemAt W.succ p.succ 0))))

include M in
theorem realize_leastCandidateAt {n} (a p F E R W : Fin n) (env : Fin n → T) :
    realize GroundMem (leastCandidateAt a p F E R W) env ↔
      LeastCandidate C (env a) (env p) (env F) (env E) (env R) (env W) := by
  simp only [leastCandidateAt,LeastCandidate,realize_candidateAt C M,realize_boundedAll C,
    realize_pairMemAt C M,Axioms.realize_imp,Axioms.realize_disj,realize]
  rfl

private def rawCandidate (a p F E R : ZFSet.{u}) : Prop :=
  (∃ d, ZFSet.pair a d ∈ E ∧ p ∈ d) ∧
    ∀ b ∈ a, ∀ q ∈ R, ZFSet.pair b q ∈ F → q ⊆ p

private def rawLeast (a p F E R W : ZFSet.{u}) : Prop :=
  rawCandidate a p F E R ∧ ∀ q ∈ R, rawCandidate a q F E R → q=p ∨ ZFSet.pair p q ∈ W

private theorem candidate_raw {a p F E R : T} :
    Candidate C a p F E R ↔ rawCandidate a.val p.val F.val E.val R.val := by
  constructor
  · rintro ⟨⟨d,hd,hp⟩,h⟩
    exact ⟨⟨d.val,hd,hp⟩,fun b hb q hq => h ⟨b,C.transitive hb a.property⟩ hb
      ⟨q,C.transitive hq R.property⟩ hq⟩
  · rintro ⟨⟨d,hd,hp⟩,h⟩
    exact ⟨⟨⟨d,(pair_components_ground C E.property hd).2⟩,hd,hp⟩,
      fun b hb q hq => h b.val hb q.val hq⟩

private theorem least_raw {a p F E R W : T} :
    LeastCandidate C a p F E R W ↔ rawLeast a.val p.val F.val E.val R.val W.val := by
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨(candidate_raw C).mp hc,fun q hq hqc => ?_⟩
    let q' : T := ⟨q,C.transitive hq R.property⟩
    exact (h q' hq ((candidate_raw C).mpr hqc)).imp (congrArg Subtype.val) id
  · rintro ⟨hc,h⟩
    exact ⟨(candidate_raw C).mpr hc,fun q hq hqc =>
      (h q.val hq ((candidate_raw C).mp hqc)).imp Subtype.ext id⟩

private def rule (L R E W : ZFSet.{u}) (hL : L.IsOrdinal) : Rule where
  nodes := L
  keys := R
  lower b a := b ∈ a
  wf := ZFSet.mem_wf
  bit a F p := rawLeast a p F E R W
  localRule := by
    intro a ha p _ S V h
    have eq (r : ZFSet.{u}) : rawCandidate a r S E R ↔ rawCandidate a r V E R :=
      and_congr_right fun _ => ⟨fun f b hb q hq m => f b hb q hq ((h b
        (hL.mem_trans hb ha) hb q hq).mpr m),
        fun f b hb q hq m => f b hb q hq ((h b (hL.mem_trans hb ha) hb q hq).mp m)⟩
    exact (eq p).and (forall_congr' fun q => forall_congr' fun _ => (eq q).imp Iff.rfl)

private def productMemberAt {n} (z A B : Fin n) : Formula n :=
  boundedEx A (boundedEx B.succ (pairAt z.succ.succ 1 0))

include M in
private theorem realize_productMemberAt {n} (z A B : Fin n) (env : Fin n → T) :
    realize GroundMem (productMemberAt z A B) env ↔ (env z).val ∈ ZFSet.prod (env A).val (env B).val := by
  simp only [productMemberAt,realize_boundedEx C,ground_realize_pairAt C M,
    ZFSet.mem_prod]
  constructor
  · rintro ⟨a,ha,b,hb,hz⟩
    exact ⟨a.val,ha,b.val,hb,hz⟩
  · rintro ⟨a,ha,b,hb,hz⟩
    exact ⟨⟨a,C.transitive ha (env A).property⟩,ha,⟨b,C.transitive hb (env B).property⟩,hb,hz⟩

private def goodAt {n} (d f L R E W : Fin n) : Formula n :=
  (subsetsAt d L).and
    ((boundedAll f (productMemberAt 0 d.succ R.succ)).and
      ((boundedAll d (boundedAll 0 (.mem 0 d.succ.succ))).and
        (boundedAll d (boundedAll R.succ (Axioms.equiv (pairMemAt f.succ.succ 1 0)
          (leastCandidateAt 1 0 f.succ.succ E.succ.succ R.succ.succ W.succ.succ))))))

include M in
private theorem realize_goodAt {n} (d f L R E W : Fin n) (env : Fin n → T)
    (hL : (env L).val.IsOrdinal) :
    realize GroundMem (goodAt d f L R E W) env ↔
      Good (rule (env L).val (env R).val (env E).val (env W).val hL) (env d).val (env f).val := by
  simp only [goodAt,realize,realize_subsetsAt C,realize_boundedAll C,realize_productMemberAt C M,
    Axioms.realize_equiv,realize_pairMemAt C M,realize_leastCandidateAt C M]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨h1,fun x hx => h2 ⟨x,C.transitive hx (env f).property⟩ hx,?_ ,?_⟩
    · intro a ha b _ hb
      exact h3 ⟨a,C.transitive ha (env d).property⟩ ha ⟨b,C.transitive hb (C.transitive ha (env d).property)⟩ hb
    · intro a ha p hp
      exact (h4 ⟨a,C.transitive ha (env d).property⟩ ha ⟨p,C.transitive hp (env R).property⟩ hp).trans
        (least_raw C)
  · intro h
    refine ⟨h.domain,fun x hx => h.bounded hx,?_,?_⟩
    · intro a ha b hb
      exact h.down a.val ha b.val (hL.mem_trans hb (h.domain ha)) hb
    · intro a ha p hp
      exact (h.exactBit a.val ha p.val hp).trans (least_raw C).symm

private def goodTableF : Formula 5 :=
  .ex (.ex ((pairAt 2 1 0).and (goodAt 1 0 3 4 5 6)))

include M in
private theorem realize_goodTableF (z L R E W : T) (hL : L.val.IsOrdinal) :
    realize GroundMem goodTableF (Fin.cons z ![L,R,E,W]) ↔
      ∃ d f : T, z.val = ZFSet.pair d.val f.val ∧ Good (rule L.val R.val E.val W.val hL) d.val f.val := by
  simp only [goodTableF,realize,ground_realize_pairAt C M]
  refine exists_congr fun d => exists_congr fun f => and_congr_right fun _ => ?_
  exact realize_goodAt C M 1 0 3 4 5 6 (Fin.cons f (Fin.cons d (Fin.cons z ![L,R,E,W]))) hL

private def rowF : Formula 6 :=
  .ex ((pairAt 1 2 0).and (leastCandidateAt 2 0 3 4 5 6))

include M in
private theorem realize_rowF (z a F E R W : T) :
    realize GroundMem rowF (Fin.cons z ![a,F,E,R,W]) ↔
      ∃ p : T, z.val = ZFSet.pair a.val p.val ∧ LeastCandidate C a p F E R W := by
  simp only [rowF,realize,ground_realize_pairAt C M,realize_leastCandidateAt C M]
  rfl

include M in
private theorem groundRules (L R E W : T) (hL : L.val.IsOrdinal) :
    GroundRules C (rule L.val R.val E.val W.val hL) where
  nodesGround := L.property
  keysGround := R.property
  goodTableDef B hB := by
    refine ⟨4,goodTableF,![L,R,E,W],fun z hz => ?_⟩
    have eq := realize_goodTableF C M z L R E W hL
    refine ⟨?_,?_⟩
    · rintro ⟨d,f,he,hh⟩
      have h : ZFSet.pair d f ∈ B := he ▸ hz
      obtain ⟨hd,hf⟩ := pair_components_ground C hB h
      exact eq.mpr ⟨⟨d,hd⟩,⟨f,hf⟩,he,hh⟩
    · intro h
      obtain ⟨d,f,he,hh⟩ := eq.mp h
      exact ⟨d.val,f.val,he,hh⟩
  newRowDef a ha F hF := by
    let a' : T := ⟨a,C.transitive ha L.property⟩
    let F' : T := ⟨F,hF⟩
    refine ⟨5,rowF,![a',F',E,R,W],fun z hz => ?_⟩
    have eq := realize_rowF C M z a' F' E R W
    refine ⟨?_,?_⟩
    · rintro ⟨p,hp,he,hh⟩
      refine eq.mpr ⟨⟨p,C.transitive hp R.property⟩,he,?_⟩
      exact (least_raw C).mpr hh
    · intro h
      obtain ⟨p,he,hh⟩ := eq.mp h
      have hz' : ZFSet.pair a p.val ∈ ZFSet.prod {a} R.val := he ▸ hz
      exact ⟨p.val,(ZFSet.pair_mem_prod.mp hz').2,he,(least_raw C).mp hh⟩

/-- Descending with literal reverse-inclusion order at ordinal indices. -/
def Descending (F : ZFSet.{u}) : Prop :=
  ∀ i k p q : ZFSet.{u}, i ∈ k → ZFSet.pair i p ∈ F → ZFSet.pair k q ∈ F → p ⊆ q

/-- Every prior-owned short prefix has a lower bound in the same native tail. -/
def PrefixClosure (L R : T) : Prop :=
  ∀ a F : T, a.val ∈ L.val → GraphFunction F.val a.val R.val → Descending F.val →
    ∃ p : T, p.val ∈ R.val ∧ ∀ i ∈ a.val, ∀ q, ZFSet.pair i q ∈ F.val → q ⊆ p.val

def EnumeratedDense (L R E : T) : Prop :=
  ∀ a : T, a.val ∈ L.val → ∃ d : T, ZFSet.pair a.val d.val ∈ E.val ∧ DenseSubset R d

private abbrev WellOrderOf (R W : T) : Prop :=
  ∀ A : T, A.val ⊆ R.val → (∃ x : T, x.val ∈ A.val) →
    ∃! x : T, x.val ∈ A.val ∧
      ∀ y : T, y.val ∈ A.val → y=x ∨ ZFSet.pair x.val y.val ∈ W.val

include M in
private theorem leastUnique (R W : T) (well : WellOrderOf C R W) (a F E : T)
    (nonempty : ∃ p : T, p.val ∈ R.val ∧ Candidate C a p F E R) :
    ∃! p : T, p.val ∈ R.val ∧ LeastCandidate C a p F E R W := by
  obtain ⟨S,hS₀⟩ := modelSep (n:=4) C M (candidateAt 1 0 2 3 4) ![a,F,E,R] R
  have hS (p : T) : p.val ∈ S.val ↔ p.val ∈ R.val ∧ Candidate C a p F E R :=
    (hS₀ p).trans (Iff.rfl.and (realize_candidateAt C M 1 0 2 3 4 (Fin.cons p ![a,F,E,R])))
  obtain ⟨w,hw,uniq⟩ := well S (fun x hx => ((hS ⟨x,C.transitive hx S.property⟩).mp hx).1)
    (nonempty.imp fun p hp => (hS p).mpr hp)
  refine ⟨w,?_,?_⟩
  · obtain ⟨hr,hp⟩ := (hS w).mp hw.1
    exact ⟨hr,hp,fun q hq hqc => hw.2 q ((hS q).mpr ⟨hq,hqc⟩)⟩
  · intro q hq
    exact uniq q ⟨(hS q).mpr ⟨hq.1,hq.2.1⟩,fun p hp => hq.2.2 p
      ((hS p).mp hp).1 ((hS p).mp hp).2⟩

include M in
private theorem exactPrefix (R F a : T) :
    ∃ S : T, ∀ z, z ∈ S.val ↔ z ∈ F.val ∧ z ∈ ZFSet.prod a.val R.val := by
  obtain ⟨S,hS⟩ := modelSep (n:=2) C M (productMemberAt 0 1 2) ![a,R] F
  have h (z : T) : z.val ∈ S.val ↔ z.val ∈ F.val ∧ z.val ∈ ZFSet.prod a.val R.val :=
    (hS z).trans (Iff.rfl.and (realize_productMemberAt C M 0 1 2 (Fin.cons z ![a,R])))
  refine ⟨S,fun z => ⟨fun hz => (h ⟨z,C.transitive hz S.property⟩).mp hz,fun hz =>
    (h ⟨z,C.transitive hz.1 F.property⟩).mpr hz⟩⟩

include M in
/-- A descending table is actually prior-owned. No enumeration or recursion over
ambient external subsets can satisfy the ownership conclusion implicitly. -/
theorem prior_owned_descent (AC : GroundWellOrdering C) (L R E : T) (hL : L.val.IsOrdinal)
    (dense : EnumeratedDense C L R E) (closed : PrefixClosure C L R) :
    ∃ F : T, GraphFunction F.val L.val R.val ∧ Descending F.val ∧
      ∀ i ∈ L.val, ∀ p, ZFSet.pair i p ∈ F.val →
        ∃ d, ZFSet.pair i d ∈ E.val ∧ p ∈ d := by
  obtain ⟨W,hW⟩ := AC R
  obtain ⟨G,hG,g⟩ := total_ground_table C M (rule L.val R.val E.val W.val hL)
    (groundRules C M L R E W hL)
  let F : T := ⟨G,hG⟩
  have bit {a p : ZFSet.{u}} (ha : a ∈ L.val) (hp : p ∈ R.val) :
      ZFSet.pair a p ∈ F.val ↔ rawLeast a p F.val E.val R.val W.val :=
    g.exactBit a ha p hp
  have desc : Descending F.val := by
    intro i k p q hik hip hkq
    obtain ⟨hk,hq⟩ := ZFSet.pair_mem_prod.mp (g.bounded hkq)
    have hp := (ZFSet.pair_mem_prod.mp (g.bounded hip)).2
    exact ((bit hk hq).mp hkq).1.2 i hik p hp hip
  have row (a : ZFSet.{u}) :
      a ∈ L.val → ∃! p : ZFSet.{u}, p ∈ R.val ∧ ZFSet.pair a p ∈ F.val := by
    refine ZFSet.mem_wf.induction (C := fun a => a ∈ L.val → ∃! p : ZFSet.{u},
      p ∈ R.val ∧ ZFSet.pair a p ∈ F.val) a ?_
    intro a ih ha
    let a' : T := ⟨a,C.transitive ha L.property⟩
    obtain ⟨S,hS⟩ := exactPrefix C M R F a'
    have pref {b p : ZFSet.{u}} (hb : b ∈ a) (hp : p ∈ R.val) :
        ZFSet.pair b p ∈ S.val ↔ ZFSet.pair b p ∈ F.val :=
      (hS _).trans (and_iff_left (ZFSet.pair_mem_prod.mpr ⟨hb,hp⟩))
    have hGraph : GraphFunction S.val a R.val := by
      constructor
      · intro b hb
        obtain ⟨p,hp,_⟩ := ih b hb (hL.mem_trans hb ha)
        exact ⟨p,hp.1,(pref hb hp.1).mpr hp.2⟩
      · intro z hz
        exact ZFSet.mem_prod.mp ((hS z).mp hz).2
      · intro b p q hp hq
        have hb : b ∈ a := (ZFSet.pair_mem_prod.mp ((hS _).mp hp).2).1
        obtain ⟨v,_,hv⟩ := ih b hb (hL.mem_trans hb ha)
        exact (hv p ⟨(ZFSet.pair_mem_prod.mp ((hS _).mp hp).2).2,((hS _).mp hp).1⟩).trans
          (hv q ⟨(ZFSet.pair_mem_prod.mp ((hS _).mp hq).2).2,((hS _).mp hq).1⟩).symm
    obtain ⟨v,hv,hbelow⟩ := closed a' S ha hGraph
      (fun i k p q hik hip hkq => desc i k p q hik ((hS _).mp hip).1 ((hS _).mp hkq).1)
    obtain ⟨d,hd,hdense⟩ := dense a' ha
    obtain ⟨v',hv',hv'd,hvv'⟩ := hdense.2 v hv
    have cand : Candidate C a' v' F E R := by
      refine ⟨⟨d,hd,hv'd⟩,fun b hb q hq hbq => ?_⟩
      exact fun x hx => hvv' (hbelow b.val hb q.val ((pref hb hq).mpr hbq) hx)
    obtain ⟨w,hw,huniq⟩ := leastUnique C M R W hW a' F E ⟨v',hv',cand⟩
    refine ⟨w.val,⟨hw.1,(bit ha hw.1).mpr ((least_raw C).mp hw.2)⟩,?_⟩
    rintro p ⟨hp,hpair⟩
    let p' : T := ⟨p,C.transitive hp R.property⟩
    exact congrArg Subtype.val (huniq p' ⟨hp,(least_raw C).mpr ((bit ha hp).mp hpair)⟩)
  refine ⟨F,⟨?_,?_,?_⟩,desc,?_⟩
  · intro a ha
    obtain ⟨p,hp,_⟩ := row a ha
    exact ⟨p,hp.1,hp.2⟩
  · intro x hx
    exact ZFSet.mem_prod.mp (g.bounded hx)
  · intro a p q hp hq
    obtain ⟨ha,hrp⟩ := ZFSet.pair_mem_prod.mp (g.bounded hp)
    obtain ⟨_,hrq⟩ := ZFSet.pair_mem_prod.mp (g.bounded hq)
    obtain ⟨w,_,hw⟩ := row a ha
    exact (hw p ⟨hrp,hp⟩).trans (hw q ⟨hrq,hq⟩).symm
  · intro a ha p hp
    exact ((bit ha (ZFSet.pair_mem_prod.mp (g.bounded hp)).2).mp hp).1.1

#print axioms prior_owned_descent

end KYGroundModel.PriorDenseDescent
