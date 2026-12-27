import KYGroundOrbitReplacement
import KYGroundRelationRecursion
import KYPriorInternalInjectionArithmetic

set_option maxHeartbeats 1100000
set_option Elab.async false

/-! True ordinal recursion for pure definable operations in a supplied
transitive ZF ground. Every initial history and the full graph are
obtained in the ground by Separation/Replacement. This does not assume
closure under externally computed sequences. -/
namespace KYGroundModel.PriorPureRecursion
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (boundedAll boundedEx realize_boundedAll realize_boundedEx)
open KYGroundModel.CriticalSentenceParts (GraphFunction arrowAt realize_arrowAt)
open KYGroundModel.WBaseClosure (modelSep)
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def indexedPairAt {n : ℕ} (z i : Fin n) : Formula n :=
  boundedEx i (.ex (pairAt z.succ.succ 1 0))

def restrictAt {n : ℕ} (F i H : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 H.succ)
    ((Formula.mem 0 F.succ).and (indexedPairAt 0 i.succ)))

def Restricts {C : CodedGround P} (F i H : GroundType C) : Prop :=
  ∀ z : ZFSet.{u}, z∈H.val ↔ z∈F.val ∧ ∃ a b : ZFSet.{u}, a∈i.val ∧ z=ZFSet.pair a b

include M in
theorem realize_indexedPairAt {n : ℕ} (z i : Fin n) (ρ : Fin n → T)
    (F : T) (hz : (ρ z).val∈F.val) :
    realize GroundMem (indexedPairAt z i) ρ ↔
      ∃ a b : ZFSet.{u}, a∈(ρ i).val ∧ (ρ z).val=ZFSet.pair a b := by
  simp only [indexedPairAt,realize_boundedEx C,realize,ground_realize_pairAt C M]
  constructor
  · rintro ⟨a,ha,b,hb⟩
    exact ⟨a.val,b.val,ha,hb⟩
  · rintro ⟨a,b,ha,he⟩
    have hpair : ZFSet.pair a b∈F.val := he ▸ hz
    exact ⟨⟨a,C.transitive ha (ρ i).property⟩,ha,
      ⟨b,(pair_components_ground C F.property hpair).2⟩,he⟩

include M in
theorem realize_restrictAt {n : ℕ} (F i H : Fin n) (ρ : Fin n → T) :
    realize GroundMem (restrictAt F i H) ρ ↔ Restricts (ρ F) (ρ i) (ρ H) := by
  simp only [restrictAt,Axioms.realize_all,Axioms.realize_equiv,realize]
  change (∀ z : T, z.val∈(ρ H).val ↔ z.val∈(ρ F).val ∧
    realize GroundMem (indexedPairAt 0 i.succ) (extend z ρ)) ↔ _
  constructor
  · intro h z
    constructor
    · intro hz
      let z' : T := ⟨z,C.transitive hz (ρ H).property⟩
      obtain ⟨hf,hD⟩ := (h z').1 hz
      exact ⟨hf,(realize_indexedPairAt C M 0 i.succ (extend z' ρ) (ρ F) hf).1 hD⟩
    · rintro ⟨hf,hD⟩
      let z' : T := ⟨z,C.transitive hf (ρ F).property⟩
      exact (h z').2 ⟨hf,(realize_indexedPairAt C M 0 i.succ (extend z' ρ) (ρ F) hf).2 hD⟩
  · intro h z
    exact (h z.val).trans ⟨fun ⟨hf,hm⟩ => ⟨hf,(realize_indexedPairAt C M 0 i.succ (extend z ρ) (ρ F) hf).2 hm⟩,
      fun ⟨hf,hm⟩ => ⟨hf,(realize_indexedPairAt C M 0 i.succ (extend z ρ) (ρ F) hf).1 hm⟩⟩

include M in
theorem exists_restriction (F i : T) : ∃ H : T, Restricts F i H := by
  obtain ⟨H,hH⟩ := modelSep (n:=1) C M (indexedPairAt 0 1) (fun _ => i) F
  refine ⟨H,fun z => ?_⟩
  constructor
  · intro hz
    let w : T := ⟨z,C.transitive hz H.property⟩
    obtain ⟨hf,hi⟩ := (hH w).1 hz
    exact ⟨hf,(realize_indexedPairAt C M (n:=2) 0 1 (extend w (fun _ : Fin 1 => i)) F hf).1 hi⟩
  · rintro ⟨hf,hi⟩
    let w : T := ⟨z,C.transitive hf F.property⟩
    exact (hH w).2 ⟨hf,(realize_indexedPairAt C M (n:=2) 0 1 (extend w (fun _ : Fin 1 => i)) F hf).2 hi⟩

theorem restrict_edge {F i H : T} (h : Restricts F i H) (a b : ZFSet.{u}) :
    ZFSet.pair a b∈H.val ↔ a∈i.val ∧ ZFSet.pair a b∈F.val := by
  refine (h _).trans ⟨?_,?_⟩
  · rintro ⟨hf,a',b',ha',he⟩
    exact ⟨(ZFSet.pair_inj.1 he).1.symm ▸ ha',hf⟩
  · exact fun ⟨ha,hf⟩ => ⟨hf,a,b,ha,rfl⟩

theorem restrict_unique {F i H J : T} (hH : Restricts F i H) (hJ : Restricts F i J) : H=J :=
  Subtype.ext (ZFSet.ext fun z => (hH z).trans (hJ z).symm)

theorem restrict_function {F a B i H : T} (hf : GraphFunction F.val a.val B.val)
    (h : Restricts F i H) (hi : i.val⊆a.val) : GraphFunction H.val i.val B.val := by
  refine ⟨?_,?_,fun _ _ _ h₁ h₂ => hf.single _ _ _ ((h _).1 h₁).1 ((h _).1 h₂).1⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := hf.total x (hi hx)
    exact ⟨y,hy,(restrict_edge C h x y).2 ⟨hx,he⟩⟩
  · intro z hz
    obtain ⟨hF,x,y,hx,he⟩ := (h z).1 hz
    obtain ⟨u,hu,v,hv,hz'⟩ := hf.entries z hF
    exact ⟨x,hx,v,hv,he.trans (congrArg (ZFSet.pair x) ((ZFSet.pair_inj.1 (he.symm.trans hz')).2))⟩

theorem restrict_nested {F i H j J : T} (hH : Restricts F i H) (hJ : Restricts F j J)
    (hj : j.val⊆i.val) : Restricts H j J := by
  intro z
  constructor
  · rintro hz
    obtain ⟨hf,a,b,ha,he⟩ := (hJ z).1 hz
    exact ⟨(hH z).2 ⟨hf,a,b,hj ha,he⟩,a,b,ha,he⟩
  · rintro ⟨hh,a,b,ha,he⟩
    exact (hJ z).2 ⟨((hH z).1 hh).1,a,b,ha,he⟩

def stepAt {n m : ℕ} (step : Formula (n+3)) (q i H : Fin m) (env : Fin n → Fin m) : Formula m :=
  relabel (extend q (extend i (extend H env))) step

theorem realize_stepAt {n m : ℕ} (step : Formula (n+3)) (q i H : Fin m) (env : Fin n → Fin m)
    (ρ : Fin m → T) :
    realize GroundMem (stepAt step q i H env) ρ ↔
      realize GroundMem step (extend (ρ q) (extend (ρ i) (extend (ρ H) (ρ ∘ env)))) := by
  rw [stepAt,realize_relabel]
  have h : ρ ∘ extend q (extend i (extend H env)) =
      extend (ρ q) (extend (ρ i) (extend (ρ H) (ρ ∘ env))) := by
    funext j
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun l => ?_) k
    exact Fin.cases rfl (fun _ => rfl) l
  rw [h]

structure Run {C : CodedGround P} (Step : GroundType C → GroundType C → GroundType C → Prop) (B a F : GroundType C) : Prop where
  fn : GraphFunction F.val a.val B.val
  steps : ∀ i q : GroundType C, i.val∈a.val → q.val∈B.val → ZFSet.pair i.val q.val∈F.val →
    ∃ H : GroundType C, Restricts F i H ∧ Step i H q

def runAt {n m : ℕ} (step : Formula (n+3)) (a F B : Fin m) (env : Fin n → Fin m) : Formula m :=
  (arrowAt F a B).and (boundedAll a (boundedAll B.succ
    (Axioms.imp (pairMemAt F.succ.succ 1 0)
      (.ex ((restrictAt F.succ.succ.succ 2 0).and
        (stepAt step 1 2 0 (fun j => (env j).succ.succ.succ)))))))

include M in
theorem realize_runAt {n m : ℕ} (step : Formula (n+3)) (a F B : Fin m) (env : Fin n → Fin m)
    (ρ : Fin m → T) :
    realize GroundMem (runAt step a F B env) ρ ↔
      Run (fun i H q => realize GroundMem step (extend q (extend i (extend H (ρ ∘ env)))))
        (ρ B) (ρ a) (ρ F) := by
  simp only [runAt,realize,realize_arrowAt C M,realize_boundedAll C,Axioms.realize_imp,
    realize_pairMemAt C M,realize_restrictAt (M:=M),realize_stepAt C]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁,fun i q hi hq he => h₂ i hi q hq he⟩,
    fun ⟨h₁,h₂⟩ => ⟨h₁,fun i hi q hq he => h₂ i q hi hq he⟩⟩

theorem run_restrict {Step : T → T → T → Prop} {B a F i H : T}
    (ha : a.val.IsOrdinal) (hi : i.val∈a.val)
    (hF : Run Step B a F) (hH : Restricts F i H) : Run Step B i H := by
  have hi' : i.val⊆a.val := fun _ hx => ha.isTransitive.mem_trans hx hi
  refine ⟨restrict_function C hF.fn hH hi',?_⟩
  intro j q hj hq he
  obtain ⟨J,hJ,hStep⟩ := hF.steps j q (hi' hj) hq ((restrict_edge C hH _ _).1 he).2
  have hji : j.val⊆i.val := fun _ hx => (ha.mem hi).isTransitive.mem_trans hx hj
  exact ⟨J,restrict_nested C hH hJ hji,hStep⟩

theorem runs_agree {Step : T → T → T → Prop} {B a b F G : T}
    (ha : a.val.IsOrdinal) (hb : b.val.IsOrdinal)
    (hF : Run Step B a F) (hG : Run Step B b G)
    (single : ∀ i H q r : T, Step i H q → Step i H r → q=r) :
    ∀ i q r : T, i.val∈a.val → i.val∈b.val → q.val∈B.val → r.val∈B.val →
      ZFSet.pair i.val q.val∈F.val → ZFSet.pair i.val r.val∈G.val → q=r := by
  intro i
  induction i using (InvImage.wf (fun x : T => x.val) ZFSet.mem_wf).induction with
  | h i ih =>
    intro q r hi₁ hi₂ hq hr he₁ he₂
    obtain ⟨H,hH,hqstep⟩ := hF.steps i q hi₁ hq he₁
    obtain ⟨J,hJ,hrstep⟩ := hG.steps i r hi₂ hr he₂
    have hEq : H=J := by
      apply Subtype.ext
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        obtain ⟨hf,x,w,hx,ez⟩ := (hH z).1 hz
        have xA := ha.isTransitive.mem_trans hx hi₁
        have xB := hb.isTransitive.mem_trans hx hi₂
        let x' : T := ⟨x,C.transitive hx i.property⟩
        have hxF : ZFSet.pair x w∈F.val := ez ▸ hf
        obtain ⟨a',_,w',hw',e⟩ := hF.fn.entries _ hxF
        have hw : w∈B.val := (ZFSet.pair_inj.1 e).2.symm ▸ hw'
        obtain ⟨v,hv,hxG⟩ := hG.fn.total x xB
        let w' := (⟨w,C.transitive hw B.property⟩ : T)
        let v' := (⟨v,C.transitive hv B.property⟩ : T)
        have ew := ih x' hx w' v' xA xB hw hv hxF hxG
        have ew' : w=v := congrArg Subtype.val ew
        exact (hJ z).2 ⟨ez.symm ▸ ew'.symm ▸ hxG,x,w,hx,ez⟩
      · intro hz
        obtain ⟨hg,x,w,hx,ez⟩ := (hJ z).1 hz
        have xA := ha.isTransitive.mem_trans hx hi₁
        have xB := hb.isTransitive.mem_trans hx hi₂
        let x' : T := ⟨x,C.transitive hx i.property⟩
        have hxG : ZFSet.pair x w∈G.val := ez ▸ hg
        obtain ⟨a',_,w',hw',e⟩ := hG.fn.entries _ hxG
        have hw : w∈B.val := (ZFSet.pair_inj.1 e).2.symm ▸ hw'
        obtain ⟨v,hv,hxF⟩ := hF.fn.total x xA
        let w' := (⟨w,C.transitive hw B.property⟩ : T)
        let v' := (⟨v,C.transitive hv B.property⟩ : T)
        have ew := ih x' hx v' w' xA xB hv hw hxF hxG
        have ew' : v=w := congrArg Subtype.val ew
        exact (hH z).2 ⟨ez.symm ▸ ew' ▸ hxF,x,w,hx,ez⟩
    exact single i H q r hqstep (hEq.symm ▸ hrstep)

theorem run_unique {Step : T → T → T → Prop} {B a F G : T}
    (ha : a.val.IsOrdinal) (hF : Run Step B a F) (hG : Run Step B a G)
    (single : ∀ i H q r : T, Step i H q → Step i H r → q=r) : F=G := by
  have one (aF aG : T) (f : Run Step B a aF) (g : Run Step B a aG) :
      aF.val⊆aG.val := by
    intro z hz
    obtain ⟨i,hi,w,hw,he⟩ := f.fn.entries _ hz
    obtain ⟨v,hv,hvg⟩ := g.fn.total i hi
    let i' : T := ⟨i,C.transitive hi a.property⟩
    let w' : T := ⟨w,C.transitive hw B.property⟩
    let v' : T := ⟨v,C.transitive hv B.property⟩
    have ew := runs_agree C ha ha f g single i' w' v' hi hi hw hv (he ▸ hz) hvg
    have ew' : w=v := congrArg Subtype.val ew
    exact he.symm ▸ ew'.symm ▸ hvg
  exact Subtype.ext (ZFSet.ext fun _ => ⟨fun h => one F G hF hG h,fun h => one G F hG hF h⟩)

def rowOut {n : ℕ} (step : Formula (n+3)) : Formula (n+3) :=
  .ex (.ex ((pairAt 2 3 1).and ((Formula.mem 1 4).and
    ((runAt step 3 0 4 (fun j => (((((j.succ).succ).succ).succ).succ))).and
      (stepAt step 1 3 0 (fun j => (((((j.succ).succ).succ).succ).succ)))))))

include M in
theorem realize_rowOut {n : ℕ} (step : Formula (n+3)) (env : Fin n → T)
    (z i B : T) :
    realize GroundMem (rowOut step) (extend z (extend i (extend B env))) ↔
      ∃ q H : T, z.val=ZFSet.pair i.val q.val ∧ q.val∈B.val ∧
        Run (fun i H q => realize GroundMem step (extend q (extend i (extend H env)))) B i H ∧
        realize GroundMem step (extend q (extend i (extend H env))) := by
  simp only [rowOut,realize,ground_realize_pairAt C M,realize_runAt (M:=M),realize_stepAt C]
  rfl

include M in
/-- Execute a uniquely specified pure ground step along every initial
segment of α. The step need only be defined on an actual valid history. -/
theorem actual_ordinal_recursion (α B : T) (hα : α.val.IsOrdinal)
    {n : ℕ} (step : Formula (n+3)) (env : Fin n → T)
    (next : ∀ i H : T, i.val∈α.val →
      Run (fun i H q => realize GroundMem step (extend q (extend i (extend H env)))) B i H →
      ∃ q : T, q.val∈B.val ∧ realize GroundMem step (extend q (extend i (extend H env))))
    (single : ∀ i H q r : T, realize GroundMem step (extend q (extend i (extend H env))) →
      realize GroundMem step (extend r (extend i (extend H env))) → q=r) :
    ∃ F : T, Run (fun i H q => realize GroundMem step (extend q (extend i (extend H env)))) B α F := by
  let Step (i H q : T) := realize GroundMem step (extend q (extend i (extend H env)))
  suffices rec : ∀ a : T, a.val∈α.val ∨ a=α → ∃ F : T, Run Step B a F by
    exact rec α (Or.inr rfl)
  intro a
  induction a using (InvImage.wf (fun x : T => x.val) ZFSet.mem_wf).induction with
  | h a ih =>
    intro ha
    have haO : a.val.IsOrdinal := ha.elim hα.mem (fun h => h.symm ▸ hα)
    have subs (i : T) (hi : i.val∈a.val) : i.val∈α.val :=
      ha.elim (fun h => hα.isTransitive.mem_trans hi h) (fun h => h ▸ hi)
    obtain ⟨raw,hRaw,hMem⟩ := replace_ground_range C M a (rowOut step) (extend B env) (by
      intro i hi
      obtain ⟨H,hH⟩ := ih i hi (Or.inl (subs i hi))
      obtain ⟨q,hq,hNext⟩ := next i H (subs i hi) hH
      let z : T := ⟨_,rawPair_ground C M i.property q.property⟩
      refine ⟨z,(realize_rowOut C M step env z i B).2 ⟨q,H,rfl,hq,hH,hNext⟩,?_⟩
      intro z' hz'
      obtain ⟨q',H',he,hq',hH',hs'⟩ := (realize_rowOut C M step env z' i B).1 hz'
      have hh := run_unique C (hα.mem (subs i hi)) hH hH' single
      have he' := single i H q q' hNext (hh.symm ▸ hs')
      exact Subtype.ext (he.trans (he'.symm ▸ rfl)))
    let F : T := ⟨raw,hRaw⟩
    have read (z : T) : z.val∈F.val ↔ ∃ i q H : T, i.val∈a.val ∧ q.val∈B.val ∧
        z.val=ZFSet.pair i.val q.val ∧ Run Step B i H ∧ Step i H q := by
      constructor
      · intro hz
        obtain ⟨i,hi,h⟩ := (hMem z).1 hz
        obtain ⟨q,H,he,hq,hH,hStep⟩ := (realize_rowOut C M step env z i B).1 h
        exact ⟨i,q,H,hi,hq,he,hH,hStep⟩
      · rintro ⟨i,q,H,hi,hq,he,hH,hStep⟩
        exact (hMem z).2 ⟨i,hi,(realize_rowOut C M step env z i B).2 ⟨q,H,he,hq,hH,hStep⟩⟩
    have edge (i q : T) : ZFSet.pair i.val q.val∈F.val ↔
        i.val∈a.val ∧ q.val∈B.val ∧ ∃ H : T, Run Step B i H ∧ Step i H q := by
      let z : T := ⟨_,rawPair_ground C M i.property q.property⟩
      constructor
      · intro hz
        obtain ⟨i',q',H,hi,hq,he,hH,hStep⟩ := (read z).1 hz
        obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.1 he
        have hi' : i'=i := Subtype.ext e₁.symm
        have hq' : q'=q := Subtype.ext e₂.symm
        exact ⟨e₁.symm ▸ hi,e₂.symm ▸ hq,H,hi' ▸ hH,hi' ▸ hq' ▸ hStep⟩
      · rintro ⟨hi,hq,H,hH,hStep⟩
        exact (read z).2 ⟨i,q,H,hi,hq,rfl,hH,hStep⟩
    have hG : GraphFunction F.val a.val B.val := by
      refine ⟨?_,?_,?_⟩
      · intro i hi
        let i' : T := ⟨i,C.transitive hi a.property⟩
        obtain ⟨H,hH⟩ := ih i' hi (Or.inl (subs i' hi))
        obtain ⟨q,hq,he⟩ := next i' H (subs i' hi) hH
        exact ⟨q.val,hq,(edge i' q).2 ⟨hi,hq,H,hH,he⟩⟩
      · intro z hz
        obtain ⟨i,q,_,hi,hq,he,_,_⟩ := (read ⟨z,C.transitive hz F.property⟩).1 hz
        exact ⟨i.val,hi,q.val,hq,he⟩
      · intro i q r hq hr
        obtain ⟨i₁,q₁,H₁,hIn,_,he₁,hw₁,hs₁⟩ := (read ⟨_,C.transitive hq F.property⟩).1 hq
        obtain ⟨i₂,q₂,H₂,_,_,he₂,hw₂,hs₂⟩ := (read ⟨_,C.transitive hr F.property⟩).1 hr
        obtain ⟨ei₁,eq₁⟩ := ZFSet.pair_inj.1 he₁
        obtain ⟨ei₂,eq₂⟩ := ZFSet.pair_inj.1 he₂
        have ei : i₁=i₂ := Subtype.ext (ei₁.symm.trans ei₂)
        subst i₂
        have eH := run_unique C (haO.mem hIn) hw₁ hw₂ single
        have eQ := single i₁ H₁ q₁ q₂ hs₁ (eH.symm ▸ hs₂)
        exact eq₁.trans ((congrArg Subtype.val eQ).trans eq₂.symm)
    refine ⟨F,⟨hG,?_⟩⟩
    intro i q hi _ he
    obtain ⟨_,_,H,hH,hStep⟩ := (edge i q).1 he
    refine ⟨H,?_,hStep⟩
    have matchRow (j b c : T) (hj : j.val∈i.val) (hb : b.val∈B.val)
        (hHb : ZFSet.pair j.val b.val∈H.val) (hFc : ZFSet.pair j.val c.val∈F.val) : b=c := by
      obtain ⟨J,hJ,hStepJ⟩ := hH.steps j b hj hb hHb
      obtain ⟨_,_,J',hJ',hStepJ'⟩ := (edge j c).1 hFc
      have hiO := haO.mem hi
      have hR := run_restrict C hiO hj hH hJ
      have ej := run_unique C (hiO.mem hj) hR hJ' single
      exact single j J b c hStepJ (ej.symm ▸ hStepJ')
    intro z
    constructor
    · intro hz
      obtain ⟨a',ha',b,hb,ez⟩ := hH.fn.entries z hz
      let a₀ : T := ⟨a',C.transitive ha' i.property⟩
      let b₀ : T := ⟨b,C.transitive hb B.property⟩
      have haA := haO.isTransitive.mem_trans ha' hi
      obtain ⟨c,hc,he⟩ := hG.total a' haA
      let c₀ : T := ⟨c,C.transitive hc B.property⟩
      have e := congrArg Subtype.val (matchRow a₀ b₀ c₀ ha' hb (ez ▸ hz) he)
      have e' : b=c := e
      exact ⟨ez.symm ▸ e'.symm ▸ he,a',b,ha',ez⟩
    · rintro ⟨hz,a',b,ha',ez⟩
      obtain ⟨j,_,c,hc,eF⟩ := hG.entries z hz
      have hb : b∈B.val := (ZFSet.pair_inj.1 (ez.symm.trans eF)).2.symm ▸ hc
      let a₀ : T := ⟨a',C.transitive ha' i.property⟩
      let b₀ : T := ⟨b,C.transitive hb B.property⟩
      obtain ⟨d,hd,he⟩ := hH.fn.total a' ha'
      let d₀ : T := ⟨d,C.transitive hd B.property⟩
      have eq := congrArg Subtype.val (matchRow a₀ d₀ b₀ ha' hd he (ez ▸ hz))
      have eq' : d=b := eq
      exact ez.symm ▸ eq' ▸ he

#print axioms actual_ordinal_recursion

end KYGroundModel.PriorPureRecursion
