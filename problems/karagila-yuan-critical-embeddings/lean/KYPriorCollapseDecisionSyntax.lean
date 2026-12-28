import KYPriorCollapseGeneric
import KYGroundGenericity
import KYGroundCheckNames

set_option maxHeartbeats 850000
set_option Elab.async false

/-! Pure formulas for collapse membership decisions and their ordinary
generic soundness. Every decision is the exact atomic forcing relation
on real prior name codes, not an externally supplied decision oracle. -/
namespace KYGroundModel.PriorCollapseNative
open KYForcingNames KYForcingNames.Atomic GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (boundedAll realize_boundedAll)
open KYGroundModel.PriorEastonForcingCodes
open KYGroundModel.GroundAtomic
open KYGroundModel.GroundForcing
open KYGroundModel.GroundRelationRecursion (subsetsAt realize_subsetsAt)
open KYGroundModel.GroundCheck
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val
local notation "V" => codeGround C Q

def memAtomAt {n : ℕ} (p a b : Fin n) (A : Fin 6 → Fin n) : Formula n :=
  relabel ![p,a,b,A 0,A 1,A 2,A 3,A 4,A 5] (atomQuery .member)

def checkAtCollapse {n : ℕ} (top i b : Fin n) : Formula n :=
  relabel ![b,i,top] checkCodeFormula

include M in
theorem realize_checkAtCollapse {n : ℕ} (top i b : Fin n) (env : Fin n → T) :
    realize GroundMem (checkAtCollapse top i b) env ↔ (env b).val=checkCode (env top).val (env i).val := by
  have e : env ∘ ![b,i,top] = extend (env b) (extend (env i) (extend (env top) Fin.elim0)) := by
    funext j
    fin_cases j <;> rfl
  rw [checkAtCollapse,realize_relabel,e]
  exact realize_checkCodeFormula C M (env top) (env i) (env b)

theorem realize_memAtomAtRaw {Y : Type u} [Preorder Y] (E : CodedGround Y)
    (Z : GroundModelZF E) (enc : Y → ZFSet.{u}) (inj : Function.Injective enc)
    (D : PosetCodes E enc) (he : E.condCode = enc) {n : ℕ}
    (q a b : Fin n) (A : Fin 6 → Fin n) (env : Fin n → GroundType E)
    (hA : ∀ j, env (A j)=atomicGroundParams E Z enc D j) (p : Y)
    (hp : (env q).val=enc p) (x y : Name Y)
    (hx : CanonicalDecoder.decode enc inj (env a).val=some x)
    (hy : CanonicalDecoder.decode enc inj (env b).val=some y) :
    realize GroundMem (memAtomAt q a b A) env ↔ ForcedAtom p x y .member := by
  rw [memAtomAt,realize_relabel,show env ∘ ![q,a,b,A 0,A 1,A 2,A 3,A 4,A 5] =
    extend (env q) (extend (env a) (extend (env b) (atomicGroundParams E Z enc D))) by
      funext j
      fin_cases j <;> first | rfl | exact hA _]
  exact atomQuery_correct E Z enc inj D he (env q) (env a) (env b) p hp x y hx hy .member

noncomputable def atomParams (D : PosetCodes V (code (Q:=Q.val))) : Fin 6 → T :=
  atomicGroundParams V (show GroundModelZF V from M) (code (Q:=Q.val)) D

include M in
theorem realize_memAtomAt (D : PosetCodes V (code (Q:=Q.val))) {n : ℕ}
    (q a b : Fin n) (A : Fin 6 → Fin n) (env : Fin n → T)
    (hA : ∀ j, env (A j)=atomParams M D j) (p : ℙ) (hp : (env q).val=code p)
    (x y : Name ℙ) (hx : (V).decode (env a).val=some x) (hy : (V).decode (env b).val=some y) :
    realize GroundMem (memAtomAt q a b A) env ↔ MemForce p x y := by
  change realize (GroundMem (C := V)) (memAtomAt q a b A) env ↔ ForcedAtom p x y .member
  exact realize_memAtomAtRaw V (show GroundModelZF V from M) (code (Q:=Q.val))
    code_injective D rfl q a b A env hA p hp x y hx hy

def checkMemAt {n : ℕ} (p i root top : Fin n) (A : Fin 6 → Fin n) : Formula n :=
  .ex ((checkAtCollapse top.succ i.succ 0).and
    (memAtomAt p.succ 0 root.succ (fun j => (A j).succ)))

def checkDecideAt {n : ℕ} (p i root top Q : Fin n) (A : Fin 6 → Fin n) : Formula n :=
  Axioms.disj (checkMemAt p i root top A)
    (boundedAll Q (Axioms.imp (subsetsAt p.succ 0)
      (.not (checkMemAt 0 i.succ root.succ top.succ (fun j => (A j).succ)))))

def CheckDecision {Y : Type u} [Preorder Y] (p top : Y) (i : ZFSet.{u}) (x : Name Y) : Prop :=
  MemForce p (Name.check top i) x ∨
    ∀ q : Y, q≤p → ¬ MemForce q (Name.check top i) x

include M in
theorem realize_checkMemAt (D : PosetCodes V (code (Q:=Q.val))) {n : ℕ}
    (p i root t : Fin n) (A : Fin 6 → Fin n) (env : Fin n → T)
    (hA : ∀ j, env (A j)=atomParams M D j) (q top : ℙ)
    (hq : (env p).val=code q) (ht : (env t).val=code top)
    (x : Name ℙ) (hx : (V).decode (env root).val=some x) :
    realize GroundMem (checkMemAt p i root t A) env ↔ MemForce q (Name.check top (env i).val) x := by
  let R : RootCoding V := CanonicalDecoder.rootCoding code code_injective C.ground C.transitive
    Q.val Q.property code_mem
  let input : GroundType V := ⟨(env i).val,(env i).property⟩
  have cCheck : (V).decode (checkCode (env t).val (env i).val)=some (Name.check top (env i).val) := by
    rw [ht]
    exact checkCode_decodes V M R top input
  change (∃ b : T,
    realize GroundMem (checkAtCollapse t.succ i.succ 0) (extend b env) ∧
    realize GroundMem (memAtomAt p.succ 0 root.succ (fun j => (A j).succ)) (extend b env)) ↔ _
  constructor
  · rintro ⟨b,hb,hMem⟩
    have he : b.val=checkCode (env t).val (env i).val :=
      (realize_checkAtCollapse M t.succ i.succ 0 (extend b env)).1 hb
    have hB : (V).decode b.val=some (Name.check top (env i).val) := he.symm ▸ cCheck
    exact (realize_memAtomAt M D p.succ 0 root.succ (fun j => (A j).succ) (extend b env) hA q hq _ x hB hx).1 hMem
  · intro h
    let b : T := ⟨_,checkCode_ground C M (env t) (env i)⟩
    exact ⟨b,(realize_checkAtCollapse M t.succ i.succ 0 (extend b env)).2 rfl,
      (realize_memAtomAt M D p.succ 0 root.succ (fun j => (A j).succ) (extend b env) hA q hq _ x cCheck hx).2 h⟩

include M in
theorem realize_checkDecideAt (D : PosetCodes V (code (Q:=Q.val))) {n : ℕ}
    (p i root t J : Fin n) (A : Fin 6 → Fin n) (env : Fin n → T)
    (hA : ∀ j, env (A j)=atomParams M D j) (q top : ℙ)
    (hq : (env p).val=code q) (ht : (env t).val=code top) (hJ : (env J).val=Q.val)
    (x : Name ℙ) (hx : (V).decode (env root).val=some x) :
    realize GroundMem (checkDecideAt p i root t J A) env ↔ CheckDecision q top (env i).val x := by
  rw [checkDecideAt,Axioms.realize_disj,realize_checkMemAt M D p i root t A env hA q top hq ht x hx,
    realize_boundedAll C,CheckDecision]
  apply or_congr Iff.rfl
  simp only [Axioms.realize_imp,realize_subsetsAt C,realize]
  change (∀ r : T, r.val∈(env J).val → (env p).val⊆r.val →
    ¬ realize GroundMem (checkMemAt 0 i.succ root.succ t.succ (fun j => (A j).succ)) (extend r env)) ↔ _
  constructor
  · intro h r hr
    let r' := conditionObject Q r
    have h₁ : r'.val∈(env J).val := hJ.symm ▸ code_mem r
    have h₂ : (env p).val⊆r'.val := hq.symm ▸ (le_iff_code r q).1 hr
    exact fun hMem => h r' h₁ h₂
      ((realize_checkMemAt M D 0 i.succ root.succ t.succ (fun j => (A j).succ) (extend r' env) hA r top rfl ht x hx).2 hMem)
  · intro h r hr hle hPos
    obtain ⟨r',hr'⟩ := code_surjective (hJ ▸ hr)
    have hh : r'≤q := (le_iff_code r' q).2 (hr'.symm ▸ hq ▸ hle)
    exact h r' hh
      ((realize_checkMemAt M D 0 i.succ root.succ t.succ (fun j => (A j).succ) (extend r env) hA r' top hr'.symm ht x hx).1 hPos)

theorem check_decision_dense {Y : Type u} [Preorder Y] (p top : Y) (i : ZFSet.{u}) (x : Name Y) :
    ∃ q≤p, CheckDecision q top i x := by
  by_cases h : ∃ q≤p, MemForce q (Name.check top i) x
  · obtain ⟨q,hq,hm⟩ := h
    exact ⟨q,hq,Or.inl hm⟩
  · exact ⟨p,le_rfl,Or.inr fun q hq hm => h ⟨q,hq,hm⟩⟩

theorem check_decision_mono {Y : Type u} [Preorder Y] {p q top : Y} {i : ZFSet.{u}} {x : Name Y}
    (hle : p≤q) (h : CheckDecision q top i x) : CheckDecision p top i x :=
  h.elim (fun hm => Or.inl (memForce_mono hle hm))
    (fun hn => Or.inr fun r hr => hn r (hr.trans hle))

include M in
theorem collapse_atomic_generic (D : PosetCodes V (code (Q:=Q.val))) (F : Set ℙ)
    (gF : ExternalF C Q F) :
    GenericOver (obligations {x | (V).arena.admits x}) F := by
  have eligible (E : Set ℙ) (hE : E∈obligations {x | (V).arena.admits x}) :=
    atomic_obligations_ground code code_injective C.ground C.transitive M D _ (fun _ h => h) hE
  refine GenericOver.of_globalMeeting (C := GroundConditionSets V (code (Q:=Q.val)))
    gF.nonempty gF.up gF.directed
    (fun E hE p => globalize_ground V M code D E p (eligible E hE)) ?_
  intro E hE hDense
  obtain ⟨(d : ZFSet.{u}),hd,hCode⟩ := hE
  have hDense' (q : ℙ) : ∃ r≤q, code r∈d := by
    obtain ⟨r,hr,he⟩ := hDense q
    exact ⟨r,hr,(hCode r).2 he⟩
  obtain ⟨r,hr,he⟩ := gF.meet ⟨d,hd⟩ hDense'
  exact ⟨r,hr,(hCode r).1 he⟩

include M in
theorem check_decision_sound (D : PosetCodes V (code (Q:=Q.val))) (F : Set ℙ)
    (gF : ExternalF C Q F) (p top : ℙ) (hp : p∈F) (htop : top∈F)
    (i : T) (x : Name ℙ) (hx : (V).arena.admits x) (h : CheckDecision p top i.val x) :
    i.val∈Name.val F x ↔ MemForce p (Name.check top i.val) x := by
  let R : RootCoding V := CanonicalDecoder.rootCoding code code_injective C.ground C.transitive
    Q.val Q.property code_mem
  have hi : (V).arena.admits (Name.check top i.val) :=
    arbitrary_checkName_admitted V M R top i.property
  have truth := (atomic_truth {x | (V).arena.admits x} F (collapse_atomic_generic M D F gF)
    (fun {_ _} h h' => (V).arena.subname h h') (Name.check top i.val) x hi hx).2.1
  rw [Name.val_check htop] at truth
  constructor
  · intro hi
    rcases h with hp'|hn
    · exact hp'
    · obtain ⟨q,hq,hqf⟩ := truth.2 hi
      obtain ⟨r,_,hrp,hrq⟩ := gF.directed hp hq
      exact (hn r hrp (memForce_mono hrq hqf)).elim
  · exact fun h => truth.1 ⟨p,hp,h⟩

#print axioms realize_checkDecideAt
#print axioms check_decision_sound

end KYGroundModel.PriorCollapseNative
