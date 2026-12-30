import KYPortableOrdinaryChoice
import KYPortableTailCompose

/-! A single pool of arbitrary hereditarily symmetric descendants that are
fixed by one support subgroup. No hypothesis on all support buckets. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open GroundNameAction PortableSlice
open UltrapowerSentence (boundedAll)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def PoolSelected (Q G I Inc Act D m a : A) : Prop :=
  R a D ∧ ClosedHS R M a Q G I Inc Act (InternalOmega.zero R M) ∧
    ∀ g, R g G → R (pair R M m g) Inc → PortableMove.Moves R M Q Act g (InternalOmega.zero R M) a a

def PoolBucket (Q G I Inc Act D m top d : A) : Prop :=
  ∀ p, R p d ↔ ∃ a, PoolSelected R M Q G I Inc Act D m a ∧ p=pair R M top a

theorem exists_pool_bucket (Q G I Inc Act D m top : A) :
    ∃ b, PoolBucket R M Q G I Inc Act D m top b := by
  let z := InternalOmega.zero R M
  let P (a : A) := ClosedHS R M a Q G I Inc Act z ∧
    ∀ g, R g G → R (pair R M m g) Inc → PortableMove.Moves R M Q Act g z a a
  let φ : Formula 8 := (admittedHSAt 0 1 2 7 3 4 5).and
    (boundedAll 2 (Axioms.imp (pairMemAt 4 7 0) (moveQueryAt 1 1 2 5 0 6)))
  let d : Def R P := ⟨7,φ,![Q,G,Inc,Act,z,m,I],fun a => by
    simp only [φ,P,boundedAll,Axioms.realize_all,Axioms.realize_imp,realize,
      realize_admittedHSAt_any R M,realize_pairMemAt_any R M,PortableMove.realize_moveQuery R M]
    rfl⟩
  let E := sep R M D d
  have hE (a : A) : R a E ↔ PoolSelected R M Q G I Inc Act D m a :=
    mem_sep R M D d a
  refine ⟨product R M (single R M top) E,fun u => ?_⟩
  rw [mem_product R M]
  constructor
  · rintro ⟨p,a,hp,ha,he⟩
    exact ⟨a,(hE a).1 ha,((mem_single R M top p).1 hp) ▸ he⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨top,a,(mem_single R M top top).2 rfl,(hE a).2 ha,he⟩

theorem poolBucket_entry {Q G I Inc Act D m top b : A}
    (h : PoolBucket R M Q G I Inc Act D m top b) (p a : A) :
    R (pair R M p a) b ↔ p=top ∧ PoolSelected R M Q G I Inc Act D m a := by
  rw [h]
  constructor
  · rintro ⟨c,hc,he⟩
    obtain ⟨hp,ha⟩ := pair_inj R M he
    exact ⟨hp,ha.symm ▸ hc⟩
  · rintro ⟨rfl,ha⟩; exact ⟨a,ha,rfl⟩

theorem pool_bucket_labelled {Q G I Inc Act D m top b : A} (ht : R top Q)
    (h : PoolBucket R M Q G I Inc Act D m top b) : PortableMove.Labelled R M Q b :=
  fun p hp => by
    obtain ⟨c,_,he⟩ := (h p).1 hp
    exact ⟨top,c,ht,he⟩

variable (Q G I Inc Act top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) := ⟨Laws⟩

variable (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
variable (j₀ : A) (hj₀ : R j₀ I)
variable (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
variable (hSupp : MeetSupports R M G I Inc)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ fixedTop

include ht hj₀ fixedTop hSupp in
theorem pool_enumRoot_closedHS {D i b L t : A}
    (hi : R i I) (hb : PoolBucket R M Q G I Inc Act D i top b)
    (h : EnumRoot R M top L b t) : ClosedHS R M t Q G I Inc Act z₀ := by
  apply closedHS_of_local_children R M
  · refine localOK_of_rows R M (fun w hw => ?_) ⟨i,hi,fun g hg hInc => ?_⟩
    · obtain ⟨p,y,j,c,hr,_,_,rfl⟩ := (h w).1 hw
      exact ⟨p,((poolBucket_entry R M hb p y).1 hr).1.symm ▸ ht,_,rfl⟩
    · have hMove (p c : A) (hpc : R (pair R M p c) t) :
          PortableMove.CondMove R M Act g p p ∧ PortableMove.Moves R M Q Act g z₀ c c := by
        obtain ⟨y,j,x,he,_,hx,rfl⟩ := (enumRoot_entry R M h p c).1 hpc
        obtain ⟨rfl,hs⟩ := (poolBucket_entry R M hb p y).1 he
        refine ⟨fixedTop g hg,pairName_move R M ht (fixedTop g hg) ?_ (hs.2.2 g hg hInc)⟩
        exact check_moves R M hx ht (fixedTop g hg)
      apply (PortableMove.moves_iff_steps R M Q Act g z₀ t t).2
      constructor <;> intro p c hp hc <;> exact ⟨p,c,hp,hc,(hMove p c hc).1,(hMove p c hc).2⟩
  · rintro q ⟨p,hp,hq⟩
    obtain ⟨y,j,c,he,_,hc,rfl⟩ := (enumRoot_entry R M h p q).1 hq
    have hy := ((poolBucket_entry R M hb p y).1 he).2.2.1
    have hc' := check_closedHS R M (C:=Inc) (z:=z₀) hc ht hj₀ fixedTop
    exact doubleName_closedHS R M ht fixedTop hSupp
      (doubleName_closedHS R M ht fixedTop hSupp hc' hc')
      (doubleName_closedHS R M ht fixedTop hSupp hc' hy)

include ht fixedTop in
theorem pool_bucket_closedHS {D m b : A} (hm : R m I)
    (hb : PoolBucket R M Q G I Inc Act D m top b) :
    ClosedHS R M b Q G I Inc Act z₀ := by
  apply closedHS_of_local_children R M
  · have rows (p : A) (hp : R p b) : ∃ q, R q Q ∧ ∃ y, p=pair R M q y := by
      obtain ⟨q,y,hq,e⟩ := pool_bucket_labelled R M ht hb p hp
      exact ⟨q,hq,y,e⟩
    refine localOK_of_rows R M rows ⟨m,hm,fun g hg hInc => ?_⟩
    have hMove (p c : A) (hpc : R (pair R M p c) b) :
        PortableMove.CondMove R M Act g p p ∧ PortableMove.Moves R M Q Act g z₀ c c := by
      obtain ⟨rfl,hc⟩ := (poolBucket_entry R M hb p c).1 hpc
      exact ⟨fixedTop g hg,hc.2.2 g hg hInc⟩
    apply (PortableMove.moves_iff_steps R M Q Act g z₀ b b).2
    constructor <;> intro p c hp hc <;> exact ⟨p,c,hp,hc,(hMove p c hc).1,(hMove p c hc).2⟩
  · rintro q ⟨p,_,hq⟩
    exact ((poolBucket_entry R M hb p q).1 hq).2.2.1

#print axioms exists_pool_bucket
#print axioms pool_enumRoot_closedHS
#print axioms pool_bucket_closedHS

end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
