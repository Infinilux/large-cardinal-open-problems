import KYPortableOrdinaryChoice
import KYPortableTailCompose

/-! An ordinary enumeration argument that does not need trivial action:
use top-labelled entries for each individually supported child. Inactive
children are allowed; intersect the range with the actual parent later. -/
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

def ChildSupported (Q G Inc Act z x i a : A) : Prop :=
  child R M Q a x ∧ ∀ g, R g G → R (pair R M i g) Inc → PortableMove.Moves R M Q Act g z a a

def TopBucket (Q G Inc Act z x i top d : A) : Prop :=
  ∀ p, R p d ↔ ∃ a, ChildSupported R M Q G Inc Act z x i a ∧ p=pair R M top a

theorem exists_supported_bucket (Q G Inc Act z x i top : A) :
    ∃ d, TopBucket R M Q G Inc Act z x i top d := by
  obtain ⟨C,hC⟩ := PortableTail.exists_children R M Q x
  let P (a : A) := ∀ g, R g G → R (pair R M i g) Inc → PortableMove.Moves R M Q Act g z a a
  let φ : Formula 7 := boundedAll 2 (Axioms.imp (pairMemAt 4 7 0) (moveQueryAt 1 1 2 5 0 6))
  let d : Def R P := ⟨6,φ,![Q,G,Inc,Act,z,i],fun a => by
    simp only [φ,P,boundedAll,Axioms.realize_all,Axioms.realize_imp,realize,
      realize_pairMemAt_any R M,PortableMove.realize_moveQuery R M]
    rfl⟩
  let E := sep R M C d
  have hE (a : A) : R a E ↔ ChildSupported R M Q G Inc Act z x i a :=
    (mem_sep R M C d a).trans ((hC a).and Iff.rfl)
  refine ⟨product R M (single R M top) E,fun u => ?_⟩
  rw [mem_product R M]
  constructor
  · rintro ⟨p,a,hp,ha,he⟩
    exact ⟨a,(hE a).1 ha,((mem_single R M top p).1 hp) ▸ he⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨top,a,(mem_single R M top top).2 rfl,(hE a).2 ha,he⟩

theorem topBucket_entry {Q G Inc Act z x i top d : A}
    (h : TopBucket R M Q G Inc Act z x i top d) (p a : A) :
    R (pair R M p a) d ↔ p=top ∧ ChildSupported R M Q G Inc Act z x i a := by
  rw [h]
  constructor
  · rintro ⟨b,hb,he⟩
    obtain ⟨hp,ha⟩ := pair_inj R M he
    exact ⟨hp,ha.symm ▸ hb⟩
  · rintro ⟨rfl,ha⟩; exact ⟨a,ha,rfl⟩

theorem top_bucket_labelled {Q G Inc Act z x i top d : A} (ht : R top Q)
    (h : TopBucket R M Q G Inc Act z x i top d) : PortableMove.Labelled R M Q d :=
  fun p hp => by
    obtain ⟨b,_,he⟩ := (h p).1 hp
    exact ⟨top,b,ht,he⟩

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
theorem supported_enumRoot_closedHS (a : A₀) {i b L t : A}
    (hi : R i I) (hb : TopBucket R M Q G Inc Act z₀ a.val i top b)
    (h : EnumRoot R M top L b t) : ClosedHS R M t Q G I Inc Act z₀ := by
  apply closedHS_of_local_children R M
  · refine localOK_of_rows R M (fun w hw => ?_) ⟨i,hi,fun g hg hInc => ?_⟩
    · obtain ⟨p,y,j,c,hr,_,_,rfl⟩ := (h w).1 hw
      exact ⟨p,((topBucket_entry R M hb p y).1 hr).1.symm ▸ ht,_,rfl⟩
    · have hMove (p c : A) (hpc : R (pair R M p c) t) :
          PortableMove.CondMove R M Act g p p ∧ PortableMove.Moves R M Q Act g z₀ c c := by
        obtain ⟨y,j,x,he,_,hx,rfl⟩ := (enumRoot_entry R M h p c).1 hpc
        obtain ⟨rfl,hs⟩ := (topBucket_entry R M hb p y).1 he
        refine ⟨fixedTop g hg,pairName_move R M ht (fixedTop g hg) ?_ (hs.2 g hg hInc)⟩
        exact check_moves R M hx ht (fixedTop g hg)
      apply (PortableMove.moves_iff_steps R M Q Act g z₀ t t).2
      constructor <;> intro p c hp hc <;> exact ⟨p,c,hp,hc,(hMove p c hc).1,(hMove p c hc).2⟩
  · rintro q ⟨p,hp,hq⟩
    obtain ⟨y,j,c,he,_,hc,rfl⟩ := (enumRoot_entry R M h p q).1 hq
    have hy := (native_iff_closedHS R M Q G I Inc Act y).1
      (native_HSCode_child R M Q G I Inc Act a y ((topBucket_entry R M hb p y).1 he).2.1)
    have hc' := check_closedHS R M (C:=Inc) (z:=z₀) hc ht hj₀ fixedTop
    exact doubleName_closedHS R M ht fixedTop hSupp
      (doubleName_closedHS R M ht fixedTop hSupp hc' hc')
      (doubleName_closedHS R M ht fixedTop hSupp hc' hy)

end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
