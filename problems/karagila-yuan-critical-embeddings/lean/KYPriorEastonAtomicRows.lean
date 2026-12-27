import KYPriorEastonForcingCodes
import KYPriorEastonOpposingBits
import KYAtomicForcing

set_option maxHeartbeats 700000
set_option Elab.async false

/-! The actual raw row names over the literal prior-ground order, and
their syntactic inequality under opposite assigned writes. This does
not require a generic filter through the deciding condition. -/
namespace KYGroundModel.PriorEastonAtomicRows

open KYForcingNames KYForcingNames.Atomic
open PriorEastonConditions PriorEastonForcingCodes
open PriorEastonAction
open GroundDischarge GroundHS
open PriorEastonAssembly (zero one bits StageData)
open scoped Classical
noncomputable section
universe u

/-- Ordinary check entries, for any actual typed condition order. -/
theorem check_entry_iff {Q : Type u} {p₀ p : Q} (x : ZFSet.{u}) (c : Name Q) :
    (p,c)∈Name.entries (Name.check p₀ x) ↔ p=p₀ ∧ ∃ z∈x, c=Name.check p₀ z := by
  revert x
  apply Quotient.ind
  intro a
  rcases a with ⟨J,f⟩
  change (p,c) ∈ Name.entries (Name.check p₀ (ZFSet.mk ⟨J,f⟩)) ↔ _
  rw [Name.check_mk]
  constructor
  · rintro ⟨i,hi⟩
    have hp : p₀ = p := congrArg Prod.fst hi
    have hc : Name.mk (RawName.check p₀ (f i)) = c := congrArg Prod.snd hi
    refine ⟨hp.symm,ZFSet.mk (f i),?_ ,hc.symm.trans (Name.check_mk _ _).symm⟩
    exact ZFSet.mk_mem_iff.mpr ⟨i,PSet.Equiv.rfl⟩
  · rintro ⟨hp,y,hy,rfl⟩
    subst p
    have hy' : ZFSet.mk y.out ∈ ZFSet.mk (⟨J,f⟩ : PSet.{u}) := (ZFSet.mk_out y).symm ▸ hy
    obtain ⟨i,hi⟩ := ZFSet.mk_mem_iff.mp hy'
    have he : ZFSet.mk (f i) = y := (ZFSet.sound hi).symm.trans (ZFSet.mk_out y)
    refine ⟨i,Prod.ext rfl ?_⟩
    exact (Name.check_mk _ _).symm.trans (congrArg (Name.check p₀) he)

theorem eqForce_check_sound {Q : Type u} [Preorder Q] (p₀ : Q)
    (hTop : ∀ p : Q, p≤p₀) (x : ZFSet.{u}) :
    ∀ (y : ZFSet.{u}) (p : Q), EqForce p (Name.check p₀ x) (Name.check p₀ y) → x=y := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    intro y p hp
    obtain ⟨hl,hr⟩ := (eqForce_iff _ _ _).mp hp
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have he := (check_entry_iff (p₀ := p₀) (p := p₀) x (Name.check p₀ z)).mpr
        ⟨rfl,z,hz,rfl⟩
      have hm := hl p₀ _ he p le_rfl (hTop p)
      obtain ⟨q,_,r,w,hw,_,hf⟩ := (memForce_iff _ _ _).mp hm p le_rfl
      obtain ⟨_,b,hb,rfl⟩ := (check_entry_iff _ _).mp hw
      exact (ih z hz b q hf).symm ▸ hb
    · intro hz
      have he := (check_entry_iff (p₀ := p₀) (p := p₀) y (Name.check p₀ z)).mpr
        ⟨rfl,z,hz,rfl⟩
      have hm := hr p₀ _ he p le_rfl (hTop p)
      obtain ⟨q,_,r,w,hw,_,hf⟩ := (revMemForce_iff _ _ _).mp hm p le_rfl
      obtain ⟨_,b,hb,rfl⟩ := (check_entry_iff _ _).mp hw
      exact (ih b hb z q hf) ▸ hb

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val

def WritesBit (p : ℙ) (a n i : T) (d : ZFSet.{u}) (b : T) : Prop :=
  tuple a.val n.val i.val d b.val∈code p

/-- Column objects are drawn from the literal admitted local ordinal α.
The row name records exactly condition-labelled checks for the true bit. -/
def rowName (top : ℙ) (a n i α : T) : Name ℙ :=
  let K := Shrink.{u} (↥α.val)
  let col (x : K) := ((equivShrink.{u} (↥α.val)).symm x).val
  Name.mk ⟨{s : ℙ × K // WritesBit C s.1 a n i (col s.2) (one C M)},
    fun s => s.val.1,fun s => RawName.check top (col s.val.2).out⟩

theorem rowName_entries {top p : ℙ} {a n i α : T} {x : Name ℙ} :
    (p,x) ∈ Name.entries (rowName C M top a n i α) ↔
      ∃ d∈α.val, WritesBit C p a n i d (one C M) ∧ x=Name.check top d := by
  constructor
  · rintro ⟨⟨⟨q,j⟩,hq⟩,h⟩
    let d := (equivShrink.{u} (↥α.val)).symm j
    have hp : q=p := congrArg Prod.fst h
    have he : Name.mk (RawName.check top d.val.out)=x := congrArg Prod.snd h
    exact ⟨d.val,d.property,hp ▸ hq,he.symm.trans
      ((Name.check_mk top d.val.out).symm.trans (congrArg (Name.check top) (ZFSet.mk_out d.val)))⟩
  · rintro ⟨d,hd,hw,rfl⟩
    let j := (equivShrink.{u} (↥α.val)) ⟨d,hd⟩
    have hcol : ((equivShrink.{u} (↥α.val)).symm j).val=d :=
      congrArg Subtype.val ((equivShrink.{u} (↥α.val)).symm_apply_apply ⟨d,hd⟩)
    have hp : WritesBit C p a n i ((equivShrink.{u} (↥α.val)).symm j).val (one C M) := hcol.symm ▸ hw
    refine ⟨⟨(p,j),hp⟩,Prod.ext rfl ?_⟩
    change Name.mk (RawName.check top ((equivShrink.{u} (↥α.val)).symm j).val.out)=_
    rw [hcol]
    exact (Name.check_mk _ _).symm.trans (congrArg (Name.check top) (ZFSet.mk_out d))

theorem rowName_val_iff {top : ℙ} {a n i α : T} {F : Set ℙ} (ht : top∈F) {d : ZFSet.{u}} :
    d∈Name.val F (rowName C M top a n i α) ↔
      d∈α.val ∧ ∃ p∈F, WritesBit C p a n i d (one C M) := by
  rw [Name.mem_val_iff]
  constructor
  · rintro ⟨p,hp,z,hz,hv⟩
    obtain ⟨e,he,hw,rfl⟩ := (rowName_entries C M).mp hz
    have hd := hv.symm.trans (Name.val_check ht _)
    exact ⟨hd.symm ▸ he,p,hp,hd.symm ▸ hw⟩
  · rintro ⟨hd,p,hp,hw⟩
    exact ⟨p,hp,Name.check top d,(rowName_entries C M).mpr ⟨d,hd,hw,rfl⟩,Name.val_check ht _⟩

theorem not_eqForce_of_opposite_writes {A W L R : T}
    (pool : ∀ q : T, q.val∈Q.val ↔ Condition C q A W L (bits C M) R)
    (top : ℙ) (hTop : ∀ p : ℙ, p≤top) {p : ℙ} {a n i j α : T}
    {d : ZFSet.{u}} (hd : d∈α.val)
    (hz : WritesBit C p a n i d (zero C M)) (ho : WritesBit C p a n j d (one C M)) :
    ¬ EqForce p (rowName C M top a n i α) (rowName C M top a n j α) := by
  intro he
  have hEntry := (rowName_entries C M (p:=p) (x:=Name.check top d)).mpr ⟨d,hd,ho,rfl⟩
  have hm := ((eqForce_iff _ _ _).mp he).2 p _ hEntry p le_rfl le_rfl
  obtain ⟨q,hqp,r,w,hw,hqr,hEq⟩ := (revMemForce_iff _ _ _).mp hm p le_rfl
  obtain ⟨e,_,hr,rfl⟩ := (rowName_entries C M).mp hw
  have hEd := eqForce_check_sound top hTop _ _ _ hEq
  subst e
  let q' : T := ⟨code q,C.transitive (code_mem q) Q.property⟩
  let d' : T := ⟨d,C.transitive hd α.property⟩
  have hq := (pool q').mp (code_mem q)
  have h₀ : tuple a.val n.val i.val d'.val (zero C M).val∈q'.val := hqp hz
  have h₁ : tuple a.val n.val i.val d'.val (one C M).val∈q'.val := hqr hr
  exact PriorEastonTransposition.zero_ne_one C M (hq.functional a n i d' _ _ h₀ h₁)

#print axioms rowName_entries
#print axioms not_eqForce_of_opposite_writes

end
end KYGroundModel.PriorEastonAtomicRows
