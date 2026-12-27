import KY.EastonBasis
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerInaccessible
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! Actual stages. Inaccessibility is computed inside the ground
model. A witness to non-Mahloness is a club disjoint from the set
of inaccessible points, not just a bound on those points. -/
namespace KY.Product
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel Guarded
universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {ω κ U : M.Domain}
open LargeCardinal
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))


set_predicate Club / clubCode (a S) in M :=
  ⟪(∀ i ∈ S, i ∈ a) ∧ Cof(a,S) ∧ ∀ j ∈ a,
    Formula.satisfies_isLimitOrdinal_iff(j) →
    (∀ i ∈ j, ∃ k ∈ S, k ∈ j ∧ i ∈ k) → j ∈ S⟫

set_predicate NonMahlo / nonMahloCode (T a) in M :=
  ⟪∃ S, Club(a,S) ∧ ∀ i ∈ S, ¬ i ∈ T⟫

def Inaccessibles (C : M.Models ZFC) (ω κ T : M.Domain) : Prop :=
  ∀ a, M.mem a T ↔ M.mem a κ ∧ M.mem ω a ∧ M.IsRegularCardinal I a ∧
    M.IsStrongLimitCardinal I a

def Stages (T A : M.Domain) : Prop :=
  ∀ a, M.mem a A ↔ M.mem a T ∧ NonMahlo T a

def Cuts (C : M.Models ZFC) (κ D : M.Domain) : Prop :=
  ∀ d, M.mem d D ↔ M.mem d κ ∧ M.IsRegularCardinal I d ∨ d = κ

theorem ordinalNotSelf {a : M.Domain} (o : M.IsOrdinal a) : ¬ M.mem a a :=
  fun h => o.wellOrder.linear.irrefl a h h

include C
theorem stages {T : M.Domain} (ok : M.IsOrdinal κ) (h : Inaccessibles C ω κ T)
    (cof : Cof κ T) : ∃ A, Stages T A ∧ Cof κ A := by
  obtainₛ A,read := ⟪a ∈ T | NonMahlo(T,a)⟫
  refine ⟨A,read,fun β hb => ?_⟩
  obtainₛ B,hB := ⟪a ∈ T | β ∈ a⟫
  obtain ⟨b,bt,bb⟩ := cof β hb
  obtain ⟨a,ha,min⟩ := ok.wellOrder.least B
    (fun x hx => ((h _).mp ((hB _).mp hx).1).1) ⟨b,(hB b).mpr ⟨bt,bb⟩⟩
  obtain ⟨at',ba⟩ := (hB a).mp ha
  obtain ⟨ak,_,reg,_⟩ := (h a).mp at'
  have lim := reg.isLimitOrdinal
  obtainₛ S,hS := ⟪i ∈ a | β ∈ i⟫
  refine ⟨a,(read a).mpr ⟨at',S,⟨fun i hi => ((hS i).mp hi).1,?_,?_⟩,?_⟩,ba⟩
  · intro i hi
    obtain ⟨m,hm,im,bm⟩ := Easton.maxBound Z lim.1 hi ba
    obtain ⟨j,hj,mj⟩ := lim.2.2 m hm
    have lt {v} (hv : M.mem v a) (sub : M.MemberSubset v m) : M.mem v j := by
      rcases lim.1.compare_eq_l C.1 hv hm with e | e | e
      · exact e ▸ mj
      · exact (lim.1.mem hj).transitive m mj v e
      · exact (ordinalNotSelf (lim.1.mem hm) (sub _ e)).elim
    exact ⟨j,(hS _).mpr ⟨hj,lt ba bm⟩,lt hi im⟩
  · intro j hj lj many
    obtain ⟨i,hi⟩ := lj.2.1
    obtain ⟨k,hk,kj,_⟩ := many i hi
    exact (hS _).mpr ⟨hj,(lim.1.mem hj).transitive k kj β ((hS _).mp hk).2⟩
  · intro i hi it
    obtain ⟨ia,bi⟩ := (hS i).mp hi
    rcases min i ((hB i).mpr ⟨it,bi⟩) with e | e
    · exact ordinalNotSelf lim.1 ((C.1.eq_of_same_members a i e).symm ▸ ia)
    · exact ordinalNotSelf lim.1 (lim.1.transitive i ia a e)

theorem cuts (κ : M.Domain) : ∃ D, Cuts C κ D := by
  let J := I
  obtainₛ R,hR := ⟪d ∈ κ | Formula.satisfies_isRegularCardinal_iff(d)⟫ using J
  obtainₛ D,hD := ⟪R ∪ {κ}⟫
  exact ⟨D,fun d => (hD d).trans (or_congr (hR d) Iff.rfl)⟩

theorem widthUnique {a w v : M.Domain} (h : M.IsHartogsNumber I w a)
    (k : M.IsHartogsNumber I v a) : w = v := by
  apply C.1.eq_of_same_members
  intro i
  exact ⟨fun hi => (k.2 i (h.1.mem hi)).mpr ((h.2 i (h.1.mem hi)).mp hi),
    fun hi => (h.2 i (k.1.mem hi)).mpr ((k.2 i (k.1.mem hi)).mp hi)⟩

theorem widthBelow {T a w : M.Domain} (h : Inaccessibles C ω κ T)
    (ok : M.IsOrdinal κ) (cof : Cof κ T) (ak : M.mem a κ) (hw : M.IsHartogsNumber I w a) :
    M.mem w κ := by
  obtain ⟨b,bt,ab⟩ := cof a ak
  obtain ⟨bk,_,reg,_⟩ := (h b).mp bt
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) hw.1 (ok.mem bk) with e | e | e
  · exact e ▸ bk
  · exact ok.transitive b bk w e
  · exact (ZF.cardinal_not_le_member_l I Z reg.isCardinal ab
      ((hw.2 b (ok.mem bk)).mp e)).elim

theorem widths {T A : M.Domain} (hwω : M.IsOmega ω) (h : Inaccessibles C ω κ T) (ok : M.IsOrdinal κ)
    (cof : Cof κ T) (st : Stages T A) :
    ∃ (f : M.Domain → M.Domain) (W : M.Domain), (∀ a w, Entry_d M a w W ↔ M.mem a A ∧ w = f a) ∧
      ∀ a, M.mem a A → M.IsHartogsNumber I (f a) a ∧ M.mem (f a) κ ∧
        M.IsRegularCardinal I (f a) := by
  obtain ⟨f,ht⟩ := Classical.axiomOfChoice (ZF.exists_hartogsNumber Z I)
  let J := I
  obtainₛ W,hW,rel := ⟪a, w ∈ κ | a ∈ A ∧ Hartogs_d(w,a)⟫ using J
  have atT a ha := (h a).mp (((st a).mp ha).1)
  have below a ha := widthBelow C h ok cof (atT a ha).1 (ht a)
  refine ⟨f,W,?_,fun a ha => ⟨ht a,below a ha,?_⟩⟩
  · intro a w
    refine (rel a w).trans ⟨fun ⟨_,_,ha,hw⟩ => ⟨ha,widthUnique C hw (ht a)⟩,?_⟩
    rintro ⟨ha,rfl⟩
    exact ⟨(atT a ha).1,below a ha,ha,ht a⟩
  · obtain ⟨_,wa,reg,_⟩ := atT a ha
    apply ZFC.hartogs_regular_l I C hwω _ (ht a)
    exact ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive _ wa)⟩
end KY.Product
