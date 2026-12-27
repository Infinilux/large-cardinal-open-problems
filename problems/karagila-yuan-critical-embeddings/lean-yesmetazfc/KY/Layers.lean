import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerLos

/-! Countable layers in the *object* model. The sequence of sets is internal.
The individual enumerations are not required to form a sequence. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

def Layers (ω : M.Domain) : Prop :=
  ∀ Y : M.Domain, ∃ L T, Fn0_d ω T L ∧
    (∀ y, M.mem y Y → ∃ i, M.mem i ω ∧ ∃ B, Rd_entry_d i B L ∧ M.mem y B) ∧
    ∀ i B, Rd_entry_d i B L → ∃ δ e, M.IsOrdinal δ ∧ Fn0_d δ B e ∧
      ∀ y, M.mem y B → ∃ j, M.mem j δ ∧ Rd_entry_d j y e

/-- Completeness restricted to the actual index set. -/
def ClosedAt (ω κ U : M.Domain) : Prop :=
  ∀ F, Fn0_d ω U F → ∃ r, M.mem r U ∧ ∀ x, M.mem x r ↔
    M.mem x κ ∧ Ed_all_d ω U F x

set_predicate Hit / hitCode (L R Y i x) in M :=
  ⟪∃ B, Rd_entry_d(i,B,L) ∧ ∃ y ∈ Y, y ∈ B ∧ Rd_entry_d(x,y,R)⟫

variable {ω κ U : M.Domain}
include Z

/-- The sequence of complements must itself be a set of the model. -/
theorem largeLayer (ul : FilterZF.Maximal_d (ℳ := M) κ U)
    (cc : ClosedAt ω κ U) (L R Y : M.Domain)
    (cover : ∀ x, M.mem x κ → ∃ i, M.mem i ω ∧ Hit L R Y i x) :
    ∃ i A, M.mem i ω ∧ M.mem A U ∧ ∀ x, M.mem x A → Hit L R Y i x := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have u := nu_filter_l Z ul
  apply Classical.byContradiction
  intro no
  obtainₛ (point) F, hf, graph := ⟪i ∈ ω ↦ B ∈ U |
    ∀ x, x ∈ B ↔ x ∈ κ ∧ ¬ Hit(L,R,Y,i,x)⟫ using I
  case value =>
    intro i hi
    obtainₛ A, ha := ⟪x ∈ κ | Hit(L,R,Y,i,x)⟫
    obtainₛ B, hb := ⟪x ∈ κ | ¬ Hit(L,R,Y,i,x)⟫
    have compl x : M.mem x B ↔ M.mem x κ ∧ ¬ M.mem x A := by
      rw [ha, hb]
      exact ⟨fun h => ⟨h.1, fun a => h.2 a.2⟩, fun h => ⟨h.1, fun a => h.2 ⟨h.1,a⟩⟩⟩
    rcases u.decides A B (fun x hx => ((ha x).mp hx).1) compl with h | h
    · exact (no ⟨i,A,hi,h,fun x hx => ((ha x).mp hx).2⟩).elim
    · exact ⟨B,h,hb,fun C hc => Z.1.eq_of_same_members B C fun x => (hb x).trans (hc x).symm⟩
  obtain ⟨r,hr,inter⟩ := cc F (fn0_of_function_l (ZF.modelsKP Z) hf)
  obtain ⟨x,hx⟩ := u.proper r hr
  obtain ⟨hxκ,all⟩ := (inter x).mp hx
  obtain ⟨i,hi,hit⟩ := cover x hxκ
  obtain ⟨B,hB,hg⟩ := hf.2.2 i hi
  exact ((((graph i B).mp hg).2 x).mp (all i hi B hB hg)).2 hit

set_predicate First / firstCode (R Y δ e x y) in M :=
  ⟪y ∈ Y ∧ Rd_entry_d(x,y,R) ∧ ∃ i ∈ δ, Rd_entry_d(i,y,e) ∧
    ∀ j ∈ δ, ∀ z ∈ Y, Rd_entry_d(j,z,e) → Rd_entry_d(x,z,R) → (i = j ∨ i ∈ j)⟫

/-- Uniformize a relation on a large domain using one ordinal enumeration. -/
theorem pick (ul : FilterZF.Maximal_d (ℳ := M) κ U)
    (cc : ClosedAt ω κ U) (lay : Layers ω) (R Y : M.Domain)
    (total : ∀ x, M.mem x κ → ∃ y, M.mem y Y ∧ Rd_entry_d x y R) :
    ∃ A f, M.mem A U ∧ Fn0_d A Y f ∧ ∀ x y, Rd_entry_d x y f → Rd_entry_d x y R := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨L,T,hL,covers,enum⟩ := lay Y
  obtain ⟨i,A,hi,ha,good⟩ := largeLayer Z ul cc L R Y (by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := total x hx
    obtain ⟨i,hi,B,hB,hyb⟩ := covers y hy
    exact ⟨i,hi,B,hB,y,hy,hyb,hxy⟩)
  obtain ⟨B,hbt,hb⟩ := hL.2.1 i hi
  obtain ⟨δ,e,ord,he,surj⟩ := enum i B hb
  obtainₛ (point) f, hf, graph := ⟪x ∈ A ↦ y ∈ Y | First(R,Y,δ,e,x,y)⟫ using I
  case value =>
    intro x hx
    obtain ⟨B',hb',y,hy,hyb,hxy⟩ := good x hx
    have eq := hL.2.2 i hi B hbt B' (hL.bound_l hb').2 hb hb'
    obtain ⟨t,ht,ty⟩ := surj y (eq.symm ▸ hyb)
    obtainₛ S, hs := ⟪j ∈ δ | ∃ z ∈ Y, Rd_entry_d(j,z,e) ∧ Rd_entry_d(x,z,R)⟫
    obtain ⟨j,hj,least⟩ := ord.wellOrder.least S (fun k hk => ((hs k).mp hk).1)
      ⟨t,(hs t).mpr ⟨ht,y,hy,ty,hxy⟩⟩
    obtain ⟨jd,z,hz,jz,xz⟩ := (hs j).mp hj
    have min k hk w hw kw xw : j = k ∨ M.mem j k :=
      (least k ((hs k).mpr ⟨hk,w,hw,kw,xw⟩)).imp_left (Z.1.eq_of_same_members j k)
    refine ⟨z,hz,⟨hz,xz,j,jd,jz,fun a b c d f g => least a ((hs a).mpr ⟨b,c,d,f,g⟩)⟩,?_⟩
    rintro w ⟨hw,xw,k,kd,kw,min'⟩
    have jk : j = k := by
      rcases min k kd w hw kw xw with h | h
      · exact h
      rcases min' j jd z hz jz xz with g | g
      · exact (Z.1.eq_of_same_members k j g).symm
      exact (ord.wellOrder.linear.irrefl j jd ((ord.mem jd).transitive k g j h)).elim
    subst k
    exact he.2.2 j jd z (he.bound_l jz).2 w (he.bound_l kw).2 jz kw
  exact ⟨A,f,ha,fn0_of_function_l (ZF.modelsKP Z) hf,fun x y h => ((graph x y).mp h).2.2.1⟩
end KY
