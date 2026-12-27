import KY.Fresh
import KY.Target

/-! Construct the hypotheses of Lemma 2. Neither absence of choice nor
eventual agreement is a field of the realization data. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ A X V C : M.Domain} {Z : M.Models ZF}
namespace Action
variable (s : Action M ω κ A) (c : s.Cohen Z V C)
include c

theorem columnSelects {n} (hn : M.mem n ω) (p) :
    Selects A V C n (s.val (s.act p (c.base n))) := by
  intro a ha B _ ab
  obtain ⟨b,bv,nb⟩ := (c.blocks a B ab).2.1 n hn
  obtain ⟨valid,entry⟩ := (c.column n hn p).2 a ha
  exact ⟨b,bv,nb,_,((c.column n hn p).1.bound_l entry).2,entry,
    (c.rows a B n b ab nb _).mpr ⟨_,valid,rfl⟩⟩

theorem tailColumns (ord : M.IsOrdinal κ) (sub : M.MemberSubset A κ)
    {n} (hn : M.mem n ω) (p q) :
    ∃ γ, M.mem γ κ ∧ Tail A V γ (s.val (s.act p (c.base n))) (s.val (s.act q (c.base n))) := by
  obtain ⟨α,ak,bp⟩ := s.bounded p
  obtain ⟨β,bk,bq⟩ := s.bounded q
  have upper : ∃ γ, M.mem γ κ ∧ (γ = α ∨ M.mem α γ) ∧ (γ = β ∨ M.mem β γ) := by
    rcases ord.compare_eq_l Z.1 ak bk with h | h | h
    · exact ⟨α,ak,.inl rfl,.inl h⟩
    · exact ⟨β,bk,.inr h,.inl rfl⟩
    · exact ⟨α,ak,.inl rfl,.inr h⟩
  obtain ⟨γ,gk,ag,bg⟩ := upper
  refine ⟨γ,gk,?_⟩
  intro a ha ga x xv ax
  have lt {δ} (h : γ = δ ∨ M.mem δ γ) : M.mem δ a :=
    h.elim (fun h => h ▸ ga) ((ord.mem (sub a ha)).transitive γ ga δ)
  have ep := ((c.column n hn p).2 a ha).2
  have eq := ((c.column n hn q).2 a ha).2
  rw [bp a ha (lt ag)] at ep
  rw [bq a ha (lt bg)] at eq
  have fn := (c.column n hn p).1
  exact (fn.2.2 a ha _ (fn.bound_l ep).2 x xv ep ax) ▸ eq

theorem makeData (r : s.Interpretation) (ground : r.ground (s.Orbit c.base))
    (lim : M.IsLimitOrdinal κ) (sub : M.MemberSubset A κ) (cof : Cof κ A)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) κ V) (power : M.IsPowerSetOf X V) :
    ∃ O, OrbitData ω κ X V A C O := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have av a ha := ZF.v_ordinal_subset_l I Z rank a (sub a ha)
  have low {f} (hf : Fn0_d A V f) : M.mem f X := by
    apply (power f).mpr
    intro p hp
    obtain ⟨a,ha,b,hb,pair⟩ := hf.1 p hp
    exact ZF.v_kpair_mem_l Z lim rank (av a ha) hb pair
  obtain ⟨O,read⟩ := s.orbitSequence r ground
  refine ⟨O,sub,cof,(power V).mpr (fun _ h => h),(power A).mpr av,low c.family,c.family,
    (fun w _ => s.noChoice c w),?_,?_,?_⟩
  · intro n hn
    exact ⟨_,(read n hn _).mpr ⟨s.one,rfl⟩⟩
  · intro n hn f ofn
    obtain ⟨p,rfl⟩ := (read n hn f).mp ofn
    exact ⟨low (c.column n hn p).1,(c.column n hn p).1,s.columnSelects c hn p⟩
  · intro n hn f g ofn ogn
    obtain ⟨p,rfl⟩ := (read n hn f).mp ofn
    obtain ⟨q,rfl⟩ := (read n hn g).mp ogn
    exact s.tailColumns c lim.1 sub hn p q
end Action
end KY
