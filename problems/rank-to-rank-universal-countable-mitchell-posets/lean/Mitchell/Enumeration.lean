import Mitchell.Answer

/-! # Small enumerations below a critical point

No cardinal-arithmetic hypothesis is needed. Try to choose a fresh
member at each ordinal stage. A failure to enumerate everything would
give an injection of the critical point into a pointwise fixed set.
-/
namespace Mitchell
open V
universe u

def OneToOne (K B G : V.{u}) := ∀ x, x ∈ᵥ K → ∀ y, y ∈ᵥ K →
  ∀ t, t ∈ᵥ B → op x t ∈ᵥ G → op y t ∈ᵥ G → x = y

theorem bd_oneToOne : Ternary.{u} OneToOne := by
  intro _ _ _ _ hk hb hg
  unfold OneToOne
  apply BD.all hk
  apply BD.all hk.old
  apply BD.all hb.old.old
  apply BD.imp (bd_edge Var.new.old.old .new hg.old.old.old)
  apply BD.imp (bd_edge Var.new.old .new hg.old.old.old)
  exact BD.eq Var.new.old.old Var.new.old

theorem bd_hit : Ternary.{u} (fun K t G => ∃ x, x ∈ᵥ K ∧ op x t ∈ᵥ G) := by
  intro _ _ _ _ hk ht hg
  apply BD.some hk
  exact bd_edge .new ht.old hg.old

theorem no_injection {j : V.{u} → V.{u}} {M : V.{u} → Prop}
    (hj : IsElementary j M) (hm : ClassTrans M) {κ B : V.{u}} (hκ : κ ∈ᵥ j κ)
    (hfix : ∀ x, x ∈ᵥ κ → j x = x) (hb : j B = B) (hb' : ∀ x, x ∈ᵥ B → j x = x)
    (F : V.{u} → V.{u}) (hF : ∀ x, x ∈ᵥ κ → F x ∈ᵥ B)
    (hinj : ∀ x y, x ∈ᵥ κ → y ∈ᵥ κ → F x = F y → x = y) : False := by
  let G := collect (fun i : idx κ => op (item κ i) (F (item κ i)))
  have graph {x y} : op x y ∈ᵥ G ↔ x ∈ᵥ κ ∧ F x = y := by
    constructor
    · intro e
      obtain ⟨i,hi⟩ := mem_collect.mp e
      obtain ⟨rfl,rfl⟩ := op_inj hi
      exact ⟨item_mem _ _,rfl⟩
    · rintro ⟨⟨i,rfl⟩,rfl⟩
      exact mem_collect.mpr ⟨i,rfl⟩
  have ht : Dead.Starts κ G B := fun x hx => ⟨_, hF x hx, graph.mpr ⟨hx,rfl⟩⟩
  have hi : OneToOne κ B G := fun x hx y hy _ _ he he' =>
    hinj x y hx hy ((graph.mp he).2.trans (graph.mp he').2.symm)
  obtain ⟨t, htb, e⟩ := (Dead.bd_starts.move hj hm _ _ _).mpr ht κ hκ
  have hft := hb' t (hb ▸ htb)
  have hh := bd_hit.move hj hm κ t G
  rw [hft] at hh
  obtain ⟨x,hx,he⟩ := hh.mp ⟨κ,hκ,e⟩
  have e' := (hj.mem hm _ _).mpr he
  rw [hj.op hm, hfix x hx, hft] at e'
  have hx' := (hj.mem hm _ _).mpr hx
  rw [hfix x hx] at hx'
  have ex := (bd_oneToOne.move hj hm _ _ _).mpr hi x hx' κ hκ t htb e' e
  exact V.irr _ (ex ▸ hx : κ ∈ᵥ κ)

noncomputable def fresh (B : V.{u}) : V.{u} → V.{u} :=
  V.wf.fix (C := fun _ => V.{u}) (fun x recu =>
    Classical.epsilon (fun y => y ∈ᵥ B ∧ ∀ z (hz : z ∈ᵥ x), recu z hz ≠ y))

theorem fresh_spec (B x : V.{u}) (h : ∃ y, y ∈ᵥ B ∧ ∀ z, z ∈ᵥ x → fresh B z ≠ y) :
    fresh B x ∈ᵥ B ∧ ∀ z, z ∈ᵥ x → fresh B z ≠ fresh B x := by
  let P := fun y => y ∈ᵥ B ∧ ∀ z, z ∈ᵥ x → fresh B z ≠ y
  have e : fresh B x = Classical.epsilon P := by
    conv => lhs; unfold fresh; rw [WellFounded.fix_eq]
    rfl
  rw [e]
  exact Classical.epsilon_spec h

theorem enumerates {j : V.{u} → V.{u}} {M : V.{u} → Prop}
    (hj : IsElementary j M) (hm : ClassTrans M) {κ B : V.{u}} (ho : Ordinal κ)
    (hκ : κ ∈ᵥ j κ) (hfix : ∀ x, x ∈ᵥ κ → j x = x)
    (hb : j B = B) (hb' : ∀ x, x ∈ᵥ B → j x = x) :
    ∀ y, y ∈ᵥ B → ∃ x, x ∈ᵥ κ ∧ fresh B x = y := by
  intro y hy
  apply Classical.byContradiction
  intro hn
  have e (x) (hx : x ∈ᵥ κ) :=
    fresh_spec B x ⟨y, hy, fun z hz he => hn ⟨z, ho.trans _ hx _ hz, he⟩⟩
  apply no_injection hj hm hκ hfix hb hb' (fresh B) (fun _ hx => (e _ hx).1)
  intro x z hx hz eq
  rcases ho.linear x z hx hz with h|h|h
  · exact False.elim ((e _ hz).2 x h eq)
  · exact h
  · exact False.elim ((e _ hx).2 z h eq.symm)

namespace Ladder
variable (A : Ladder.{u}) {j : A.Carrier → A.Carrier}

/-- Each level has a rank-coded partial enumeration by a bounded
ordinal. Values outside the enumeration graph are immaterial. -/
theorem enumeration (hj : Start j) (n : Nat) :
    ∃ K F : A.Carrier, Ordinal (A.inc K) ∧ ∀ x, x ∈ᵣ L[n] →
      ∃ i, i ∈ᵣ K ∧ F •ᵣ i = x := by
  let k := A.κ (n+1)
  have ho : Ordinal k := (A.limit (n+1)).toOrdinal
  have hk : k ∈ᵥ A.D := A.level_sub (n+2) _ ((A.limit _).self_sub _ (A.next (n+1)))
  let K := A.down k hk
  have eK : A.inc K = k := A.inc_down _ _
  let hp := hj.power (n+1)
  have he := elementary_J hp
  have ht : ClassTrans (Ult hp) := transitive hp
  have shift : J hp (A.level (n+1)) = A.level (n+2) := by
    rw [← A.inc_level (n+1), A.J_inc, hj.powerShift (Nat.le_refl _), A.inc_level]
  have hk' : k ∈ᵥ J hp k := by
    rw [he.rank_ordinal ht ho (A.limit (n+2)).toOrdinal shift]
    exact A.next (n+1)
  have fix (x) (hx : x ∈ᵥ A.level (n+1)) : J hp x = x := by
    obtain ⟨a,rfl⟩ := A.exists_inc (A.level_sub _ _ hx)
    have ha : a ∈ᵣ L[n+1] := by
      change A.inc a ∈ᵥ A.inc L[n+1]
      rwa [A.inc_level]
    rw [A.J_inc, hj.powerFix _ a ha]
  have hB : A.level n ∈ᵥ A.level (n+1) := stage_lt (A.next n)
  have enum := enumerates he ht ho hk' (fun x hx => fix x (ho.self_sub _ hx))
    (fix _ hB) (fun x hx => fix x (A.level_trans _ _ hB x hx))
  obtain ⟨m, hm⟩ := Rank.covers K
  obtain ⟨F, _, hF⟩ := Rank.subsets (max m n) (fun z : A.Carrier =>
    ∃ i x, i ∈ᵣ K ∧ x ∈ᵣ L[n] ∧ fresh (A.level n) (A.inc i) = A.inc x ∧ z = ⟪i,x⟫)
    (by
      rintro _ ⟨i,x,hi,hx,_,rfl⟩
      exact Rank.closed (grow (Nat.le_max_left ..) (Rank.trans hm hi))
        (grow (Nat.le_max_right ..) hx))
  refine ⟨K,F,by rwa [eK],fun x hx => ?_⟩
  have hx' : A.inc x ∈ᵥ A.level n := by rw [← A.inc_level]; exact hx
  obtain ⟨i, hi, he'⟩ := enum _ hx'
  obtain ⟨a,rfl⟩ := A.exists_inc (A.trans _ hk _ hi)
  have ha : a ∈ᵣ K := by change A.inc a ∈ᵥ A.inc K; rwa [eK]
  refine ⟨a, ha, Rank.eval_of_graph fun w => ?_⟩
  rw [hF]
  constructor
  · rintro ⟨b,y,_,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj h
    exact A.inc_inj (e.symm.trans he')
  · rintro rfl
    exact ⟨a,_,ha,hx,he',rfl⟩

end Ladder
end Mitchell
