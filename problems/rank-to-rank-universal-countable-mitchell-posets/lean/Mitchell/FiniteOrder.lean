import Mitchell.FiniteGraph
import Mitchell.Trees

/-! # The exact Mitchell order on ordinary finite-support extenders -/
namespace Mitchell
open V
universe u v

noncomputable def pairSquare (D : V.{u}) : V.{u} :=
  collect (fun p : idx D × idx D => op (item D p.1) (item D p.2))

theorem pairSquare_mem {D p : V.{u}} :
    p ∈ᵥ pairSquare D ↔ ∃ a, a ∈ᵥ D ∧ ∃ b, b ∈ᵥ D ∧ op a b = p := by
  rw [pairSquare,mem_collect]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨_,item_mem _ _,_,item_mem _ _,rfl⟩
  · rintro ⟨a,⟨i,rfl⟩,b,⟨k,rfl⟩,rfl⟩
    exact ⟨(i,k),rfl⟩

def PairSquareSpec (D T : V.{u}) : Prop :=
  (∀ p, p ∈ᵥ T → ∃ a, a ∈ᵥ D ∧ ∃ b, b ∈ᵥ D ∧ op a b = p) ∧
  (∀ a, a ∈ᵥ D → ∀ b, b ∈ᵥ D → op a b ∈ᵥ T)

theorem bd_pairSquareSpec : Binary.{u} PairSquareSpec := by
  intro _ _ _ hD hT
  unfold PairSquareSpec
  apply BD.and
  · apply BD.all hT
    apply BD.some hD.old
    apply BD.some hD.old.old
    exact bd_op Var.new.old .new Var.new.old.old
  apply BD.all hD
  apply BD.all hD.old
  exact bd_edge Var.new.old .new hT.old.old

theorem pairSquare_spec (D : V.{u}) : PairSquareSpec D (pairSquare D) :=
  ⟨fun _ => pairSquare_mem.mp,fun a ha b hb => pairSquare_mem.mpr ⟨a,ha,b,hb,rfl⟩⟩

theorem pairSquare_target {j : V.{u} → V.{u}} {M} (hj : IsElementary j M)
    (hm : ClassTrans M) {D : V.{u}} (hD : M D) : M (pairSquare D) := by
  let w : Env 1 := push D Fin.elim0
  obtain ⟨T,hT,h⟩ := BD.target_exists hj hm
    (R := fun z v => PairSquareSpec (v 0) z) (bd_pairSquareSpec Var.new.old .new)
    (fun v => ⟨pairSquare (v 0),pairSquare_spec _⟩) w
    (by intro i; cases i using Fin.cases; exact hD; rename_i i; exact Fin.elim0 i)
  have e : T = pairSquare D := V.ext fun p => ⟨fun hp => pairSquare_mem.mpr (h.1 _ hp),
    fun hp => let ⟨a,ha,b,hb,e⟩ := pairSquare_mem.mp hp; e ▸ h.2 a ha b hb⟩
  exact e ▸ hT

def TestRead (E D L p : V.{u}) :=
  ∃ a, a ∈ᵥ D ∧ ∃ x, x ∈ᵥ D ∧ ∃ y, y ∈ᵥ D ∧
    ImageRead E D L x y ∧ a ∈ᵥ y ∧ op a x = p

theorem bd_testRead : Quaternary.{u} TestRead := by
  intro _ _ _ _ _ hE hD hL hp
  unfold TestRead
  apply BD.some hD
  apply BD.some hD.old
  apply BD.some hD.old.old
  apply BD.and (bd_imageRead hE.old.old.old hD.old.old.old hL.old.old.old Var.new.old .new)
  exact (BD.mem Var.new.old.old .new).and (bd_op Var.new.old.old Var.new.old hp.old.old.old)

namespace Ladder
variable (A : Ladder.{u}) {j f g : A.Carrier → A.Carrier}

theorem testRead_iff (hj : Start j) (hf : Good f) {p : V.{u}} :
    TestRead (A.finiteCode hf) A.D A.height p ↔ p ∈ᵥ derived A.height (J hf) := by
  constructor
  · rintro ⟨a,ha,x,hx,y,hy,he,hy',rfl⟩
    rw [(A.imageRead_iff hj hf hx).mp he] at hy'
    exact mem_derived.mpr ⟨a,x,ha,hx,hy',rfl⟩
  · intro hp
    obtain ⟨a,x,ha,hx,he,rfl⟩ := mem_derived.mp hp
    exact ⟨a,ha,x,hx,J hf x,A.J_mem_D hf hx,(A.imageRead_iff hj hf hx).mpr rfl,he,rfl⟩

/-- Recovery is internal in any other constructed ultrapower target.
The bounded formula certifies the original rank-map values using
ground enumerations and finite-support measures only. -/
theorem derived_in_target (hj : Start j) (hf : Good f) (hg : Good g)
    (he : Ult hg (A.finiteCode hf)) : Ult hg (derived A.height (J hf)) := by
  have hD : Ult hg A.D := by
    rw [← A.J_height hg]
    exact (elementary_J hg).1 _
  have hL : Ult hg A.height := by
    rw [← A.ordinal_fixed hg A.bridge_height_ordinal]
    exact (elementary_J hg).1 _
  have hSquare := pairSquare_target (elementary_J hg) (transitive hg) hD
  let w : Env 4 := push (pairSquare A.D) (push (A.finiteCode hf) (push A.D (push A.height Fin.elim0)))
  have hw : ∀ i, Ult hg (w i) := by
    intro i
    cases i using Fin.cases
    · exact hSquare
    rename_i i
    cases i using Fin.cases
    · exact he
    rename_i i
    cases i using Fin.cases
    · exact hD
    rename_i i
    cases i using Fin.cases
    · exact hL
    rename_i i
    exact Fin.elim0 i
  obtain ⟨T,hT,hs,ht⟩ := BD.target_separate (elementary_J hg) (transitive hg)
    (P := fun v p => TestRead (v 1) (v 2) (v 3) p)
    (bd_testRead Var.new.old.old Var.new.old.old.old Var.new.old.old.old.old .new) w hw
  have e : T = derived A.height (J hf) := by
    apply V.ext
    intro p
    constructor
    · intro hp
      exact (A.testRead_iff hj hf).mp ((ht _ (hs _ hp)).mp hp)
    · intro hp
      obtain ⟨a,x,ha,hx,_,e⟩ := mem_derived.mp hp
      exact (ht _ (pairSquare_mem.mpr ⟨a,ha,x,hx,e⟩)).mpr ((A.testRead_iff hj hf).mpr hp)
  exact e ▸ hT

/-- Exact representation bridge: membership in the transitive ultrapower
target agrees for the bounded rank-test and genuine finite-support codes. -/
theorem finiteCode_in_target_iff (hj : Start j) (hf : Good f) (hg : Good g) :
    Ult hg (A.finiteCode hf) ↔ Ult hg (derived A.height (J hf)) :=
  ⟨A.derived_in_target hj hf hg,A.finiteCode_in_target hf hg⟩

end Ladder

namespace I2
variable {j : V.{u} → V.{u}} {M} {κ lam : V.{u}}
  {P : Type v} {r : P → P → Prop} {c : P → Nat}

/-- Both directions, including every forbidden comparison, now concern
the ordinary finite-support extender of the realizing embedding. -/
theorem finite_exact_order (H : I2 j M κ lam) (hc : Function.Injective c) (hr : Strict r)
    (s t : P) :
    (H.realize c r t).target (H.ladder.finiteCode (H.realize c r s).good) ↔ r s t :=
  (H.ladder.finiteCode_in_target_iff H.start (H.realize c r s).good
    (H.realize c r t).good).trans (H.exact_order hc hr s t)

end I2

/-- The finite-support realization of every countable strict partial
order, over one ambient universe and one common rank-to-rank height. -/
theorem finite_rank_to_rank_universal {j : V.{u} → V.{u}} {M} {κ lam : V.{u}}
    {P : Type v} {r : P → P → Prop} (H : I2 j M κ lam)
    (hc : AtMostCountable P) (hr : Strict r) :
    ∃ (F : P → RankExtender lam) (C : P → V.{u}),
      (∀ s, C s = (F s).A.finiteCode (F s).good) ∧
      Function.Injective C ∧ Function.Injective (fun s => (F s).crit) ∧
      ∀ s t, (F t).target (C s) ↔ r s t := by
  obtain ⟨c,hc⟩ := hc
  exact ⟨H.realize c r,fun s => H.ladder.finiteCode (H.realize c r s).good,
    fun _ => rfl,H.finite_distinct hc hr,H.crit_inj hc r,H.finite_exact_order hc hr⟩

def FiniteInduced (lam : V.{u}) {P : Type v} (r : P → P → Prop) : Prop :=
    ∃ (F : P → RankExtender lam) (C : P → V.{u}),
      (∀ s, C s = (F s).A.finiteCode (F s).good) ∧
      Function.Injective C ∧ Function.Injective (fun s => (F s).crit) ∧
      ∀ s t, (F t).target (C s) ↔ r s t

theorem finite_question_5_1 {lam : V.{u}} (E₀ : RankExtender lam) :
    FiniteInduced lam ProperPrefix ∧ FiniteInduced lam (fun s t => ProperPrefix t s) :=
  ⟨finite_rank_to_rank_universal E₀.rankToRank ⟨bits,bits_injective⟩ prefix_strict,
    finite_rank_to_rank_universal E₀.rankToRank ⟨bits,bits_injective⟩ prefix_strict.dual⟩

theorem finite_question_5_2 {lam : V.{u}} (E₀ : RankExtender lam)
    (r : Nat → Nat → Prop) (hr : Strict r) :
    FiniteInduced lam r ∧ FiniteInduced lam (fun s t => r t s) :=
  ⟨finite_rank_to_rank_universal E₀.rankToRank ⟨id,fun _ _ h => h⟩ hr,
    finite_rank_to_rank_universal E₀.rankToRank ⟨id,fun _ _ h => h⟩ hr.dual⟩

end Mitchell

#print axioms Mitchell.Ladder.finiteCode_in_target_iff
#print axioms Mitchell.I2.finite_exact_order
#print axioms Mitchell.finite_rank_to_rank_universal
#print axioms Mitchell.finite_question_5_1
#print axioms Mitchell.finite_question_5_2
