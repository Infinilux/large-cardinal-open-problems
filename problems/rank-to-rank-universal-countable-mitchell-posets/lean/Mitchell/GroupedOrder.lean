import Mitchell.FiniteOrder

/-! # The canonical indexed family of ultrafilters and its flat code -/
namespace Mitchell
open V
universe u v

noncomputable def fibre (E D a : V.{u}) : V.{u} :=
  subset D (fun i => op a (item D i) ∈ᵥ E)

theorem fibre_mem {E D a S : V.{u}} :
    S ∈ᵥ fibre E D a ↔ S ∈ᵥ D ∧ op a S ∈ᵥ E := by
  rw [fibre,subset,mem_collect]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨item_mem _ _,i.property⟩
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨⟨i,h⟩,rfl⟩

def GroupSpec (E D a U : V.{u}) :=
  Sub U D ∧ (∃ S, S ∈ᵥ D ∧ op a S ∈ᵥ E) ∧
  ∀ S, S ∈ᵥ D → (S ∈ᵥ U ↔ op a S ∈ᵥ E)

theorem bd_groupSpec : Quaternary.{u} GroupSpec := by
  intro _ _ _ _ _ hE hD ha hU
  unfold GroupSpec
  apply BD.and (bd_sub hU hD)
  apply BD.and
  · apply BD.some hD
    exact bd_edge ha.old .new hE.old
  apply BD.all hD
  exact (BD.mem .new hU.old).iff (bd_edge ha.old .new hE.old)

theorem groupSpec_eq {E D a U : V.{u}} (h : GroupSpec E D a U) : U = fibre E D a :=
  V.ext (fun _ => ⟨fun hS => fibre_mem.mpr ⟨h.1 _ hS,(h.2.2 _ (h.1 _ hS)).mp hS⟩,
    fun hS => (h.2.2 _ (fibre_mem.mp hS).1).mpr (fibre_mem.mp hS).2⟩)

def GroupRead (E D p : V.{u}) :=
  ∃ a, a ∈ᵥ D ∧ ∃ U, U ∈ᵥ D ∧ GroupSpec E D a U ∧ op a U = p

theorem bd_groupRead : Ternary.{u} GroupRead := by
  intro _ _ _ _ hE hD hp
  unfold GroupRead
  apply BD.some hD
  apply BD.some hD.old
  exact (bd_groupSpec hE.old.old hD.old.old Var.new.old .new).and
    (bd_op Var.new.old .new hp.old.old)

noncomputable def grouped (E D : V.{u}) : V.{u} :=
  subset (pairSquare D) (fun i => GroupRead E D (item (pairSquare D) i))

theorem grouped_mem {E D p : V.{u}} :
    p ∈ᵥ grouped E D ↔ GroupRead E D p := by
  rw [grouped,subset,mem_collect]
  constructor
  · rintro ⟨i,rfl⟩
    exact i.property
  · intro h
    obtain ⟨a,ha,U,hU,hspec,e⟩ := h
    obtain ⟨i,hi⟩ := pairSquare_mem.mpr ⟨a,ha,U,hU,e⟩
    change item (pairSquare D) i = p at hi
    exact ⟨⟨i,hi.symm ▸ (show GroupRead E D p from ⟨a,ha,U,hU,hspec,e⟩)⟩,hi⟩

theorem grouped_target {j : V.{u} → V.{u}} {M} (hj : IsElementary j M)
    (hm : ClassTrans M) {E D : V.{u}} (hE : M E) (hD : M D) : M (grouped E D) := by
  let w : Env 3 := push (pairSquare D) (push E (push D Fin.elim0))
  have hw : ∀ i, M (w i) := by
    intro i
    cases i using Fin.cases
    · exact pairSquare_target hj hm hD
    rename_i i
    cases i using Fin.cases
    · exact hE
    rename_i i
    cases i using Fin.cases
    · exact hD
    rename_i i
    exact Fin.elim0 i
  obtain ⟨T,hT,hs,he⟩ := BD.target_separate hj hm
    (P := fun v p => GroupRead (v 1) (v 2) p)
    (bd_groupRead Var.new.old.old Var.new.old.old.old .new) w hw
  have e : T = grouped E D := V.ext fun p =>
    ⟨fun hp => grouped_mem.mpr ((he _ (hs _ hp)).mp hp),
      fun hp => let h := grouped_mem.mp hp
                let ⟨a,ha,U,hU,_,e⟩ := h
                (he _ (pairSquare_mem.mpr ⟨a,ha,U,hU,e⟩)).mpr h⟩
  exact e ▸ hT

def FlatRead (E D p : V.{u}) :=
  ∃ a, a ∈ᵥ D ∧ ∃ S, S ∈ᵥ D ∧ ∃ U, U ∈ᵥ D ∧
    op a U ∈ᵥ E ∧ S ∈ᵥ U ∧ op a S = p

theorem bd_flatRead : Ternary.{u} FlatRead := by
  intro _ _ _ _ hE hD hp
  unfold FlatRead
  apply BD.some hD
  apply BD.some hD.old
  apply BD.some hD.old.old
  apply BD.and (bd_edge Var.new.old.old .new hE.old.old.old)
  exact (BD.mem Var.new.old .new).and (bd_op Var.new.old.old Var.new.old hp.old.old.old)

namespace Ladder
variable (A : Ladder.{u}) {j f g : A.Carrier → A.Carrier}

noncomputable def groupedCode (hf : Good f) := grouped (A.finiteCode hf) A.D

theorem fibre_small (hf : Good f) {a ν : V.{u}} {m : Nat}
    (hfin : finiteN m a) (hν : A.LeastSupport hf a ν) :
    fibre (A.finiteCode hf) A.D a ∈ᵥ A.D := by
  obtain ⟨n,hn⟩ := A.bounded (A.finiteDomain_small m (A.bridge_height_ordinal.self_sub _ hν.1))
  have h : Sub (fibre (A.finiteCode hf) A.D a) (A.level (n+1)) := by
    intro S hS
    have hsub := A.finiteCode_domain_max hf hfin hν (fibre_mem.mp hS).2
    exact mem_stage.mpr ⟨A.κ n,A.next n,fun x hx => A.level_trans n _ hn _ (hsub _ hx)⟩
  exact mem_stage.mpr ⟨A.κ (n+1),(A.union _).mpr ⟨n+2,A.next (n+1)⟩,h⟩

/-- The grouped code has precisely the required domain of finite subsets
of λ and the literal fibre of measure-one subsets at each such seed. -/
theorem groupedCode_fibre (hf : Good f) {a ν : V.{u}} {m : Nat}
    (hfin : finiteN m a) (ha : Sub a A.height) (hν : A.LeastSupport hf a ν) :
    op a (fibre (A.finiteCode hf) A.D a) ∈ᵥ A.groupedCode hf := by
  have hDom := A.finiteCode_contains_domain hf hfin ha hν
  have hD := A.finiteDomain_small m (A.bridge_height_ordinal.self_sub _ hν.1)
  exact grouped_mem.mpr ⟨a,A.finite_seed_small hfin ha,_,A.fibre_small hf hfin hν,
    ⟨fun _ h => (fibre_mem.mp h).1,⟨_,hD,hDom⟩,
    fun _ hs => fibre_mem.trans ⟨And.right,fun h => ⟨hs,h⟩⟩⟩,rfl⟩

theorem groupedCode_mem (hf : Good f) {a U : V.{u}} :
    op a U ∈ᵥ A.groupedCode hf ↔
      (∃ m : Nat, finiteN m a ∧ Sub a A.height) ∧ U = fibre (A.finiteCode hf) A.D a := by
  constructor
  · intro h
    obtain ⟨b,_,T,_,hT,e⟩ := grouped_mem.mp h
    obtain ⟨rfl,rfl⟩ := op_inj e
    obtain ⟨S,_,hS⟩ := hT.2.1
    obtain ⟨⟨ν,m,hfin,ha,hν,_⟩,_⟩ := (A.finiteCode_mem hf).mp hS
    exact ⟨⟨m,hfin,ha⟩,groupSpec_eq hT⟩
  · rintro ⟨⟨m,hfin,ha⟩,rfl⟩
    obtain ⟨ν,hν⟩ := A.least_support_exists hf hfin ha
    exact A.groupedCode_fibre hf hfin ha hν

theorem groupedCode_read (hf : Good f) {a ν U S : V.{u}} {m : Nat}
    (hfin : finiteN m a) (ha : Sub a A.height) (hν : A.LeastSupport hf a ν)
    (hU : op a U ∈ᵥ A.groupedCode hf) :
    S ∈ᵥ U ↔ Sub S (A.finiteDomain m ν) ∧ a ∈ᵥ J hf S := by
  rw [(A.groupedCode_mem hf).mp hU |>.2,fibre_mem]
  constructor
  · intro h
    exact ⟨A.finiteCode_domain_max hf hfin hν h.2,((A.finiteCode_mem hf).mp h.2).2⟩
  · intro h
    exact ⟨A.small_subset (A.finiteDomain_small m (A.bridge_height_ordinal.self_sub _ hν.1)) h.1,
      (A.finiteCode_test hf hfin ha hν h.1).mpr h.2⟩

theorem flatRead_iff (hf : Good f) {p : V.{u}} :
    FlatRead (A.groupedCode hf) A.D p ↔ p ∈ᵥ A.finiteCode hf := by
  constructor
  · rintro ⟨a,ha,S,hS,U,hU,he,hm,rfl⟩
    rw [(A.groupedCode_mem hf).mp he |>.2] at hm
    exact (fibre_mem.mp hm).2
  · intro hp
    obtain ⟨a,S,ha,hS,_,rfl⟩ := mem_derived.mp (subset_sub _ _ _ hp)
    obtain ⟨⟨ν,m,hfin,ha',hν,_⟩,_⟩ := (A.finiteCode_mem hf).mp hp
    exact ⟨a,ha,S,hS,_,A.fibre_small hf hfin hν,
      A.groupedCode_fibre hf hfin ha' hν,fibre_mem.mpr ⟨hS,hp⟩,rfl⟩

theorem groupedCode_in_target_iff (hf : Good f) (hg : Good g) :
    Ult hg (A.groupedCode hf) ↔ Ult hg (A.finiteCode hf) := by
  have hD : Ult hg A.D := by
    rw [← A.J_height hg]
    exact (elementary_J hg).1 _
  constructor
  · intro he
    let w : Env 3 := push (pairSquare A.D) (push (A.groupedCode hf) (push A.D Fin.elim0))
    have hw : ∀ i, Ult hg (w i) := by
      intro i
      cases i using Fin.cases
      · exact pairSquare_target (elementary_J hg) (transitive hg) hD
      rename_i i
      cases i using Fin.cases
      · exact he
      rename_i i
      cases i using Fin.cases
      · exact hD
      rename_i i
      exact Fin.elim0 i
    obtain ⟨T,hT,hs,ht⟩ := BD.target_separate (elementary_J hg) (transitive hg)
      (P := fun v p => FlatRead (v 1) (v 2) p)
      (bd_flatRead Var.new.old.old Var.new.old.old.old .new) w hw
    have e : T = A.finiteCode hf := V.ext fun p =>
      ⟨fun hp => (A.flatRead_iff hf).mp ((ht _ (hs _ hp)).mp hp),
        fun hp => let ⟨a,ha,S,hS,_,_,_,_,e⟩ := (A.flatRead_iff hf).mpr hp
                  (ht _ (pairSquare_mem.mpr ⟨a,ha,S,hS,e⟩)).mpr ((A.flatRead_iff hf).mpr hp)⟩
    exact e ▸ hT
  · exact fun h => grouped_target (elementary_J hg) (transitive hg) h hD

theorem groupedCode_eq_iff (hj : Start j) (hf : Good f) (hg : Good g) :
    A.groupedCode hf = A.groupedCode hg ↔ f = g := by
  constructor
  · intro h
    apply A.finiteCode_restrict_eq hj hf hg
    apply V.ext
    intro p
    rw [← A.flatRead_iff hf, ← A.flatRead_iff hg, h]
  · intro e
    subst g
    rfl

theorem groupedCode_derived_iff (hj : Start j) (hf : Good f) (hg : Good g) :
    Ult hg (A.groupedCode hf) ↔ Ult hg (derived A.height (J hf)) :=
  (A.groupedCode_in_target_iff hf hg).trans (A.finiteCode_in_target_iff hj hf hg)

end Ladder
/-- For the literal, grouped family E_a of variable-domain measures,
the induced Mitchell comparison is exactly the original strict order. -/
theorem grouped_rank_to_rank_universal {j : V.{u} → V.{u}} {M} {κ lam : V.{u}}
    {P : Type v} {r : P → P → Prop} (H : I2 j M κ lam)
    (hc : AtMostCountable P) (hr : Strict r) :
    ∃ (F : P → RankExtender lam) (C : P → V.{u}),
      (∀ s, C s = (F s).A.groupedCode (F s).good) ∧
      Function.Injective C ∧ Function.Injective (fun s => (F s).crit) ∧
      ∀ s t, (F t).target (C s) ↔ r s t := by
  obtain ⟨c,hc⟩ := hc
  refine ⟨H.realize c r,fun s => H.ladder.groupedCode (H.realize c r s).good,
    fun _ => rfl,?_ ,H.crit_inj hc r,?_⟩
  · intro s t he
    apply H.finite_distinct hc hr
    have e := (H.ladder.groupedCode_eq_iff H.start (H.realize c r s).good
      (H.realize c r t).good).mp he
    exact (H.ladder.finiteCode_eq_iff H.start (H.realize c r s).good
      (H.realize c r t).good).mpr e
  · intro s t
    exact (H.ladder.groupedCode_derived_iff H.start (H.realize c r s).good
      (H.realize c r t).good).trans (H.exact_order hc hr s t)

def GroupedInduced (lam : V.{u}) {P : Type v} (r : P → P → Prop) : Prop :=
    ∃ (F : P → RankExtender lam) (C : P → V.{u}),
      (∀ s, C s = (F s).A.groupedCode (F s).good) ∧
      Function.Injective C ∧ Function.Injective (fun s => (F s).crit) ∧
      ∀ s t, (F t).target (C s) ↔ r s t

theorem grouped_question_5_1 {lam : V.{u}} (E₀ : RankExtender lam) :
    GroupedInduced lam ProperPrefix ∧ GroupedInduced lam (fun s t => ProperPrefix t s) :=
  ⟨grouped_rank_to_rank_universal E₀.rankToRank ⟨bits,bits_injective⟩ prefix_strict,
    grouped_rank_to_rank_universal E₀.rankToRank ⟨bits,bits_injective⟩ prefix_strict.dual⟩

theorem grouped_question_5_2 {lam : V.{u}} (E₀ : RankExtender lam)
    (r : Nat → Nat → Prop) (hr : Strict r) :
    GroupedInduced lam r ∧ GroupedInduced lam (fun s t => r t s) :=
  ⟨grouped_rank_to_rank_universal E₀.rankToRank ⟨id,fun _ _ h => h⟩ hr,
    grouped_rank_to_rank_universal E₀.rankToRank ⟨id,fun _ _ h => h⟩ hr.dual⟩

end Mitchell

#print axioms Mitchell.Ladder.groupedCode_read
#print axioms Mitchell.Ladder.groupedCode_in_target_iff

#print axioms Mitchell.Ladder.groupedCode_derived_iff
#print axioms Mitchell.grouped_question_5_1
#print axioms Mitchell.grouped_question_5_2
