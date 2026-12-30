import Mitchell.TargetClosure

/-! # Internal definition of finite cardinality using bounded graphs -/
namespace Mitchell
open V
universe u

namespace V

theorem numeral_mem_iff {m : Nat} {x : V.{u}} :
    x ∈ᵥ numeral m ↔ ∃ i : Fin m, numeral i.val = x := by
  induction m with
  | zero =>
    exact ⟨fun h => False.elim (V.irr _ (empty_zero _ h)),
      fun ⟨i,_⟩ => Fin.elim0 i⟩
  | succ m ih =>
    rw [numeral,mem_succ,ih]
    constructor
    · rintro (⟨i,rfl⟩ | rfl)
      · exact ⟨i.castSucc,rfl⟩
      · exact ⟨Fin.last m,rfl⟩
    · rintro ⟨i,rfl⟩
      by_cases h : i.val < m
      · exact .inl ⟨⟨i.val,h⟩,rfl⟩
      · have e : i.val = m := by omega
        exact .inr (congrArg numeral e)

end V

def BijGraph (D R G : V.{u}) : Prop :=
  FunGraph D R G ∧
  (∀ y, y ∈ᵥ R → ∃ x, x ∈ᵥ D ∧ op x y ∈ᵥ G) ∧
  (∀ y, y ∈ᵥ R → ∀ x, x ∈ᵥ D → ∀ x', x' ∈ᵥ D →
    op x y ∈ᵥ G → op x' y ∈ᵥ G → x = x')

theorem bd_bijGraph : Ternary.{u} BijGraph := by
  intro _ _ _ _ hD hR hG
  unfold BijGraph
  apply BD.and (bd_funGraph hD hR hG)
  apply BD.and
  · apply BD.all hR
    apply BD.some hD.old
    exact bd_edge .new Var.new.old hG.old.old
  apply BD.all hR
  apply BD.all hD.old
  apply BD.all hD.old.old
  apply BD.imp (bd_edge Var.new.old Var.new.old.old hG.old.old.old)
  apply BD.imp (bd_edge .new Var.new.old.old hG.old.old.old)
  exact BD.eq Var.new.old .new

theorem exactCount_of_bij {m : Nat} {a G : V.{u}} (h : BijGraph (numeral m) a G) :
    finiteN m a := by
  classical
  have ex (i : Fin m) := h.1.2.1 (numeral i.val) (numeral_mem_iff.mpr ⟨i,rfl⟩)
  let F (i : Fin m) := (ex i).choose
  have hF (i : Fin m) := (ex i).choose_spec
  apply (exactCount_iff_enumeration m a (fun _ => True)).mpr
  refine ⟨F,?_ ,?_⟩
  · intro i j e
    have he := h.2.2 (F i) (hF i).1 _ (numeral_mem_iff.mpr ⟨i,rfl⟩)
      _ (numeral_mem_iff.mpr ⟨j,rfl⟩) (hF i).2 (e.symm ▸ (hF j).2)
    exact Fin.ext (numeral_inj he)
  · intro x
    constructor
    · intro hx
      obtain ⟨i,hi,he⟩ := h.2.1 x hx.1
      obtain ⟨j,rfl⟩ := numeral_mem_iff.mp hi
      exact ⟨j,h.1.unique (hF j).2 he⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(hF i).1,trivial⟩

noncomputable def enumGraph {m : Nat} (F : Fin m → V.{u}) : V.{u} :=
  collect (fun i : ULift.{u} (Fin m) => op (numeral i.down.val) (F i.down))

theorem enumGraph_edge {m : Nat} {F : Fin m → V.{u}} {x y : V.{u}} :
    op x y ∈ᵥ enumGraph F ↔ ∃ i : Fin m, numeral i.val = x ∧ F i = y := by
  constructor
  · intro h
    obtain ⟨i,e⟩ := mem_collect.mp h
    exact ⟨i.down,(op_inj e).1,(op_inj e).2⟩
  · rintro ⟨i,rfl,rfl⟩
    exact mem_collect.mpr ⟨⟨i⟩,rfl⟩

theorem enumGraph_bij {m : Nat} {a : V.{u}} {F : Fin m → V.{u}}
    (hi : Function.Injective F) (hF : ∀ x, x ∈ᵥ a ↔ ∃ i, F i = x) :
    BijGraph (numeral m) a (enumGraph F) := by
  refine ⟨⟨?_ ,?_ ,?_⟩,?_ ,?_⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := mem_collect.mp hp
    exact ⟨numeral i.down.val,numeral_mem_iff.mpr ⟨i.down,rfl⟩,
      F i.down,(hF _).mpr ⟨i.down,rfl⟩,rfl⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := numeral_mem_iff.mp hx
    exact ⟨F i,(hF _).mpr ⟨i,rfl⟩,enumGraph_edge.mpr ⟨i,rfl,rfl⟩⟩
  · intro x hx y hy z hz hy' hz'
    obtain ⟨i,hi',rfl⟩ := enumGraph_edge.mp hy'
    obtain ⟨k,hk',rfl⟩ := enumGraph_edge.mp hz'
    exact congrArg F (Fin.ext (numeral_inj (hi'.trans hk'.symm)))
  · intro y hy
    obtain ⟨i,rfl⟩ := (hF _).mp hy
    exact ⟨numeral i.val,numeral_mem_iff.mpr ⟨i,rfl⟩,enumGraph_edge.mpr ⟨i,rfl,rfl⟩⟩
  · intro y hy x hx x' hx' he he'
    obtain ⟨i,rfl,ei⟩ := enumGraph_edge.mp he
    obtain ⟨k,rfl,ek⟩ := enumGraph_edge.mp he'
    rw [hi (ei.trans ek.symm)]

def CodeCovers (C a ν : V.{u}) := ∀ x, x ∈ᵥ a → op x ν ∈ᵥ C

theorem bd_codeCovers : Ternary.{u} CodeCovers := by
  intro _ _ _ _ hC ha hν
  unfold CodeCovers
  apply BD.all ha
  exact bd_edge .new hν.old hC.old

def CodeDomain (D ν m S : V.{u}) :=
  ∀ x, x ∈ᵥ S → Sub x ν ∧ ∃ G, G ∈ᵥ D ∧ BijGraph m x G

theorem bd_codeDomain : Quaternary.{u} CodeDomain := by
  intro _ _ _ _ _ hD hν hm hS
  unfold CodeDomain
  apply BD.all hS
  apply BD.and (bd_sub .new hν.old)
  apply BD.some hD.old
  exact bd_bijGraph hm.old.old Var.new.old .new

/-- A bounded filter on the ordinary rank-test code, expressed using only
parameters that belong to every target containing that code. -/
def FiniteFilter (C D L O p : V.{u}) : Prop :=
  ∃ a, a ∈ᵥ D ∧ ∃ S, S ∈ᵥ D ∧ ∃ ν, ν ∈ᵥ L ∧ ∃ m, m ∈ᵥ O ∧
    ∃ G, G ∈ᵥ D ∧
      BijGraph m a G ∧ Sub a L ∧ CodeCovers C a ν ∧
      (∀ μ, μ ∈ᵥ ν → ¬ CodeCovers C a μ) ∧
      CodeDomain D ν m S ∧ op a S = p

theorem bd_finiteFilter {n : Nat} {C D L O p : Env.{u} n → V.{u}}
    (hC : Var C) (hD : Var D) (hL : Var L) (hO : Var O) (hp : Var p) :
    BD (fun v => FiniteFilter (C v) (D v) (L v) (O v) (p v)) := by
  unfold FiniteFilter
  apply BD.some hD
  apply BD.some hD.old
  apply BD.some hL.old.old
  apply BD.some hO.old.old.old
  apply BD.some hD.old.old.old.old
  apply BD.and (bd_bijGraph Var.new.old Var.new.old.old.old.old .new)
  apply BD.and (bd_sub Var.new.old.old.old.old hL.old.old.old.old.old)
  apply BD.and (bd_codeCovers hC.old.old.old.old.old Var.new.old.old.old.old Var.new.old.old)
  apply BD.and
  · apply BD.all Var.new.old.old
    exact (bd_codeCovers hC.old.old.old.old.old.old Var.new.old.old.old.old.old .new).neg
  apply BD.and
  · exact bd_codeDomain hD.old.old.old.old.old Var.new.old.old Var.new.old Var.new.old.old.old
  exact bd_op Var.new.old.old.old.old Var.new.old.old.old hp.old.old.old.old.old

namespace Ladder
variable (A : Ladder.{u})

theorem numeral_in_D (m : Nat) : numeral.{u} m ∈ᵥ A.D := by
  apply A.level_sub 0
  induction m with
  | zero =>
    obtain ⟨a,ha⟩ := (A.limit 0).nonempty
    exact mem_stage.mpr ⟨a,ha,fun x hx => False.elim (V.irr _ (empty_zero _ hx))⟩
  | succ m ih =>
    obtain ⟨b,hb,hm⟩ := (A.limit 0).lower ih
    exact mem_stage.mpr ⟨b,hb,fun x hx => (mem_succ.mp hx).elim
      (stage_trans ((A.limit 0).el_trans _ hb) _ hm _) (fun e => e.symm ▸ hm)⟩

theorem finiteN_internal {a : V.{u}} (ha : a ∈ᵥ A.D) (m : Nat) :
    finiteN m a ↔ ∃ G, G ∈ᵥ A.D ∧ BijGraph (numeral m) a G := by
  constructor
  · intro h
    obtain ⟨F,hi,hF⟩ := (exactCount_iff_enumeration m a _).mp h
    have he (x : V.{u}) : x ∈ᵥ a ↔ ∃ i, F i = x :=
      ⟨fun h => (hF x).mp ⟨h,trivial⟩,fun h => ((hF x).mpr h).1⟩
    obtain ⟨k,hk⟩ := A.bounded ha
    obtain ⟨l,hl⟩ := A.bounded (A.numeral_in_D m)
    let n := max k l
    have hG : Sub (enumGraph F) (A.level n) := by
      intro x hx
      obtain ⟨i,rfl⟩ := mem_collect.mp hx
      exact (A.limit n).op_closed
        (A.level_trans n _ (A.mono (Nat.le_max_right ..) _ hl) _
           (numeral_mem_iff.mpr ⟨i.down,rfl⟩))
        (A.level_trans n _ (A.mono (Nat.le_max_left ..) _ hk) _
           ((he _).mpr ⟨i.down,rfl⟩))
    exact ⟨enumGraph F,mem_stage.mpr ⟨A.κ n,(A.union _).mpr ⟨n+1,A.next n⟩,hG⟩,
      enumGraph_bij hi he⟩
  · rintro ⟨G,_,hG⟩
    exact exactCount_of_bij hG

variable {f g : A.Carrier → A.Carrier}

theorem test_mem (hf : Good f) {a x : V.{u}} (ha : a ∈ᵥ A.D) (hx : x ∈ᵥ A.D) :
    op a x ∈ᵥ derived A.height (J hf) ↔ a ∈ᵥ J hf x := by
  constructor
  · rintro h
    obtain ⟨b,y,_,_,hmem,e⟩ := mem_derived.mp h
    obtain ⟨rfl,rfl⟩ := op_inj e
    exact hmem
  · exact fun h => mem_derived.mpr ⟨a,x,ha,hx,h,rfl⟩

theorem codeCovers_iff (hf : Good f) {a ν : V.{u}}
    (ha : a ∈ᵥ A.D) (hν : ν ∈ᵥ A.height) :
    CodeCovers (derived A.height (J hf)) a ν ↔ Sub a (J hf ν) := by
  unfold CodeCovers V.Sub
  exact ⟨fun h x hx => (A.test_mem hf (A.trans _ ha _ hx)
    (A.bridge_height_ordinal.self_sub _ hν)).mp (h _ hx),
    fun h x hx => (A.test_mem hf (A.trans _ ha _ hx)
    (A.bridge_height_ordinal.self_sub _ hν)).mpr (h _ hx)⟩

theorem codeDomain_iff {ν S : V.{u}} (hν : ν ∈ᵥ A.height) (hS : S ∈ᵥ A.D) (m : Nat) :
    CodeDomain A.D ν (numeral m) S ↔ Sub S (A.finiteDomain m ν) := by
  have hνD := A.bridge_height_ordinal.self_sub _ hν
  constructor
  · intro h x hx
    exact (A.finiteDomain_mem m hνD).mpr
      ⟨(h x hx).1,(A.finiteN_internal (A.trans _ hS _ hx) m).mpr (h x hx).2⟩
  · intro h x hx
    have e := (A.finiteDomain_mem m hνD).mp (h _ hx)
    exact ⟨e.1,(A.finiteN_internal (A.trans _ hS _ hx) m).mp e.2⟩

theorem finiteCode_filter_iff (hf : Good f) {p : V.{u}} :
    p ∈ᵥ A.finiteCode hf ↔
      p ∈ᵥ derived A.height (J hf) ∧
      FiniteFilter (derived A.height (J hf)) A.D A.height omegaSet p := by
  constructor
  · intro hp
    have hD := subset_sub _ _ _ hp
    obtain ⟨a,S,ha,hS,_,rfl⟩ := mem_derived.mp hD
    obtain ⟨⟨ν,m,hfin,ha',hν,hsub⟩,_⟩ := (A.finiteCode_mem hf).mp hp
    obtain ⟨G,hG,hbij⟩ := (A.finiteN_internal ha m).mp hfin
    refine ⟨hD,a,ha,S,hS,ν,hν.1,numeral m,omega_mem.mpr ⟨m,rfl⟩,G,hG,hbij,ha',?_ ,?_ ,?_ ,rfl⟩
    · exact (A.codeCovers_iff hf ha hν.1).mpr hν.2.1
    · intro μ hμ hc
      exact hν.2.2 μ hμ ((A.codeCovers_iff hf ha (A.bridge_height_ordinal.trans _ hν.1 _ hμ)).mp hc)
    · exact (A.codeDomain_iff hν.1 hS m).mpr hsub
  · rintro ⟨hp,a,ha,S,hS,ν,hν,m,hm,G,hG,hbij,ha',hc,hmin,hd,rfl⟩
    obtain ⟨n,rfl⟩ := omega_mem.mp hm
    have hleast : A.LeastSupport hf a ν := ⟨hν,(A.codeCovers_iff hf ha hν).mp hc,
      fun μ hμ h => hmin μ hμ ((A.codeCovers_iff hf ha (A.bridge_height_ordinal.trans _ hν _ hμ)).mpr h)⟩
    exact (A.finiteCode_mem hf).mpr
      ⟨⟨ν,n,exactCount_of_bij hbij,ha',hleast,(A.codeDomain_iff hν hS n).mp hd⟩,
        (A.test_mem hf ha hS).mp hp⟩

/-- The positive implication of the representation bridge. Every target
containing the full rank-test code contains the ordinary finite extender. -/
theorem finiteCode_in_target (hf : Good f) (hg : Good g)
    (h : Ult hg (derived A.height (J hf))) : Ult hg (A.finiteCode hf) := by
  let w : Env 4 := push (derived A.height (J hf)) (push A.D (push A.height (push omegaSet Fin.elim0)))
  have hw : ∀ i, Ult hg (w i) := by
    intro i
    cases i using Fin.cases
    · exact h
    rename_i i
    cases i using Fin.cases
    · rw [show w _ = A.D from rfl, ← A.J_height hg]
      exact (elementary_J hg).1 _
    rename_i i
    cases i using Fin.cases
    · change Ult hg A.height
      rw [← A.ordinal_fixed hg A.bridge_height_ordinal]
      exact (elementary_J hg).1 _
    rename_i i
    cases i using Fin.cases
    · change Ult hg omegaSet
      rw [← (elementary_J hg).omega (transitive hg)]
      exact (elementary_J hg).1 _
    rename_i i
    exact Fin.elim0 i
  obtain ⟨T,hT,hs,he⟩ := BD.target_separate (elementary_J hg) (transitive hg)
    (P := fun v p => FiniteFilter (v 0) (v 1) (v 2) (v 3) p)
    (bd_finiteFilter Var.new.old Var.new.old.old Var.new.old.old.old Var.new.old.old.old.old .new) w hw
  have e : T = A.finiteCode hf := by
    apply V.ext
    intro p
    exact ⟨fun h => (A.finiteCode_filter_iff hf).mpr ⟨hs _ h,(he _ (hs _ h)).mp h⟩,
      fun h => let k := (A.finiteCode_filter_iff hf).mp h; (he _ k.1).mpr k.2⟩
  exact e ▸ hT

end Ladder
end Mitchell

#print axioms Mitchell.Ladder.finiteCode_in_target
