import Cores.Projection

/-! # Progress, forward validity and a finite model for the converse -/
namespace Modal
open Form Classical
variable {r : Prop} (A : Input) (M : Model r)
theorem actual_ok {x y} (h : M.R x y) :
    ok (actual M A x) (actual M A y) := by
  refine ⟨⟨fun a ha => ⟨ha.1,fun z e => ha.2 z (M.trans h e)⟩,?_⟩,?_⟩
  · intro a ha
    exact ⟨ha.1,ha.2.1,fun z e => ha.2.2 z (M.trans h e)⟩
  · intro a ha
    exact ⟨A.operand ((A.exactB a).mpr ha.1),ha.2 y h⟩

/-- In GL a maximal counterexample acquires the original box. In Grz
it acquires □(a → □a). In both cases the witness has a higher profile. -/
theorem maximal_witness {x} {a} (ha : a ∈ A.B) (hn : need (actual M A x) a) :
    ∃ y, M.R x y ∧ witness (actual M A x) (actual M A y) a := by
  have miss : ∃ y, M.R x y ∧ ¬holds M a y := by
    apply Classical.byContradiction
    exact fun h => hn.1 ⟨(A.exactB a).mp ha,fun z e =>
      Classical.byContradiction (fun ng => h ⟨z,e,ng⟩)⟩
  obtain ⟨y,⟨hy,negY⟩,last⟩ := maximal M _ miss
  have good (z) (e : M.R y z) (ne : z ≠ y) : holds M a z :=
    Classical.byContradiction fun bad => ne (last z e ⟨M.trans hy e,bad⟩)
  have ok' := actual_ok A M hy
  have extra : if r then (actual M A y).val.d a else (actual M A y).val.t (box a) := by
    split
    · rename_i hr
      refine ⟨ha,hr,fun z e hz u f => ?_⟩
      apply good u (M.trans e f)
      intro eq
      subst u
      have := M.anti e f
      exact negY (this.symm ▸ hz)
    · rename_i hr
      refine ⟨(A.exactB a).mp ha,fun z e => good z e (fun eq => ?_)⟩
      subst z
      exact hr ((M.self y).mp e)
  refine ⟨y,hy,ok',⟨ok'.1,?_⟩,fun h => negY h.2,extra⟩
  intro back
  split at extra
  · rename_i hr
    have hd := back.2 a extra
    exact hn.1 ⟨(A.exactB a).mp ha,hd.2.2 x ((M.self x).mpr hr) (hn.2 hr).2⟩
  · exact hn.1 (back.1 _ extra)

theorem forward_stage (n) (x : M.W) (h : budget (actual M A x) < n) :
    holds M (stage n (actual M A x)) x := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    have localH (y) (hy : budget (actual M A y) < n+1) :
        holds M (loc (actual M A y) (stage n)) y := by
      apply (loc_iff ..).mpr
      constructor
      · intro p hp
        exact ⟨fun h => ⟨(A.exactS _).mpr (A.kept p hp),h⟩,fun h => h.2⟩
      · intro a ha hn
        obtain ⟨z,e,hw⟩ := maximal_witness A M ha hn
        have := progress hw.2.1
        exact ⟨z,_,e,hw,ih z (by omega)⟩
    rw [stage,holds]
    refine ⟨localH x h,(gate_iff ..).mpr ?_⟩
    intro y hy
    have hxy := actual_ok A M hy
    refine ⟨_,hxy,?_⟩
    by_cases h' : extendsP (actual M A y) (actual M A x)
    · have m := (weight_mono h' (cross A.B [false,true])).1
      have n' := (weight_mono hxy.1 (cross A.B [false,true])).1
      apply Or.inr
      exact ⟨h',localH y (by unfold budget at *; dsimp only at *; omega)⟩
    · have hh : higher (actual M A x) (actual M A y) := ⟨hxy.1,h'⟩
      have := progress hh
      exact .inl ⟨hh,ih y (by omega)⟩

theorem forward (r : Prop) : Entails r A.goal (project A r) := by
  intro M x hx
  exact (proj_iff M A x).mpr ⟨actual M A x,⟨(A.exactS _).mpr (self_part _),hx⟩,
    forward_stage A M _ x (Nat.lt_succ_of_le (budget_max _))⟩

/-- A finite submodel of the product of the base frame and the type
list suffices. The relation keeps the profile increasing. Distinct
nodes above one base point must strictly increase the profile. -/
def Live (p : M.W × Ty A r) := ∃ n, holds M (stage (n+1) p.2) p.1
abbrev Node := {p // Live A M p}
def Arrow (p q : Node A M) :=
  M.R p.val.1 q.val.1 ∧ ok p.val.2 q.val.2 ∧
    (p.val.1 = q.val.1 → extendsP q.val.2 p.val.2 → p = q)

theorem arrow_trans {p q z} (a : Arrow A M p q) (b : Arrow A M q z) : Arrow A M p z := by
  refine ⟨M.trans a.1 b.1,a.2.1.trans b.2.1,?_⟩
  intro e h
  have epq := M.anti a.1 (by rw [e]; exact b.1)
  have pq := a.2.2 epq (b.2.1.1.trans h)
  exact pq.trans (b.2.2 (epq.symm.trans e) (h.trans a.2.1.1))

theorem arrow_self (p) : Arrow A M p p ↔ r := by
  refine ⟨fun a => (M.self _).mp a.1,fun hr => ⟨(M.self _).mpr hr,
    ⟨⟨fun _ h => h,fun _ h => h⟩,?_⟩,fun _ _ => rfl⟩⟩
  intro a h
  exact p.val.2.property.2.2.2.2.2.1 a ((A.exactB _).mpr (p.val.2.property.1 _ h)) hr h

noncomputable def expansion : Model r where
  W := Node A M
  worlds := valid (Live A M) (cross M.worlds (types A r))
  full p := valid_mem p (cross_mem (M.full _) (types_full _ _ _))
  R := Arrow A M
  trans := arrow_trans A M
  anti h g := h.2.2 (M.anti h.1 g.1) g.2.1.1
  self := arrow_self A M
  val p a := if Sig A.goal a then p.val.2.val.t (atom a) else M.val p.val.1 a

theorem live_stage {x} {t : Ty A r} {n} (h : holds M (stage n t) x) : Live A M (x,t) := by
  cases n with
  | zero => exact False.elim h
  | succ n => exact ⟨n,h⟩

theorem back (p : Node A M) {y} (hy : M.R p.val.1 y) :
    ∃ q : Node A M, Arrow A M p q ∧ q.val.1 = y := by
  by_cases e : p.val.1 = y
  · exact ⟨p,(arrow_self A M p).mpr ((M.self _).mp (by rwa [← e] at hy)),e⟩
  obtain ⟨n,h⟩ := p.property
  rw [stage,holds] at h
  obtain ⟨t,ok',alt⟩ := (gate_iff ..).mp h.2 y hy
  have live : Live A M (y,t) := by
    rcases alt with ⟨_,hprev⟩|⟨le,hl⟩
    · exact live_stage A M hprev
    · exact ⟨n,hl,propagate M h.2 hy ok'.1 le⟩
  exact ⟨⟨(y,t),live⟩,⟨hy,ok',fun eq => False.elim (e eq)⟩,rfl⟩

end Modal
