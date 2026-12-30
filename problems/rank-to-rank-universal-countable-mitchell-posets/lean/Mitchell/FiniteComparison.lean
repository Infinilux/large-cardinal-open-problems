import Mitchell.FiniteEvaluation

/-!
# Comparing literal singleton representations on a common finite support

The two evaluations may use different variable-domain measures. The
ground test subset of the common seed domain pushes both projections
through the corresponding graphs; off-domain projections simply do
not satisfy the test. Both equality and membership are recovered by
lookup in the actual flat code of the finite-seed family.
-/

namespace Mitchell
open V
universe u

namespace V

theorem mem_asymm {a b : V.{u}} (hab : a ∈ᵥ b) : ¬ b ∈ᵥ a := by
  intro hba
  let s (n : Nat) := if n % 2 = 0 then a else b
  apply no_chain wf s
  intro n
  by_cases e : n % 2 = 0
  · have e' : (n+1) % 2 ≠ 0 := by omega
    simpa only [s, ite_eq_left e, ite_eq_right e'] using hba
  · have e' : (n+1) % 2 = 0 := by omega
    simpa only [s, ite_eq_right e, ite_eq_left e'] using hab

theorem finite_duo {a b : V.{u}} (hne : a ≠ b) : finiteN 2 (duo a b) := by
  refine ⟨a, mem_duo.mpr (.inl rfl), trivial, b, mem_duo.mpr (.inr rfl),
    ⟨trivial,Ne.symm hne⟩,?_⟩
  intro x hx h
  exact (mem_duo.mp hx).elim h.1.2 h.2

end V

/-- Select the smaller or larger ordinal from a common seed. For a
singleton both choices select its unique member. -/
def Select (high : Bool) (w x : V.{u}) : Prop :=
  x ∈ᵥ w ∧ ∀ y, y ∈ᵥ w → y = x ∨ (if high then y ∈ᵥ x else x ∈ᵥ y)

theorem Select.unique {h : Bool} {w x y : V.{u}}
    (hx : Select h w x) (hy : Select h w y) : x = y := by
  rcases hx.2 y hy.1 with h₁ | h₁
  · exact h₁.symm
  rcases hy.2 x hx.1 with h₂ | h₂
  · exact h₂
  cases h <;> simp at h₁ h₂ <;> exact False.elim (mem_asymm h₁ h₂)

theorem Select.single (h : Bool) (x : V.{u}) : Select h (sing x) x :=
  ⟨mem_sing.mpr rfl,fun _ e => .inl (mem_sing.mp e)⟩

theorem Select.low {a b : V.{u}} (h : a ∈ᵥ b) : Select false (duo a b) a :=
  ⟨mem_duo.mpr (.inl rfl),fun _ hy =>
    (mem_duo.mp hy).elim Or.inl (fun e => .inr (e.symm ▸ h))⟩

theorem Select.high {a b : V.{u}} (h : a ∈ᵥ b) : Select true (duo a b) b :=
  ⟨mem_duo.mpr (.inr rfl),fun _ hy =>
    (mem_duo.mp hy).elim (fun e => .inr (e.symm ▸ h)) Or.inl⟩

theorem bd_select (h : Bool) : Binary.{u} (Select h) := by
  intro _ _ _ hw hx
  unfold Select
  apply BD.and (BD.mem hx hw)
  apply BD.all hw
  apply BD.or (BD.eq .new hx.old)
  cases h
  · exact BD.mem hx.old .new
  · exact BD.mem .new hx.old

/-- Look up a selected ordinal's singleton in a graph. -/
def SelectedEdge (hi : Bool) (w D G y : V.{u}) : Prop :=
  ∃ x, x ∈ᵥ w ∧ Select hi w x ∧ ∃ s, s ∈ᵥ D ∧ sing x = s ∧ op s y ∈ᵥ G

theorem bd_selectedEdge (hi : Bool) : Quaternary.{u} (SelectedEdge hi) := by
  intro _ _ _ _ _ hw hD hG hy
  unfold SelectedEdge
  apply BD.some hw
  apply BD.and (bd_select hi hw.old .new)
  apply BD.some hD.old
  exact (bd_duo Var.new.old Var.new.old .new).and (bd_edge .new hy.old.old hG.old.old)

theorem selectedEdge_iff {hi : Bool} {w D R G x y z : V.{u}}
    (hx : Select hi w x) (hG : FunGraph D R G) (he : op (sing x) y ∈ᵥ G) :
    SelectedEdge hi w D G z ↔ z = y := by
  constructor
  · rintro ⟨a,_,ha,s,_,rfl,hs⟩
    rw [Select.unique ha hx] at hs
    exact hG.unique hs he
  · rintro rfl
    exact ⟨x,hx.1,hx,_,(hG.typed he).1,rfl,he⟩

def FinCompare (byMem : Bool) (x y : V.{u}) : Prop :=
  if byMem then x ∈ᵥ y else x = y

theorem bd_finCompare (byMem : Bool) : Binary.{u} (FinCompare byMem) := by
  intro _ _ _ hx hy
  cases byMem
  · exact BD.eq hx hy
  · exact BD.mem hx hy

def CompareAt (hl hr byMem : Bool) (w D R G D' R' G' : V.{u}) : Prop :=
  ∃ x, x ∈ᵥ R ∧ SelectedEdge hl w D G x ∧
  ∃ y, y ∈ᵥ R' ∧ SelectedEdge hr w D' G' y ∧ FinCompare byMem x y

theorem bd_compareAt (hl hr byMem : Bool) {n : Nat}
    {w D R G D' R' G' : Env.{u} n → V.{u}}
    (hw : Var w) (hD : Var D) (hR : Var R) (hG : Var G)
    (hD' : Var D') (hR' : Var R') (hG' : Var G') :
    BD (fun v => CompareAt hl hr byMem (w v) (D v) (R v) (G v) (D' v) (R' v) (G' v)) := by
  unfold CompareAt
  apply BD.some hR
  apply BD.and (bd_selectedEdge hl hw.old hD.old hG.old .new)
  apply BD.some hR'.old
  exact (bd_selectedEdge hr hw.old.old hD'.old.old hG'.old.old .new).and
    (bd_finCompare byMem Var.new.old .new)

noncomputable def comparisonSet (hl hr byMem : Bool) (K D R G D' R' G' : V.{u}) : V.{u} :=
  subset K (fun i => CompareAt hl hr byMem (item K i) D R G D' R' G')

theorem comparisonSet_mem {hl hr byMem : Bool} {w K D R G D' R' G' : V.{u}} :
    w ∈ᵥ comparisonSet hl hr byMem K D R G D' R' G' ↔
      w ∈ᵥ K ∧ CompareAt hl hr byMem w D R G D' R' G' := by
  rw [comparisonSet, subset, mem_collect]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨item_mem K i.val,i.property⟩
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨⟨i,h⟩,rfl⟩

private theorem bd_comparisonSpec (hl hr byMem : Bool) {n : Nat}
    {T K D R G D' R' G' : Env.{u} n → V.{u}}
    (hT : Var T) (hK : Var K) (hD : Var D) (hR : Var R) (hG : Var G)
    (hD' : Var D') (hR' : Var R') (hG' : Var G') :
    BD (fun v => Sub (T v) (K v) ∧ ∀ w, w ∈ᵥ K v →
      (w ∈ᵥ T v ↔ CompareAt hl hr byMem w (D v) (R v) (G v) (D' v) (R' v) (G' v))) := by
  apply BD.and (bd_sub hT hK)
  apply BD.all hK
  exact (BD.mem .new hT.old).iff
    (bd_compareAt hl hr byMem .new hD.old hR.old hG.old hD'.old hR'.old hG'.old)

theorem comparisonSet_image {X : Type u} [Rank X] {f : X → X} (hf : Good f)
    (hl hr byMem : Bool) (K D R G D' R' G' : V.{u}) :
    J hf (comparisonSet hl hr byMem K D R G D' R' G') =
      comparisonSet hl hr byMem (J hf K) (J hf D) (J hf R) (J hf G)
        (J hf D') (J hf R') (J hf G') := by
  let T := comparisonSet hl hr byMem K D R G D' R' G'
  let W : Env 8 :=
    push T (push K (push D (push R (push G (push D' (push R' (push G' Fin.elim0)))))))
  have e := bd_comparisonSpec hl hr byMem (n := 8)
    ⟨0,fun _ => rfl⟩ ⟨1,fun _ => rfl⟩ ⟨2,fun _ => rfl⟩ ⟨3,fun _ => rfl⟩
    ⟨4,fun _ => rfl⟩ ⟨5,fun _ => rfl⟩ ⟨6,fun _ => rfl⟩ ⟨7,fun _ => rfl⟩
  have h := BD.move (elementary_J hf) (transitive hf) e W
  have hT : Sub T K ∧ ∀ w, w ∈ᵥ K → (w ∈ᵥ T ↔ CompareAt hl hr byMem w D R G D' R' G') :=
    ⟨fun _ hw => (comparisonSet_mem.mp hw).1,
     fun _ hw => comparisonSet_mem.trans ⟨And.right,fun h => ⟨hw,h⟩⟩⟩
  have ht := h.mpr hT
  change Sub (J hf T) (J hf K) ∧ ∀ w, w ∈ᵥ J hf K → (w ∈ᵥ J hf T ↔
    CompareAt hl hr byMem w (J hf D) (J hf R) (J hf G) (J hf D') (J hf R') (J hf G')) at ht
  apply V.ext
  intro w
  rw [comparisonSet_mem]
  exact ⟨fun hw => ⟨ht.1 w hw,(ht.2 w (ht.1 w hw)).mp hw⟩,
    fun ⟨hw,hq⟩ => (ht.2 w hw).mpr hq⟩

namespace Ladder
variable (A : Ladder.{u}) {f : A.Carrier → A.Carrier}

/-- Flat presentation of the family E_a. The largest member of E_a is
its ground domain, so no domain data is lost by this presentation. -/
noncomputable def finiteCode (hf : Good f) : V.{u} :=
  subset (derived A.height (J hf)) (fun i =>
    ∃ a S ν, ∃ m : Nat, finiteN m a ∧ Sub a A.height ∧ A.LeastSupport hf a ν ∧
      Sub S (A.finiteDomain m ν) ∧ op a S = item (derived A.height (J hf)) i)

theorem finiteCode_mem (hf : Good f) {a S : V.{u}} :
    op a S ∈ᵥ A.finiteCode hf ↔
      (∃ ν, ∃ m : Nat, finiteN m a ∧ Sub a A.height ∧ A.LeastSupport hf a ν ∧
        Sub S (A.finiteDomain m ν)) ∧ a ∈ᵥ J hf S := by
  rw [finiteCode, subset, mem_collect]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨b,T,ν,m,hfin,hb,hν,hS,he⟩ := i.property
    obtain ⟨rfl,rfl⟩ := op_inj (he.trans hi)
    have ht := item_mem (derived A.height (J hf)) i.val
    rw [← he] at ht
    exact ⟨⟨ν,m,hfin,hb,hν,hS⟩,(A.finite_support_test hf hfin hb hν hS).2.mp ht⟩
  · rintro ⟨⟨ν,m,hfin,ha,hν,hS⟩,he⟩
    have ht := (A.finite_support_test hf hfin ha hν hS).2.mpr he
    obtain ⟨i,hi⟩ := ht
    change item (derived A.height (J hf)) i = op a S at hi
    exact ⟨⟨i,a,S,ν,m,hfin,ha,hν,hS,hi.symm⟩,hi⟩

theorem finiteCode_test (hf : Good f) {a S ν : V.{u}} {m : Nat}
    (hfin : finiteN m a) (ha : Sub a A.height) (hν : A.LeastSupport hf a ν)
    (hS : Sub S (A.finiteDomain m ν)) :
    op a S ∈ᵥ A.finiteCode hf ↔ a ∈ᵥ J hf S :=
  (A.finiteCode_mem hf).trans ⟨And.right,fun h => ⟨⟨ν,m,hfin,ha,hν,hS⟩,h⟩⟩

theorem finiteCode_contains_domain (hf : Good f) {a ν : V.{u}} {m : Nat}
    (hfin : finiteN m a) (ha : Sub a A.height) (hν : A.LeastSupport hf a ν) :
    op a (A.finiteDomain m ν) ∈ᵥ A.finiteCode hf := by
  have hS : Sub (A.finiteDomain m ν) (A.finiteDomain m ν) := fun _ e => e
  exact (A.finiteCode_test hf hfin ha hν hS).mpr
    (A.finite_support_test hf hfin ha hν hS).1

/-- A canonical common support for two singleton seeds always exists:
use the union, choose the appropriate directions, and take its least
ordinal bound. The equal-seed case is covered without a duplicate. -/
theorem common_singleton_support (hf : Good f) {a b : V.{u}}
    (ha : a ∈ᵥ A.height) (hb : b ∈ᵥ A.height) :
    ∃ c ν, ∃ (m : Nat) (hl hr : Bool), finiteN m c ∧ Sub c A.height ∧
      A.LeastSupport hf c ν ∧ Select hl c a ∧ Select hr c b := by
  have hs : Sub (duo a b) A.height :=
    fun _ h => (mem_duo.mp h).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
  rcases A.bridge_height_ordinal.linear a b ha hb with hab | rfl | hba
  · have hf2 := finite_duo (a := a) (b := b) (fun e => V.irr _ (e ▸ hab))
    obtain ⟨ν,hν⟩ := A.least_support_exists hf hf2 hs
    exact ⟨duo a b,ν,2,false,true,hf2,hs,hν,Select.low hab,Select.high hab⟩
  · obtain ⟨ν,hν⟩ := A.least_support_exists hf (finite_sing a) hs
    exact ⟨sing a,ν,1,false,false,finite_sing _,hs,hν,Select.single false _,Select.single false _⟩
  · have hf2 := finite_duo (a := a) (b := b) (fun e => V.irr _ (e ▸ hba))
    have he : duo b a = duo a b := V.ext fun _ =>
      mem_duo.trans ((or_comm).trans mem_duo.symm)
    obtain ⟨ν,hν⟩ := A.least_support_exists hf hf2 hs
    exact ⟨duo a b,ν,2,true,false,hf2,hs,hν,he ▸ Select.high hba,he ▸ Select.low hba⟩

/-- Test equality or membership of two actual singleton evaluations,
on the common domain [ν_c]^m. The comparison set itself is a ground
bounded-rank set. -/
theorem singleton_comparison (hf : Good f) {c ν a b u v D R G D' R' G' : V.{u}} {m : Nat}
    (hl hr byMem : Bool) (hc : finiteN m c) (hc' : Sub c A.height)
    (hν : A.LeastSupport hf c ν)
    (ha : Select hl c a) (hb : Select hr c b)
    (hG : FunGraph D R G) (hG' : FunGraph D' R' G')
    (hu : op (sing a) u ∈ᵥ J hf G) (hv : op (sing b) v ∈ᵥ J hf G') :
    op c (comparisonSet hl hr byMem (A.finiteDomain m ν) D R G D' R' G') ∈ᵥ
      A.finiteCode hf ↔ FinCompare byMem u v := by
  have hS : Sub (comparisonSet hl hr byMem (A.finiteDomain m ν) D R G D' R' G')
      (A.finiteDomain m ν) := fun _ e => (comparisonSet_mem.mp e).1
  rw [A.finiteCode_test hf hc hc' hν hS, comparisonSet_image, comparisonSet_mem]
  have hK := (A.finite_support_test hf hc hc' hν hS).1
  have hGJ := (bd_funGraph.move (elementary_J hf) (transitive hf) _ _ _).mpr hG
  have hG'J := (bd_funGraph.move (elementary_J hf) (transitive hf) _ _ _).mpr hG'
  constructor
  · rintro ⟨_,x,_,hex,y,_,hey,hxy⟩
    rwa [(selectedEdge_iff ha hGJ hu).mp hex,(selectedEdge_iff hb hG'J hv).mp hey] at hxy
  · intro h
    exact ⟨hK,u,(hGJ.typed hu).2,(selectedEdge_iff ha hGJ hu).mpr rfl,
      v,(hG'J.typed hv).2,(selectedEdge_iff hb hG'J hv).mpr rfl,h⟩

/-- Every pair of literal singleton evaluations can be compared by an
actual finite-code lookup. -/
theorem singleton_cmp_complete (hf : Good f) {a b u v D R G D' R' G' : V.{u}}
    (byMem : Bool) (ha : a ∈ᵥ A.height) (hb : b ∈ᵥ A.height)
    (hG : FunGraph D R G) (hG' : FunGraph D' R' G')
    (hu : op (sing a) u ∈ᵥ J hf G) (hv : op (sing b) v ∈ᵥ J hf G') :
    ∃ c ν, ∃ (m : Nat) (hl hr : Bool), finiteN m c ∧ Sub c A.height ∧
      A.LeastSupport hf c ν ∧ Select hl c a ∧ Select hr c b ∧
      (op c (comparisonSet hl hr byMem (A.finiteDomain m ν) D R G D' R' G') ∈ᵥ
        A.finiteCode hf ↔ FinCompare byMem u v) := by
  obtain ⟨c,ν,m,hl,hr,hfin,hcs,hν,hcl,hcr⟩ := A.common_singleton_support hf ha hb
  exact ⟨c,ν,m,hl,hr,hfin,hcs,hν,hcl,hcr,
    A.singleton_comparison hf hl hr byMem hfin hcs hν hcl hcr hG hG' hu hv⟩

end Ladder
end Mitchell

#print axioms Mitchell.Ladder.finiteCode_mem
#print axioms Mitchell.Ladder.singleton_comparison
#print axioms Mitchell.Ladder.singleton_cmp_complete
