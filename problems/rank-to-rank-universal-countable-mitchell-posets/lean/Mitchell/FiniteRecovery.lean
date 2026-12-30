import Mitchell.FiniteComparison

/-! # Recovering the finite-support domains from the extender itself -/
namespace Mitchell
open V
universe u v

theorem exactCount_remove {a : V.{u}} {P : V.{u} → Prop} {x : V.{u}}
    {n : Nat} (h : exactCount (n+1) a P) (hx : x ∈ᵥ a) (hp : P x) :
    exactCount n a (fun y => P y ∧ y ≠ x) := by
  induction n generalizing P with
  | zero =>
    obtain ⟨y,hy,hyP,hr⟩ := h
    have e : x = y := by
      by_cases e : x = y
      · exact e
      · exact False.elim (hr x hx ⟨hp,e⟩)
    subst y
    exact hr
  | succ n ih =>
    obtain ⟨y,hy,hyP,hr⟩ := h
    by_cases e : x = y
    · subst y
      exact hr
    have h := ih hr ⟨hp,e⟩
    refine ⟨y,hy,⟨hyP,Ne.symm e⟩,?_⟩
    have he : (fun z => (P z ∧ z ≠ y) ∧ z ≠ x) =
        (fun z => (P z ∧ z ≠ x) ∧ z ≠ y) := by
      funext z
      exact propext ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
    rw [← he]
    exact h

theorem exactCount_unique {a : V.{u}} {P : V.{u} → Prop} {m n : Nat}
    (hm : exactCount m a P) (hn : exactCount n a P) : m = n := by
  induction m generalizing n P with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨x,hx,hp,_⟩ := hn
      exact False.elim (hm x hx hp)
  | succ m ih =>
    obtain ⟨x,hx,hp,hr⟩ := hm
    cases n with
    | zero => exact False.elim (hn x hx hp)
    | succ n => exact congrArg Nat.succ (ih hr (exactCount_remove hn hx hp))

namespace Ladder
variable (A : Ladder.{u}) {f g : A.Carrier → A.Carrier}

/-- The measure-one family at a fixed support determines its ground domain
as its largest member. This does not use recovery of the embedding. -/
theorem finiteCode_domain_max (hf : Good f) {a ν S : V.{u}} {m : Nat}
    (hfin : finiteN m a) (hν : A.LeastSupport hf a ν)
    (h : op a S ∈ᵥ A.finiteCode hf) :
    Sub S (A.finiteDomain m ν) := by
  obtain ⟨⟨μ,n,hn,_,hμ,hs⟩,_⟩ := (A.finiteCode_mem hf).mp h
  have e := exactCount_unique hfin hn
  have e' := A.least_support_unique hf hν hμ
  simpa only [← e,← e'] using hs

/-- Identical finite-support extenders have identical variable domains
at each finite seed, including the empty seed. -/
theorem finiteCode_domain_eq (hf : Good f) (hg : Good g)
    (he : A.finiteCode hf = A.finiteCode hg)
    {a ν μ : V.{u}} {m : Nat} (hfin : finiteN m a) (ha : Sub a A.height)
    (hν : A.LeastSupport hf a ν) (hμ : A.LeastSupport hg a μ) :
    A.finiteDomain m ν = A.finiteDomain m μ := by
  have hf' := A.finiteCode_contains_domain hf hfin ha hν
  have hg' := A.finiteCode_contains_domain hg hfin ha hμ
  rw [he] at hf'
  rw [← he] at hg'
  exact V.ext (fun x => ⟨
    A.finiteCode_domain_max hg hfin hμ hf' x,
    A.finiteCode_domain_max hf hfin hν hg' x⟩)

/-- In particular the variable ordinal bound itself is determined at
singleton seeds, without any external assumption on the target. -/
theorem singleton_bound_eq (hf : Good f) (hg : Good g)
    (he : A.finiteCode hf = A.finiteCode hg)
    {a ν μ : V.{u}} (ha : a ∈ᵥ A.height)
    (hν : A.LeastSupport hf (sing a) ν) (hμ : A.LeastSupport hg (sing a) μ) :
    ν = μ := by
  have hs : Sub (sing a) A.height := fun _ h => (mem_sing.mp h).symm ▸ ha
  have hd := A.finiteCode_domain_eq hf hg he (finite_sing a) hs hν hμ
  have hνD := A.bridge_height_ordinal.self_sub ν hν.1
  have hμD := A.bridge_height_ordinal.self_sub μ hμ.1
  apply V.ext
  intro x
  have hx : sing x ∈ᵥ A.finiteDomain 1 ν ↔ x ∈ᵥ ν := by
    rw [A.finiteDomain_mem 1 hνD]
    exact ⟨fun h => h.1 _ (mem_sing.mpr rfl),
      fun h => ⟨fun _ e => (mem_sing.mp e).symm ▸ h,finite_sing x⟩⟩
  have hy : sing x ∈ᵥ A.finiteDomain 1 μ ↔ x ∈ᵥ μ := by
    rw [A.finiteDomain_mem 1 hμD]
    exact ⟨fun h => h.1 _ (mem_sing.mpr rfl),
      fun h => ⟨fun _ e => (mem_sing.mp e).symm ▸ h,finite_sing x⟩⟩
  rw [hd] at hx
  exact hx.symm.trans hy

private theorem shared_evaluation (hf : Good f) (hg : Good g)
    (he : A.finiteCode hf = A.finiteCode hg)
    (a : A.Carrier) (ha : Ordinal (A.inc a)) (F : A.Carrier → V.{u}) :
    ∃ D R G, FunGraph D R G ∧
      op (sing (A.inc a)) (Rep.collapse hf ⟨a,F⟩) ∈ᵥ J hf G ∧
      op (sing (A.inc a)) (Rep.collapse hg ⟨a,F⟩) ∈ᵥ J hg G := by
  have ha' := (A.bridge_height_ordinal.at_stage ha).mp (A.inside a)
  have hs : Sub (sing (A.inc a)) A.height := fun _ h => (mem_sing.mp h).symm ▸ ha'
  have hfin := finite_sing (A.inc a)
  obtain ⟨ν,hν⟩ := A.least_support_exists hf hfin hs
  obtain ⟨μ,hμ⟩ := A.least_support_exists hg hfin hs
  rw [← A.singleton_bound_eq hf hg he ha' hν hμ] at hμ
  have hd := A.bridge_height_ordinal.self_sub ν hν.1
  exact ⟨A.finiteDomain 1 ν,A.singletonRange ν F,A.singletonTable ν F,
    A.singletonTable_graph hd F,
    A.singleton_evaluated hf a F hd (hν.2.1 _ (mem_sing.mpr rfl)),
    A.singleton_evaluated hg a F hd (hμ.2.1 _ (mem_sing.mpr rfl))⟩

/-- The ordinary finite-support test code determines equality and membership
of every pair of singleton representatives, even for different embeddings. -/
theorem ordinal_collapse_compare (hf : Good f) (hg : Good g)
    (he : A.finiteCode hf = A.finiteCode hg)
    (a b : A.Carrier) (ha : Ordinal (A.inc a)) (hb : Ordinal (A.inc b))
    (F G : A.Carrier → V.{u}) (byMem : Bool) :
    FinCompare byMem (Rep.collapse hf ⟨a,F⟩) (Rep.collapse hf ⟨b,G⟩) ↔
    FinCompare byMem (Rep.collapse hg ⟨a,F⟩) (Rep.collapse hg ⟨b,G⟩) := by
  obtain ⟨D,R,H,hH,haf,hag⟩ := A.shared_evaluation hf hg he a ha F
  obtain ⟨D',R',H',hH',hbf,hbg⟩ := A.shared_evaluation hf hg he b hb G
  have ha' := (A.bridge_height_ordinal.at_stage ha).mp (A.inside a)
  have hb' := (A.bridge_height_ordinal.at_stage hb).mp (A.inside b)
  obtain ⟨c,ν,m,hl,hr,hfin,hcs,hν,hcl,hcr⟩ := A.common_singleton_support hf ha' hb'
  obtain ⟨μ,hμ⟩ := A.least_support_exists hg hfin hcs
  have hd := A.finiteCode_domain_eq hf hg he hfin hcs hν hμ
  have p := A.singleton_comparison hf hl hr byMem hfin hcs hν hcl hcr hH hH' haf hbf
  have q := A.singleton_comparison hg hl hr byMem hfin hcs hμ hcl hcr hH hH' hag hbg
  rw [he,hd] at p
  exact p.symm.trans q

/-- The transitive collapse is unique for the common ordinary singleton
presentation. No closure under externally given sequences is assumed. -/
theorem ordinal_collapse_eq {j : A.Carrier → A.Carrier} (hj : Start j)
    (hf : Good f) (hg : Good g) (he : A.finiteCode hf = A.finiteCode hg)
    (a : A.Carrier) (ha : Ordinal (A.inc a)) (F : A.Carrier → V.{u}) :
    Rep.collapse hf ⟨a,F⟩ = Rep.collapse hg ⟨a,F⟩ := by
  have recover (x : V.{u}) : ∀ (a : A.Carrier) (F : A.Carrier → V.{u}),
      Ordinal (A.inc a) → Rep.collapse hf ⟨a,F⟩ = x →
      Rep.collapse hg ⟨a,F⟩ = x := by
    induction x using V.wf.induction with
    | h x ih =>
      intro a F ha hx
      apply V.ext
      intro y
      constructor
      · intro hy
        have hU : Ult hg y := transitive hg ⟨⟨a,F⟩,rfl⟩ hy
        obtain ⟨b,hb,G,hy'⟩ := (ordinal_representative hj hg y).mp hU
        have hm : Rep.collapse hf ⟨b,G⟩ ∈ᵥ Rep.collapse hf ⟨a,F⟩ :=
          (A.ordinal_collapse_compare hf hg he b a hb ha G F true).mpr (hy'.symm ▸ hy)
        rw [hx] at hm
        have e := ih _ hm b G hb rfl
        rw [hy'] at e
        exact e.symm ▸ hm
      · intro hy
        have hU : Ult hf y := transitive hf ⟨⟨a,F⟩,hx⟩ hy
        obtain ⟨b,hb,G,hy'⟩ := (ordinal_representative hj hf y).mp hU
        have e := ih y hy b G hb hy'
        have hm : Rep.collapse hf ⟨b,G⟩ ∈ᵥ Rep.collapse hf ⟨a,F⟩ := by
          rwa [hy',hx]
        have h := (A.ordinal_collapse_compare hf hg he b a hb ha G F true).mp hm
        exact e ▸ h
  exact (recover _ a F ha rfl).symm

theorem finiteCode_target_eq {j : A.Carrier → A.Carrier} (hj : Start j)
    (hf : Good f) (hg : Good g) (he : A.finiteCode hf = A.finiteCode hg) :
    Ult hf = Ult hg := by
  funext x
  apply propext
  constructor
  · intro h
    obtain ⟨a,ha,F,e⟩ := (ordinal_representative hj hf x).mp h
    exact ⟨⟨a,F⟩,(A.ordinal_collapse_eq hj hf hg he a ha F).symm.trans e⟩
  · intro h
    obtain ⟨a,ha,F,e⟩ := (ordinal_representative hj hg x).mp h
    exact ⟨⟨a,F⟩,(A.ordinal_collapse_eq hj hf hg he a ha F).trans e⟩

/-- Recovery of the actual full ultrapower embedding from the canonical
finite-support code. -/
theorem finiteCode_embedding_eq {j : A.Carrier → A.Carrier} (hj : Start j)
    (hf : Good f) (hg : Good g) (he : A.finiteCode hf = A.finiteCode hg) :
    J hf = J hg := by
  funext x
  have hκ : A.κ 0 ∈ᵥ A.D := A.bridge_height_ordinal.self_sub _
    ((A.union _).mpr ⟨1,A.next 0⟩)
  obtain ⟨a,ha⟩ := A.exists_inc hκ
  have hao : Ordinal (A.inc a) := ha ▸ (A.limit 0).toOrdinal
  rw [J_const hf x a, J_const hg x a]
  exact A.ordinal_collapse_eq hj hf hg he a hao _

theorem finiteCode_restrict_eq {j : A.Carrier → A.Carrier} (hj : Start j)
    (hf : Good f) (hg : Good g) (he : A.finiteCode hf = A.finiteCode hg) :
    f = g := by
  have hJ := A.finiteCode_embedding_eq hj hf hg he
  funext a
  apply A.inc_inj
  rw [← A.J_inc hf, ← A.J_inc hg, hJ]

theorem finiteCode_eq_iff {j : A.Carrier → A.Carrier} (hj : Start j)
    (hf : Good f) (hg : Good g) :
    A.finiteCode hf = A.finiteCode hg ↔ f = g := by
  constructor
  · exact A.finiteCode_restrict_eq hj hf hg
  · intro h
    subst g
    rfl

end Ladder

/-- The distinctness conclusion of the order realization also holds for
the literal finite-support codes, not just the bounded-test encoding. -/
theorem I2.finite_distinct {j : V.{u} → V.{u}} {M} {κ lam : V.{u}}
    {P : Type v} {r : P → P → Prop} {c : P → Nat}
    (H : I2 j M κ lam) (hc : Function.Injective c) (hr : Strict r) :
    Function.Injective (fun s => H.ladder.finiteCode (H.realize c r s).good) := by
  intro s t h
  have e := H.ladder.finiteCode_embedding_eq H.start
    (H.realize c r s).good (H.realize c r t).good h
  exact H.distinct hc hr (congrArg (derived lam) e)

end Mitchell

#print axioms Mitchell.Ladder.finiteCode_domain_eq
#print axioms Mitchell.Ladder.singleton_bound_eq
#print axioms Mitchell.Ladder.ordinal_collapse_compare
#print axioms Mitchell.Ladder.ordinal_collapse_eq
#print axioms Mitchell.Ladder.finiteCode_target_eq
#print axioms Mitchell.Ladder.finiteCode_embedding_eq

#print axioms Mitchell.Ladder.finiteCode_eq_iff
#print axioms Mitchell.I2.finite_distinct
