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

end Ladder
end Mitchell
