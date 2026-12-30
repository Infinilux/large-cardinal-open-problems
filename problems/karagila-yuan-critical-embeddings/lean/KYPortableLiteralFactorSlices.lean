import KYSyntacticLiteralEastonSystem

/-! Literal conditions restrict to the exact low and high slices in the
same arbitrary model of ZF. The smallness witness on a restricted stage
is the composition of a model-owned inclusion and the original witness. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF KYGroundModel ZFSyntax GroundHS GroundDischarge
open UltrapowerSentence (boundedAll)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 800000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem condition_under_subset {p q D Ω C Bit Cuts : A}
    (hp : Condition R M p D Ω C Bit Cuts) (hsub : sub R q p) :
    Condition R M q D Ω C Bit Cuts where
  valid x hx := hp.valid x (hsub x hx)
  single a n i δ b c h h' := hp.single a n i δ b c (hsub _ h) (hsub _ h')
  support δ hδ := by
    obtain ⟨β,hβ,hpβ⟩ := hp.support δ hδ
    refine ⟨β,hβ,fun a ha haδ ⟨y,hy⟩ => hpβ a ha haδ ⟨y,hsub _ hy⟩⟩
  small a ha := by
    obtain ⟨L,E,J,β,hβ,hL,hE,hJ⟩ := hp.small a ha
    obtain ⟨F,hF⟩ := exists_coordinateSlice R M q a
    have hFE : sub R F E := by
      intro x hx
      obtain ⟨hxp,ht⟩ := (hF x).1 hx
      exact (hE x).2 ⟨hsub x hxp,ht⟩
    obtain ⟨Fj,hFj⟩ := coded_inclusion R M hFE
    obtain ⟨I,hI⟩ := coded_compose R M hFj hJ
    exact ⟨L,F,I,β,hβ,hL,hF,hI⟩

def Side (low : Bool) (κ a : A) : Prop :=
  if low then R a κ else ¬ R a κ

def sideEntryAt {n : ℕ} (low : Bool) (κ w : Fin n) : Formula n :=
  let test : Formula (n+2) := if low then .mem 1 κ.succ.succ else .not (.mem 1 κ.succ.succ)
  .ex (.ex ((pairAt w.succ.succ 1 0).and test))

theorem realize_sideEntryAt {n : ℕ} (low : Bool) (κ w : Fin n) (ρ : Fin n → A) :
    realize R (sideEntryAt low κ w) ρ ↔
      ∃ a y, ρ w=pair R M a y ∧ Side R low (ρ κ) a := by
  cases low <;> simp only [sideEntryAt,Side,ite_true,ite_false,Bool.false_eq_true,realize,
    realize_pairAt_any R M] <;> rfl

def SideOnly (low : Bool) (κ p : A) : Prop :=
  ∀ w, R w p → ∃ a y, w=pair R M a y ∧ Side R low κ a

def sideOnlyAt {n : ℕ} (low : Bool) (κ p : Fin n) : Formula n :=
  boundedAll p (sideEntryAt low κ.succ 0)

theorem realize_sideOnlyAt {n : ℕ} (low : Bool) (κ p : Fin n) (ρ : Fin n → A) :
    realize R (sideOnlyAt low κ p) ρ ↔ SideOnly R M low (ρ κ) (ρ p) := by
  simp only [sideOnlyAt,SideOnly,realize_model_boundedAll R,realize_sideEntryAt R M]
  rfl

def SideSlice (low : Bool) (κ q t : A) : Prop :=
  ∀ w, R w t ↔ R w q ∧ ∃ a y, w=pair R M a y ∧ Side R low κ a

theorem exists_sideSlice (low : Bool) (κ q : A) : ∃ t, SideSlice R M low κ q t := by
  let d : Def R (fun w => ∃ a y, w=pair R M a y ∧ Side R low κ a) :=
    ⟨1,sideEntryAt low 1 0,fun _ => κ,fun _ => realize_sideEntryAt R M low 1 0 _⟩
  exact ⟨sep R M q d,mem_sep R M q d⟩

def SidePool (low : Bool) (κ Q Qs : A) : Prop :=
  ∀ p, R p Qs ↔ R p Q ∧ SideOnly R M low κ p

theorem exists_sidePool (low : Bool) (κ Q : A) : ∃ Qs, SidePool R M low κ Q Qs := by
  let d : Def R (SideOnly R M low κ) :=
    ⟨1,sideOnlyAt low 1 0,fun _ => κ,fun _ => realize_sideOnlyAt R M low 1 0 _⟩
  exact ⟨sep R M Q d,mem_sep R M Q d⟩

theorem side_disjoint {κ p t w : A}
    (hp : SideOnly R M true κ p) (ht : SideOnly R M false κ t)
    (hwp : R w p) (hwt : R w t) : False := by
  obtain ⟨a,y,e,ha⟩ := hp w hwp
  obtain ⟨b,z,f,hb⟩ := ht w hwt
  have eab : a=b := (pair_inj R M (e.symm.trans f)).1
  exact hb (eab ▸ ha)

theorem split_pool_condition {p κ Q D Ω C Bit Cuts L H : A}
    (P : Pool R M Q D Ω C Bit Cuts) (hL : SidePool R M true κ Q L)
    (hH : SidePool R M false κ Q H) (hp : R p Q) :
    ∃ l h, R l L ∧ R h H ∧ p=union R M l h := by
  obtain ⟨l,hl⟩ := exists_sideSlice R M true κ p
  obtain ⟨h,hh⟩ := exists_sideSlice R M false κ p
  have pC := (P p).1 hp
  have hlQ := (P l).2 (condition_under_subset R M pC (fun x hx => ((hl x).1 hx).1))
  have hhQ := (P h).2 (condition_under_subset R M pC (fun x hx => ((hh x).1 hx).1))
  refine ⟨l,h,(hL l).2 ⟨hlQ,fun x hx => ((hl x).1 hx).2⟩,
    (hH h).2 ⟨hhQ,fun x hx => ((hh x).1 hx).2⟩,?_⟩
  apply ext R M
  intro x
  rw [mem_union R M]
  constructor
  · intro hx
    obtain ⟨a,n,i,δ,b,ex,_⟩ := pC.valid x hx
    by_cases ha : R a κ
    · exact .inl ((hl x).2 ⟨hx,a,_,ex,ha⟩)
    · exact .inr ((hh x).2 ⟨hx,a,_,ex,ha⟩)
  · intro hx
    exact hx.elim (fun hx => ((hl x).1 hx).1) (fun hx => ((hh x).1 hx).1)

#print axioms condition_under_subset
#print axioms split_pool_condition
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
