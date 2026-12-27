import KYFiniteRowOrbitValues

set_option maxRecDepth 2000
set_option maxHeartbeats 1600000

/-! In arbitrary (possibly ill-founded) membership models, a pure
functional diagonal has an owned restriction graph on any owned set
of selector values. No rank cutoff or satisfaction certificate. -/

namespace KYGroundModel.FiniteRowTransfer

open KaragilaYuan.InternalLos
open GroundDischarge GroundOrbit
open GlobalUltrapowerSentence (diagonalAt)
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop)

theorem nativePair_exists (M : ZFSyntax.WModelOfZF R) (a b : A) :
    ∃ p, NativePair R p a b := by
  have hpair := (Axioms.realize_axPairing R).mp (M _ .pairing)
  obtain ⟨s,hs⟩ := hpair a a
  obtain ⟨t,ht⟩ := hpair a b
  obtain ⟨p,hp⟩ := hpair s t
  exact ⟨p,s,t,fun x => (hs x).trans ⟨fun h => h.elim id id,Or.inl⟩,ht,hp⟩

theorem NativePair.unique_code (M : ZFSyntax.WModelOfZF R)
    {p q a b : A} (hp : NativePair R p a b) (hq : NativePair R q a b) : p=q := by
  have hext := (Axioms.realize_axExtensionality R).mp (M _ .extensionality)
  obtain ⟨s,t,hs,ht,hp⟩ := hp
  obtain ⟨s',t',hs',ht',hq⟩ := hq
  have hss : s=s' := hext _ _ (fun x => (hs x).trans (hs' x).symm)
  have htt : t=t' := hext _ _ (fun x => (ht x).trans (ht' x).symm)
  exact hext _ _ (fun x => (hp x).trans (hss.symm ▸ htt.symm ▸ (hq x).symm))

def graphPlace (n : ℕ) : Fin (n+2) → Fin (n+3) :=
  Fin.cases 0 (Fin.cases 2 (fun j => j.succ.succ.succ))

def graphCollect {n : ℕ} (φ : Formula (n+2)) : Formula (n+2) :=
  .ex ((pairAt 1 2 0).and (relabel (graphPlace n) φ))

theorem realize_graphCollect {n : ℕ} (φ : Formula (n+2)) (ρ : Fin n → A) (p x : A) :
    realize R (graphCollect φ) (extend p (extend x ρ)) ↔
      ∃ y, NativePair R p x y ∧ realize R φ (extend y (extend x ρ)) := by
  simp only [graphCollect,realize,realize_pair,realize_relabel]
  apply exists_congr
  intro y
  have hρ : extend y (extend p (extend x ρ)) ∘ graphPlace n = extend y (extend x ρ) := by
    funext j
    refine Fin.cases ?_ (fun z => ?_) j
    · rfl
    · exact Fin.cases rfl (fun _ => rfl) z
  rw [hρ]
  rfl

/-- Replacement collects Kuratowski pairs using a fixed pure formula
that recognizes their code; graph admission is not a premise. -/
theorem exists_exact_function_graph (M : ZFSyntax.WModelOfZF R)
    {n : ℕ} (φ : Formula (n+2)) (ρ : Fin n → A) (D : A) (f : A → A)
    (fExact : ∀ x, R x D → ∀ y, realize R φ (extend y (extend x ρ)) ↔ y=f x) :
    ∃ g : A, (∀ p, R p g ↔ ∃ x, R x D ∧ NativePair R p x (f x)) ∧
      (∀ x y, Edge R g x y ↔ R x D ∧ y=f x) := by
  let ψ := graphCollect φ
  have hRep := (ZFSyntax.realize_axReplacement R ψ ρ).mp
    ((ZFSyntax.realize_allClose R (ZFSyntax.axReplacement ψ)).mp (M _ (.replacement ψ)) ρ)
  obtain ⟨g,hg⟩ := hRep D (fun x hx => by
    obtain ⟨p,hp⟩ := nativePair_exists R M x (f x)
    exact ⟨p,(realize_graphCollect R φ ρ p x).mpr ⟨f x,hp,(fExact x hx _).mpr rfl⟩,
      fun q hq => by
        obtain ⟨y,hy,hy'⟩ := (realize_graphCollect R φ ρ q x).mp hq
        have he := (fExact x hx y).mp hy'
        exact NativePair.unique_code R M (he ▸ hy) hp⟩)
  have hExact (p : A) : R p g ↔ ∃ x, R x D ∧ NativePair R p x (f x) := by
    rw [hg p]
    constructor
    · rintro ⟨x,hx,hp⟩
      obtain ⟨y,hp',hy⟩ := (realize_graphCollect R φ ρ p x).mp hp
      exact ⟨x,hx,(fExact x hx y).mp hy ▸ hp'⟩
    · rintro ⟨x,hx,hp⟩
      exact ⟨x,hx,(realize_graphCollect R φ ρ p x).mpr ⟨_,hp,(fExact x hx _).mpr rfl⟩⟩
  refine ⟨g,hExact,fun x y => ?_⟩
  constructor
  · rintro ⟨p,hp,hxy⟩
    obtain ⟨z,hz,hzp⟩ := (hExact p).mp hp
    obtain ⟨he,hy⟩ := hxy.coordinates hzp
    exact ⟨he.symm ▸ hz,he.symm ▸ hy⟩
  · rintro ⟨hx,rfl⟩
    obtain ⟨p,hp⟩ := nativePair_exists R M x (f x)
    exact ⟨p,(hExact p).mpr ⟨x,hx,hp⟩,hp⟩

/-- Apply the abstract graph construction to the literal candidate
diagonal already occurring in Φ. The interpretation premise is only
correctness of this one fixed formula, as delivered by the quotient. -/
theorem owned_diagonal_restriction (M : ZFSyntax.WModelOfZF R)
    (k u D : A) {N : A → Prop} (e : A → Subtype N)
    (diag : ∀ x y : A, realize R (diagonalAt (n:=4) 2 3 1 0) ![y,x,k,u] ↔ (e x).val=y) :
    ∃ g : A,
      (∀ p, R p g ↔ ∃ x, R x D ∧ NativePair R p x (e x).val) ∧
      (∀ x y, Edge R g x y ↔ R x D ∧ y=(e x).val) := by
  apply exists_exact_function_graph R M (diagonalAt (n:=4) 2 3 1 0) ![k,u] D (fun x => (e x).val)
  intro x _ y
  exact (diag x y).trans eq_comm

#print axioms owned_diagonal_restriction
end KYGroundModel.FiniteRowTransfer
