import KYSyntacticRankedReach
import KYFiniteOrbitDomainCode

set_option Elab.async false
set_option maxHeartbeats 1400000

/-! Exact orbit roots and hereditary symmetry over arbitrary ZF models.
The existing ranked guard is used literally, even when the model's own
child relation is not externally well-founded. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction CanonicalDecoder GroundHS GroundDischarge
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def rootSplitAt {n : ℕ} (root x Q : Fin n) : Formula n :=
  Axioms.disj (.eq x root)
    (.ex ((childAt root.succ 0 Q.succ).and (reachAt 0 x.succ Q.succ)))

theorem realize_rootSplitAt {n : ℕ} (root x Q : Fin n) (ρ : Fin n → A) :
    realize R (rootSplitAt root x Q) ρ ↔
      ρ x=ρ root ∨ ∃ b, child R M (ρ Q) b (ρ root) ∧ RankedReach R M (ρ Q) b (ρ x) := by
  simp only [rootSplitAt,Axioms.realize_disj,realize,realize_childAt_any R M,realize_reachAt_any R M]
  rfl

/-- All descendants of a new root are the root itself or a descendant
of an actual immediate child. A single owned Separation set suffices. -/
theorem rankedReach_split {Q a x : A} (h : RankedReach R M Q a x) :
    x=a ∨ ∃ b, child R M Q b a ∧ RankedReach R M Q b x := by
  obtain ⟨d,hd,ha,_⟩ := childCover_of_ZF R M Q a a
  let ϕ : InternalZF.Def R (fun z => z=a ∨ ∃ b, child R M Q b a ∧ RankedReach R M Q b z) :=
    ⟨2,rootSplitAt 1 0 2,![a,Q],fun z =>
      realize_rootSplitAt R M 1 0 2 (extend z ![a,Q])⟩
  let o := InternalZF.sep R M d ϕ
  have hao : R a o := (mem_sep R M d ϕ a).mpr ⟨ha,.inl rfl⟩
  have hclosed : ChildClosed R M Q o := by
    intro y hy z hz
    obtain ⟨hyd,hCases⟩ := (mem_sep R M d ϕ y).mp hy
    refine (mem_sep R M d ϕ z).mpr ⟨hd y hyd z hz,?_⟩
    rcases hCases with he | ⟨b,hb,hreach⟩
    · exact .inr ⟨z,he ▸ hz,rankedReach_self R M Q z⟩
    · exact .inr ⟨b,hb,rankedReach_child R M hreach hz⟩
  exact ((mem_sep R M d ϕ x).mp (rankedReach_mem_closed R M h hao hclosed)).2

theorem closedHS_of_children {x Q G I C A₁ Z : A}
    (hroot : LocalNameOK R x Q G I C A₁ Z)
    (hchild : ∀ y, child R M Q y x → ClosedHS R M y Q G I C A₁ Z) :
    ClosedHS R M x Q G I C A₁ Z := by
  apply (closedHS_iff_every_internal_descendant R M x Q G I C A₁ Z).mpr
  intro y hy
  have hr := (rankedReach_iff_every_owned_closed R M Q x y).mpr hy
  rcases rankedReach_split R M hr with he | ⟨b,hb,hby⟩
  · exact he.symm ▸ hroot
  · exact (closedHS_iff_every_internal_descendant R M b Q G I C A₁ Z).mp
      (hchild b hb) y ((rankedReach_iff_every_owned_closed R M Q b y).mp hby)

def OrbitCell {n : ℕ} (φ : Formula (n+3)) (ρ : Fin n → A) (G Ω y : A) : Prop :=
  ∃ i g, R i Ω ∧ R g G ∧ realize R φ (extend y (extend g (extend i ρ)))

def OrbitRoot {n : ℕ} (φ : Formula (n+3)) (ρ : Fin n → A) (G Ω top x : A) : Prop :=
  ∀ p, R p x ↔ ∃ y, OrbitCell R φ ρ G Ω y ∧ p=pair R M top y

theorem exists_orbitRoot {n : ℕ} (φ : Formula (n+3)) (ρ : Fin n → A) (G Ω top : A)
    (htotal : ∀ i, R i Ω → ∀ g, R g G → ∃! y,
      realize R φ (extend y (extend g (extend i ρ)))) :
    ∃ x, OrbitRoot R M φ ρ G Ω top x := by
  obtain ⟨x,hx⟩ := FiniteRowTransfer.exists_owned_orbit_root R M φ ρ G Ω top htotal
  have hPair (p y : A) : FiniteRowTransfer.NativePair R p top y ↔ p=pair R M top y :=
    (FiniteRowTransfer.realize_pair R 0 1 2 (![p,top,y] : Fin 3 → A)).symm.trans
      (realize_pairAt_any R M 0 1 2 ![p,top,y])
  refine ⟨x,fun p => (hx p).trans ?_⟩
  constructor
  · rintro ⟨i,g,y,hi,hg,he,hp⟩
    exact ⟨y,⟨i,g,hi,hg,he⟩,(hPair p y).mp hp⟩
  · rintro ⟨y,⟨i,g,hi,hg,he⟩,hp⟩
    exact ⟨i,g,y,hi,hg,he,(hPair p y).mpr hp⟩

theorem orbitRoot_entry_iff {n : ℕ} {φ : Formula (n+3)} {ρ : Fin n → A}
    {G Ω top x : A} (hx : OrbitRoot R M φ ρ G Ω top x) (q y : A) :
    R (pair R M q y) x ↔ q=top ∧ OrbitCell R φ ρ G Ω y := by
  constructor
  · intro h
    obtain ⟨z,hz,hpair⟩ := (hx _).mp h
    obtain ⟨htop,he⟩ := pair_inj R M hpair
    exact ⟨htop,he.symm ▸ hz⟩
  · rintro ⟨rfl,hy⟩
    exact (hx _).mpr ⟨y,hy,rfl⟩

theorem orbitRoot_guard {n : ℕ} {φ : Formula (n+3)} {ρ : Fin n → A}
    {Q G Ω top x I C A₁ Z : A}
    (hx : OrbitRoot R M φ ρ G Ω top x) (ht : R top Q)
    (hroot : realize R (uniformSymAt 0 1 2 3 4 5 6) (![x,Q,G,I,C,A₁,Z] : Fin 7 → A))
    (hterm : ∀ y, OrbitCell R φ ρ G Ω y → ClosedHS R M y Q G I C A₁ Z) :
    realize R (admittedHSAt 0 1 2 3 4 5 6) (![x,Q,G,I,C,A₁,Z] : Fin 7 → A) := by
  apply (realize_admittedHSAt_any R M 0 1 2 3 4 5 6
    (![x,Q,G,I,C,A₁,Z] : Fin 7 → A)).mpr
  apply closedHS_of_children R M
  · refine ⟨?_,hroot⟩
    simp only [rootLabelledAt,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairAt_any R M]
    intro p hp
    obtain ⟨y,_,he⟩ := (hx p).mp hp
    exact ⟨top,ht,y,he⟩
  · intro y hy
    obtain ⟨q,_,h⟩ := hy
    exact hterm y ((orbitRoot_entry_iff R M hx q y).mp h).2

#print axioms rankedReach_split
#print axioms orbitRoot_guard
end KaragilaYuan.SyntacticForcingModel.InternalAtomic
