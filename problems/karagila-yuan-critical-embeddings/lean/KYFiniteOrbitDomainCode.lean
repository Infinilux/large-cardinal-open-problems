import KYFiniteOrbitAmenability

/-! Exact source-ground root code for the set of all translated
selector names. Two honest internal Replacement instances and Union
cover every group element and every internal index, including in
nonstandard models. -/

namespace KYGroundModel.FiniteRowTransfer

open KaragilaYuan.InternalLos
open GroundDischarge GroundOrbit
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop)

def orbitPlace (n : ℕ) : Fin (n+3) → Fin (n+5) :=
  Fin.cases 1 (Fin.cases 0 (Fin.cases 3 (fun j => j.succ.succ.succ.succ.succ)))

/-- Output set, index, group bound, then extra parameters. -/
def fiberAt {n : ℕ} (φ : Formula (n+3)) : Formula (n+3) :=
  Axioms.all (Axioms.equiv (.mem 0 1)
    (.ex ((Formula.mem 0 4).and (relabel (orbitPlace n) φ))))

theorem realize_fiberAt {n : ℕ} (φ : Formula (n+3)) (ρ : Fin n → A) (d i G : A) :
    realize R (fiberAt φ) (extend d (extend i (extend G ρ))) ↔
      ∀ y, R y d ↔ ∃ g, R g G ∧ realize R φ (extend y (extend g (extend i ρ))) := by
  simp only [fiberAt,Axioms.realize_all,Axioms.realize_equiv,realize,realize_relabel]
  apply forall_congr'
  intro y
  apply iff_congr Iff.rfl
  apply exists_congr
  intro g
  have he : extend g (extend y (extend d (extend i (extend G ρ)))) ∘ orbitPlace n =
      extend y (extend g (extend i ρ)) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · exact Fin.cases rfl (fun _ => rfl) j
  rw [he]
  rfl

theorem exists_owned_orbit_cells (M : ZFSyntax.WModelOfZF R)
    {n : ℕ} (φ : Formula (n+3)) (ρ : Fin n → A) (G Ω : A)
    (htotal : ∀ i, R i Ω → ∀ g, R g G → ∃! y,
      realize R φ (extend y (extend g (extend i ρ)))) :
    ∃ S : A, ∀ y, R y S ↔ ∃ i g, R i Ω ∧ R g G ∧
      realize R φ (extend y (extend g (extend i ρ))) := by
  let ψ := fiberAt φ
  have hext := (Axioms.realize_axExtensionality R).mp (M _ .extensionality)
  have outer := (ZFSyntax.realize_axReplacement R ψ (extend G ρ)).mp
    ((ZFSyntax.realize_allClose R (ZFSyntax.axReplacement ψ)).mp (M _ (.replacement ψ)) (extend G ρ))
  obtain ⟨E,hE⟩ := outer Ω (fun i hi => by
    have inner := (ZFSyntax.realize_axReplacement R φ (extend i ρ)).mp
      ((ZFSyntax.realize_allClose R (ZFSyntax.axReplacement φ)).mp (M _ (.replacement φ)) (extend i ρ))
    obtain ⟨d,hd⟩ := inner G (fun g hg => by
      obtain ⟨y,hy,huniq⟩ := htotal i hi g hg
      exact ⟨y,hy,huniq⟩)
    refine ⟨d,(realize_fiberAt R φ ρ d i G).mpr hd,fun e he => ?_⟩
    exact hext e d (fun y => ((realize_fiberAt R φ ρ e i G).mp he y).trans (hd y).symm))
  obtain ⟨S,hS⟩ := union_exists_of_zf R M E
  refine ⟨S,fun y => (hS y).trans ?_⟩
  constructor
  · rintro ⟨d,hd,hy⟩
    obtain ⟨i,hi,hd'⟩ := (hE d).mp hd
    obtain ⟨g,hg,hφ⟩ := ((realize_fiberAt R φ ρ d i G).mp hd' y).mp hy
    exact ⟨i,g,hi,hg,hφ⟩
  · rintro ⟨i,g,hi,hg,hφ⟩
    have inner := (ZFSyntax.realize_axReplacement R φ (extend i ρ)).mp
      ((ZFSyntax.realize_allClose R (ZFSyntax.axReplacement φ)).mp (M _ (.replacement φ)) (extend i ρ))
    obtain ⟨d,hd⟩ := inner G (fun g hg => by
      obtain ⟨y,hy,huniq⟩ := htotal i hi g hg
      exact ⟨y,hy,huniq⟩)
    exact ⟨d,(hE d).mpr ⟨i,hi,(realize_fiberAt R φ ρ d i G).mpr hd⟩,
      (hd y).mpr ⟨g,hg,hφ⟩⟩

/-- Condition first, subname second, in every actual root entry. -/
theorem exists_owned_orbit_root (M : ZFSyntax.WModelOfZF R)
    {n : ℕ} (φ : Formula (n+3)) (ρ : Fin n → A) (G Ω top : A)
    (htotal : ∀ i, R i Ω → ∀ g, R g G → ∃! y,
      realize R φ (extend y (extend g (extend i ρ)))) :
    ∃ X : A, ∀ p, R p X ↔ ∃ i g y, R i Ω ∧ R g G ∧
      realize R φ (extend y (extend g (extend i ρ))) ∧ NativePair R p top y := by
  obtain ⟨S,hS⟩ := exists_owned_orbit_cells R M φ ρ G Ω htotal
  let θ := pairAt (n:=3) 0 2 1
  let params : Fin 1 → A := fun _ => top
  have hRep := (ZFSyntax.realize_axReplacement R θ params).mp
    ((ZFSyntax.realize_allClose R (ZFSyntax.axReplacement θ)).mp (M _ (.replacement θ)) params)
  obtain ⟨X,hX⟩ := hRep S (fun y _ => by
    obtain ⟨p,hp⟩ := nativePair_exists R M top y
    exact ⟨p,(realize_pair R 0 2 1 _).mpr hp,fun q hq =>
      NativePair.unique_code R M ((realize_pair R 0 2 1 _).mp hq) hp⟩)
  refine ⟨X,fun p => (hX p).trans ?_⟩
  constructor
  · rintro ⟨y,hy,hp⟩
    obtain ⟨i,g,hi,hg,hφ⟩ := (hS y).mp hy
    exact ⟨i,g,y,hi,hg,hφ,(realize_pair R 0 2 1 _).mp hp⟩
  · rintro ⟨i,g,y,hi,hg,hφ,hp⟩
    exact ⟨y,(hS y).mpr ⟨i,g,hi,hg,hφ⟩,(realize_pair R 0 2 1 _).mpr hp⟩

#print axioms exists_owned_orbit_root
end KYGroundModel.FiniteRowTransfer
