import Relative

namespace TangentCone
open Lean.Grind Std
variable {V R : Type} [IntModule R]

/-- The explicit vertex map commutes with the ordinary signed boundary. -/
theorem boundaryEval_map {W : Type} (f : V → W) (F : List V) (c : List W → R) :
    boundaryEval (F.map f) c=boundaryEval F (fun U => c (U.map f)) := by
  induction F generalizing c with
  | nil => rfl
  | cons a F ih => simp only [List.map_cons,boundaryEval,ih]

namespace Generators
variable {e : Nat} (S : Generators e) {R : Type} [IntModule R]

/-- Actual augmented simplicial union Δ_{s,d} ∪ (apex * Δ_{s,d+1}).
The fresh apex is none, ordered first. In the void case no cone faces
are admitted, including the apex itself. -/
def ordinaryFace (s d : Nat) (F : List (Option (Fin (e+1)))) : Prop :=
  (∃ U : Face e,S.delta s d U ∧ F=U.map some) ∨
    (∃ U : Face e,S.delta s (d+1) U ∧ F=none::U.map some)

omit S in
theorem ordinary_base_boundary (F : Face e) (c : List (Option (Fin (e+1))) → R) :
    boundaryEval (F.map some) c=boundaryEval F (fun U => c (U.map some)) :=
  boundaryEval_map some F c

omit S in
theorem ordinary_cone_boundary (F : Face e) (c : List (Option (Fin (e+1))) → R) :
    boundaryEval (none::F.map some) c=c (F.map some)-boundaryEval F (fun U => c (none::U.map some)) := by
  simp only [boundaryEval,boundaryEval_map]

def deltaSupported (s d : Nat) (f : Cochain e R) : Prop :=
  ∀ F,¬ S.delta s d F → f F=0

noncomputable def deltaMask (s d : Nat) (f : Cochain e R) : Cochain e R := by
  classical
  exact fun F => if S.delta s d F then f F else 0

theorem deltaMask_supported (s d : Nat) (f : Cochain e R) :
    S.deltaSupported s d (S.deltaMask s d f) := by intro F h; simp [deltaMask,h]

theorem deltaMask_at {s d : Nat} (f : Cochain e R) {F : Face e} (hF : S.delta s d F) :
    S.deltaMask s d f F=f F := by simp [deltaMask,hF]

theorem mask_boundary_at {s d : Nat} {F : Face e} (hF : S.delta s d F) (f : Cochain e R) :
    boundaryEval F (S.deltaMask s d f)=boundaryEval F f := by
  apply boundaryEval_congr
  intro U hu
  exact S.deltaMask_at f (S.delta_down hu hF)

theorem active_delta_supported {s d : Nat} {f : Cochain e R} (hf : S.supported s d f) :
    S.deltaSupported s d f := fun F hF => hf F (fun h => hF ((S.active_relative s d F).mp h).1)

/-- Coordinates of an ordinary augmented cochain on the base and cone.
These are the actual coefficients on the two disjoint face forms. -/
structure OrdinaryCochain (s d : Nat) (S : Generators e) (R : Type) [IntModule R] where
  base : Cochain e R
  cone : Cochain e R
  base_support : S.deltaSupported s d base
  cone_support : S.deltaSupported s (d+1) cone

def ordinaryClosed {s d : Nat} (c : OrdinaryCochain s d S R) : Prop :=
  (∀ F,S.delta s d F → boundaryEval F c.base=0) ∧
  (∀ F,S.delta s (d+1) F → c.base F-boundaryEval F c.cone=0)

def ordinaryExact {s d : Nat} (c : OrdinaryCochain s d S R) : Prop :=
  ∃ a : OrdinaryCochain s d S R,
    (∀ F,S.delta s d F → c.base F=boundaryEval F a.base) ∧
    (∀ F,S.delta s (d+1) F → c.cone F=a.base F-boundaryEval F a.cone)

def includeRelative {s d : Nat} (f : Cochain e R) (hf : S.supported s d f) :
    OrdinaryCochain s d S R :=
  ⟨f,fun _ => 0,S.active_delta_supported hf,fun _ _ => rfl⟩

theorem relative_closed_on_outer {s d : Nat} {f : Cochain e R}
    (hf : S.supported s d f) (hc : ∀ F,S.coboundary s d f F=0) :
    ∀ F,S.delta s d F → boundaryEval F f=0 := by
  intro F hF
  by_cases h : S.delta s (d+1) F
  · exact S.inner_boundary_zero hf h
  · rw [← S.coboundary_at ((S.active_relative s d F).mpr ⟨hF,h⟩) hf]
    exact hc F

theorem inclusion_closed {s d : Nat} {f : Cochain e R}
    (hf : S.supported s d f) (hc : ∀ F,S.coboundary s d f F=0) :
    S.ordinaryClosed (S.includeRelative f hf) := by
  refine ⟨S.relative_closed_on_outer hf hc,?_⟩
  intro F hF
  have he : f F=0 := hf F (fun h => ((S.active_relative s d F).mp h).2 hF)
  change f F-boundaryEval F (fun _ => (0:R))=0
  rw [he,boundaryEval_zero]; grind

noncomputable def toRelative {s d : Nat} (c : OrdinaryCochain s d S R) : Cochain e R :=
  S.deltaMask s d (fun F => c.base F-boundaryEval F c.cone)

theorem toRelative_supported {s d : Nat} (c : OrdinaryCochain s d S R)
    (h : S.ordinaryClosed c) : S.supported s d (S.toRelative c) := by
  intro F hn
  by_cases hF : S.delta s d F
  · have hi : S.delta s (d+1) F := by
      by_cases he : S.delta s (d+1) F
      · exact he
      · exact False.elim (hn ((S.active_relative s d F).mpr ⟨hF,he⟩))
    unfold toRelative
    rw [S.deltaMask_at _ hF]
    exact h.2 F hi
  · exact S.deltaMask_supported _ _ _ F hF

theorem toRelative_closed {s d : Nat} (c : OrdinaryCochain s d S R)
    (h : S.ordinaryClosed c) : ∀ F,S.coboundary s d (S.toRelative c) F=0 := by
  intro F
  by_cases hF : S.active s d F
  · rw [S.coboundary_at hF (S.toRelative_supported c h)]
    unfold toRelative
    have ho := ((S.active_relative s d F).mp hF).1
    rw [S.mask_boundary_at ho,boundaryEval_sub,boundaryEval_squared,h.1 F ho]
    grind
  · exact S.coboundary_supported _ _ _ _ hF

/-- Any ordinary cocycle is equivalent to its included relative cocycle:
their difference is the coboundary of (cone-coordinates,0).
This is the direct cone-attachment homology comparison without assuming
a long exact sequence. -/
theorem ordinary_class_surjective {s d : Nat} (c : OrdinaryCochain s d S R)
    (h : S.ordinaryClosed c) :
    ∃ f : Cochain e R, ∃ hf : S.supported s d f,
      (∀ F,S.coboundary s d f F=0) ∧
      S.ordinaryExact ⟨fun F => c.base F-f F,c.cone,
        by
          intro F hF
          change c.base F-f F=0
          rw [c.base_support F hF,S.active_delta_supported hf F hF]; grind,
        c.cone_support⟩ := by
  let f := S.toRelative c
  have hf := S.toRelative_supported c h
  refine ⟨f,hf,S.toRelative_closed c h,?_⟩
  refine ⟨⟨c.cone,fun _ => 0,fun F hF =>
    c.cone_support F (fun hh => hF (S.delta_nested hh)),fun _ _ => rfl⟩,?_⟩
  constructor
  · intro F hF
    change c.base F-S.toRelative c F=boundaryEval F c.cone
    unfold toRelative
    rw [S.deltaMask_at _ hF]
    grind
  · intro F hF; change c.cone F=c.cone F-boundaryEval F (fun _ => (0:R))
    rw [boundaryEval_zero]; grind

/-- Conversely, if an included relative cochain becomes an ordinary
coboundary, it was already a relative coboundary. -/
theorem ordinary_class_injective {s d : Nat} {f : Cochain e R} (hf : S.supported s d f)
    (h : S.ordinaryExact (S.includeRelative f hf)) :
    ∃ g,S.supported s d g ∧ S.coboundary s d g=f := by
  obtain ⟨a,hbase,hcone⟩ := h
  let g := S.toRelative a
  have hga : S.supported s d g := by
    intro F hn
    by_cases hF : S.delta s d F
    · have hi : S.delta s (d+1) F := by
        by_cases hh : S.delta s (d+1) F
        · exact hh
        · exact False.elim (hn ((S.active_relative s d F).mpr ⟨hF,hh⟩))
      dsimp [g,toRelative]
      rw [S.deltaMask_at _ hF]
      exact (hcone F hi).symm
    · exact S.deltaMask_supported _ _ _ F hF
  refine ⟨g,hga,?_⟩
  funext F
  by_cases hF : S.active s d F
  · have ho := ((S.active_relative s d F).mp hF).1
    rw [S.coboundary_at hF hga]
    dsimp [g,toRelative]
    rw [S.mask_boundary_at ho,boundaryEval_sub,boundaryEval_squared]
    have hh := hbase F ho
    change f F=boundaryEval F a.base at hh
    grind
  · rw [S.coboundary_supported s d g F hF,hf F hF]

#print axioms ordinary_class_surjective
#print axioms ordinary_class_injective
end Generators
end TangentCone
