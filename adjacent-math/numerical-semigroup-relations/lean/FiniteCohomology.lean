import PolynomialKoszul

namespace TangentCone.Generators
open Lean.Grind Std
variable {e : Nat} (S : Generators e) {R : Type} [IntModule R] {s d i : Nat}

def zeroRelative : RelativeCycle s d i S R :=
  ⟨fun _ => 0,fun _ _ => rfl,fun _ _ => rfl,fun F =>
    congrFun S.coboundary_zero F⟩

theorem relativeH_trivial {h : ∀ a : RelativeCycle s d i S R,
    S.RelativeExact (s:=s) (d:=d) a.val} :
    ∀ a : RelativeH s d i S R,a=Quotient.mk _ S.zeroRelative := by
  intro a
  induction a using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    change S.RelativeExact (s:=s) (d:=d) (fun F => a.val F-(S.zeroRelative (s:=s) (d:=d) (i:=i)).val F)
    have he : (fun F => a.val F-(S.zeroRelative (s:=s) (d:=d) (i:=i)).val F)=a.val := by
      funext F; change a.val F-0=a.val F; grind
    rw [he]
    exact h a

theorem cutoff_relativeH_trivial (hn : S.Numerical) (hs : S.cutoff≤s) :
    ∀ a : RelativeH s d i S R,a=Quotient.mk _ S.zeroRelative :=
  S.relativeH_trivial (h:=fun a => S.cutoff_cocycle_exact hn hs a.support a.closed)

theorem cutoff_ordinaryH_trivial (hn : S.Numerical) (hs : S.cutoff≤s) :
    ∀ a b : OrdinaryH s d i S R,a=b := by
  intro a b
  have h := S.cutoff_relativeH_trivial (R:=R) (i:=i) (d:=d) hn hs
  have he := (h (S.projectH a)).trans (h (S.projectH b)).symm
  have hinv := (S.cohomology_inverse (R:=R) (i:=i) (s:=s) (d:=d)).2
  rw [← hinv a,← hinv b,he]

theorem grading_empty_trivial (h : ∀ F : Face e,S.active s d F → F.length≠i) :
    ∀ a : RelativeH s d i S R,a=Quotient.mk _ S.zeroRelative := by
  apply S.relativeH_trivial
  intro a
  have he : a.val=(fun _ => 0) := by
    funext F
    by_cases hF : S.active s d F
    · exact a.degree F (h F hF)
    · exact a.support F hF
  rw [he]
  exact S.relativeExact_zero

theorem degree_range_trivial (h : s<S.m*d ∨ S.maxGen*d<s ∨ e+1<i) :
    ∀ a b : OrdinaryH s d i S R,a=b := by
  have hn : ∀ F : Face e,S.active s d F → F.length≠i := by
    intro F hF he
    have hb := S.active_bounds hF
    have hl := hF.1.length_le
    simp at hl
    omega
  have ht := S.grading_empty_trivial (R:=R) hn
  intro a b
  have hh := (ht (S.projectH a)).trans (ht (S.projectH b)).symm
  have hinv := (S.cohomology_inverse (R:=R) (i:=i) (s:=s) (d:=d)).2
  rw [← hinv a,← hinv b,hh]

/-- Only the finite list of subsets of the generator indices can carry
nonzero homogeneous coordinates. -/
def allSubfaces : List (Fin (e+1)) → List (Face e)
  | [] => [[]]
  | a::L => allSubfaces L ++ (allSubfaces L).map (List.cons a)

theorem mem_allSubfaces (F : Face e) (L : List (Fin (e+1))) :
    F∈allSubfaces L ↔ F.Sublist L := by
  induction L generalizing F with
  | nil => simp [allSubfaces]
  | cons a L ih =>
    simp only [allSubfaces,List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨r,hr,rfl⟩)
      · exact .inl h
      · exact .inr ⟨r,rfl,hr⟩
    · rintro (h | ⟨r,rfl,hr⟩)
      · exact .inl h
      · exact .inr ⟨r,hr,rfl⟩

theorem allSubfaces_length (L : List (Fin (e+1))) :
    (allSubfaces L).length=2^L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [allSubfaces,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ]
    omega

theorem finite_relative_coordinates (s d i : Nat) (f : RelativeCycle s d i S R) :
    ∀ F,F∉allSubfaces (List.finRange (e+1)) → f.val F=0 := by
  intro F hF
  apply f.support
  intro h
  exact hF ((mem_allSubfaces _ _).mpr h.1)

#print axioms cutoff_ordinaryH_trivial
#print axioms degree_range_trivial
#print axioms finite_relative_coordinates
end TangentCone.Generators
