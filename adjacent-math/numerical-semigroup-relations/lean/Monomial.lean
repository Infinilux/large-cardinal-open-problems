import Ordinary

namespace TangentCone.Generators
variable {e : Nat} (S : Generators e)

/-- Basis multiplication in the associated graded monomial model.
None is zero; some s is the surviving class in degree ord(s). -/
def monMul (a b : Nat) : Option Nat :=
  if S.ord (a+b)=S.ord a+S.ord b then some (a+b) else none

def mulOption (a b : Option Nat) : Option Nat :=
  a.bind fun i => b.bind fun j => S.monMul i j

theorem ord_zero : S.ord 0=0 := by
  obtain ⟨w,hw,he⟩ := S.ord_witness S.rep_zero
  have h := S.length_le_weight w
  omega

theorem monMul_comm (a b : Nat) : S.monMul a b=S.monMul b a := by
  unfold monMul
  rw [Nat.add_comm a b,Nat.add_comm (S.ord a) (S.ord b)]

theorem monMul_unit (a : Nat) : S.monMul 0 a=some a := by
  simp [monMul,S.ord_zero]

theorem monMul_assoc {a b c : Nat}
    (ha : S.Representable a) (hb : S.Representable b) (hc : S.Representable c) :
    S.mulOption (S.monMul a b) (some c)=S.mulOption (some a) (S.monMul b c) := by
  have hab := S.ord_add ha hb
  have hbc := S.ord_add hb hc
  have habc := S.ord_add (S.rep_add ha hb) hc
  have habc' := S.ord_add ha (S.rep_add hb hc)
  rw [← Nat.add_assoc] at habc'
  by_cases htotal : S.ord (a+b+c)=S.ord a+S.ord b+S.ord c
  · have h₁ : S.ord (a+b)=S.ord a+S.ord b := by omega
    have h₂ : S.ord (b+c)=S.ord b+S.ord c := by omega
    have h₃ : S.ord (a+b+c)=S.ord (a+b)+S.ord c := by omega
    have h₄ : S.ord (a+(b+c))=S.ord a+S.ord (b+c) := by rw [← Nat.add_assoc]; omega
    simp [mulOption,monMul,h₁,h₂,h₄,Nat.add_assoc]
  · have hl : S.mulOption (S.monMul a b) (some c)=none := by
      by_cases h : S.ord (a+b)=S.ord a+S.ord b
      · have h' : S.ord (a+b+c)≠S.ord (a+b)+S.ord c := by omega
        simp [mulOption,monMul,h,htotal] 
      · simp [mulOption,monMul,h]
    have hr : S.mulOption (some a) (S.monMul b c)=none := by
      by_cases h : S.ord (b+c)=S.ord b+S.ord c
      · have h' : S.ord (a+(b+c))≠S.ord a+S.ord (b+c) := by rw [← Nat.add_assoc]; omega
        simp [mulOption,monMul,h]
        rw [← Nat.add_assoc,← Nat.add_assoc]
        exact htotal
      · simp [mulOption,monMul,h]
    rw [hl,hr]

/-- Every nonzero basis product stays in the semigroup and adds both
gradings. Zero products are precisely jumps in the order filtration. -/
theorem monMul_degree {a b c : Nat} (ha : S.Representable a) (hb : S.Representable b)
    (h : S.monMul a b=some c) :
    S.Representable c ∧ c=a+b ∧ S.ord c=S.ord a+S.ord b := by
  unfold monMul at h
  split at h
  · have he := Option.some.inj h
    subst c
    exact ⟨S.rep_add ha hb,rfl,by assumption⟩
  · contradiction

def Minimal : Prop := ∀ i,∀ w : Word e,S.weight w=S.g i → w.length≤1

theorem ord_generator (hm : S.Minimal) (i : Fin (e+1)) : S.ord (S.g i)=1 := by
  obtain ⟨w,hw,he⟩ := S.ord_witness (S.rep_gen i)
  have h₁ := hm i w hw
  have h₂ := S.ord_upper (s := S.g i) [i] (by simp [weight])
  simp at h₂
  omega

theorem variable_eq_monMul (hm : S.Minimal) (i : Fin (e+1)) (s : Nat) :
    S.variableAction i s=S.monMul s (S.g i) := by
  unfold variableAction monMul
  rw [S.ord_generator hm i]

/-- A formula for the finite cochain matrix rank computation. We package
the proved concrete consequences, rather than assuming a Betti formula:
the external standard Koszul resolution identifies its homology as Tor,
and ordinary finite-dimensional duality gives equal homology/cohomology
dimensions. -/
theorem tangent_cone_bidegree_core (hn : S.Numerical) (s d : Nat) :
    (∀ w,S.wedgeGood s d w ↔ S.active s d w.face ∧ w=S.wedgeOfFace s w.face) ∧
    (∀ F,S.active s d F →
      (S.koszulBoundary (S.wedgeOfFace s F)).map (fun t => (t.1,t.2.face))=S.relativeBoundary s d F) ∧
    (∀ F,S.active s d F → S.m*d≤s ∧ s≤S.maxGen*d) ∧
    (S.cutoff≤s → ∀ {R : Type} [Lean.Grind.IntModule R] (f : Cochain e R),
      S.supported s d f → (∀ F,S.coboundary s d f F=0) →
      ∃ g,S.supported s d g ∧ S.coboundary s d g=f) :=
  ⟨fun _ => S.wedge_good_iff,
    fun _ h => S.koszul_relative_boundary h,
    fun _ h => S.active_bounds h,
    fun hs _R _ _f hf hc => S.cutoff_cocycle_exact hn hs hf hc⟩

#print axioms monMul_assoc
#print axioms tangent_cone_bidegree_core

/-- Filtration faces are exactly the subsets of a factorization support
whose factorization length reaches d. The complement word is explicit. -/
theorem filtration_factorization (s d : Nat) (F : Face e) :
    S.delta s d F ↔ valid F ∧ ∃ w : Word e,
      S.weight (F++w)=s ∧ d≤F.length+w.length := by
  constructor
  · rintro ⟨hv,hw,hr,hν⟩
    obtain ⟨w,he,hl⟩ := S.ord_witness hr
    refine ⟨hv,w,?_,?_⟩
    · rw [S.weight_append,he]; omega
    · unfold nu at hν; omega
  · rintro ⟨hv,w,he,hl⟩
    rw [S.weight_append] at he
    have hw : S.weight w=s-S.weight F := by omega
    have ho := S.ord_upper w hw
    exact ⟨hv,by omega,⟨w,hw⟩,by unfold nu; omega⟩

open Lean.Grind Std in
def homogeneous {R : Type} [IntModule R] (i : Nat) (f : Cochain e R) : Prop :=
  ∀ F,F.length≠i → f F=0

open Lean.Grind Std in
theorem cutoff_homogeneous_exact {R : Type} [IntModule R]
    {s d i : Nat} (hn : S.Numerical) (hs : S.cutoff≤s)
    {f : Cochain e R} (hf : S.supported s d f) (hdeg : homogeneous i f)
    (hc : ∀ F,S.coboundary s d f F=0) :
    ∃ g,S.supported s d g ∧ S.coboundary s d g=f ∧
      ∀ F,F.length+1≠i → g F=0 := by
  refine ⟨coneH f,S.coneH_supported hn hs hf,?_,?_⟩
  · funext F
    have hh := S.cutoff_contraction hn hs hf F
    rw [show S.coboundary s d f=(fun _ => 0) from funext hc] at hh
    have he : coneH (fun _ : Face e => (0:R)) F=0 := by unfold coneH; split <;> rfl
    rw [he] at hh; grind
  · intro F hF
    by_cases h : (0:Fin (e+1))∈F
    · exact coneH_of_mem f F h
    · rw [coneH_of_not_mem f F h]
      exact hdeg (0::F) hF

#print axioms filtration_factorization
#print axioms cutoff_homogeneous_exact
end TangentCone.Generators
