import LinearCohomology

namespace TangentCone
open Lean.Grind Std
variable {V R : Type} [DecidableEq V] [IntModule R]

/-- Augmented cochains on the simplex of sublists of an ordered
vertex list. In a polynomial Koszul multidegree this list consists
exactly of indices with positive exponent. -/
def simplexSupported (L : List V) (f : List V → R) : Prop :=
  ∀ F,¬F.Sublist L → f F=0

noncomputable def simplexD (L : List V) (f : List V → R) : List V → R := by
  classical
  exact fun F => if F.Sublist L then boundaryEval F f else 0

def simplexH (v : V) (f : List V → R) : List V → R :=
  fun F => if v∈F then 0 else f (v::F)

omit [DecidableEq V] in
theorem simplex_head {v : V} {L F : List V} (hn : v∉L)
    (hF : F.Sublist (v::L)) (h : v∈F) :
    ∃ U,F=v::U ∧ v∉U := by
  rcases List.sublist_cons_iff.mp hF with he | ⟨U,rfl,he⟩
  · exact False.elim (hn (he.subset h))
  · exact ⟨U,rfl,fun h => hn (he.subset h)⟩

omit [DecidableEq V] in
theorem simplex_prepend {v : V} {L F : List V} (hF : F.Sublist (v::L)) (h : v∉F) :
    (v::F).Sublist (v::L) := by
  rcases List.sublist_cons_iff.mp hF with he | ⟨U,rfl,_⟩
  · exact .cons_cons v he
  · simp at h

theorem simplex_contraction (v : V) (L : List V) (hn : v∉L)
    {f : List V → R} (hf : simplexSupported (v::L) f) :
    simplexSupported (v::L) (simplexH v f) ∧
      ∀ F,simplexD (v::L) (simplexH v f) F+
        simplexH v (simplexD (v::L) f) F=f F := by
  classical
  have hs : simplexSupported (v::L) (simplexH v f) := by
    intro F hF
    by_cases h : v∈F
    · simp [simplexH,h]
    · simp only [simplexH,h,ite_false]
      exact hf _ (fun he => hF ((List.sublist_cons_self v F).trans he))
  refine ⟨hs,?_⟩
  intro F
  by_cases hF : F.Sublist (v::L)
  · simp only [simplexD,hF,ite_true]
    by_cases h : v∈F
    · obtain ⟨U,rfl,hu⟩ := simplex_head hn hF h
      simp only [simplexH,List.mem_cons,true_or,ite_true,boundaryEval]
      rw [boundaryEval_zero]
      simp [hu]; grind
    · have hpre := simplex_prepend hF h
      simp only [simplexH,h,ite_false]
      rw [simplexD,ite_eq_left hpre]
      have he : boundaryEval F (simplexH v f)=boundaryEval F (fun U => f (v::U)) := by
        apply boundaryEval_congr
        intro U hU
        simp [simplexH,show v∉U from fun h' => h (hU.subset h')]
      change boundaryEval F (simplexH v f)+(f F-boundaryEval F (fun U => f (v::U)))=f F
      rw [he]; grind
  · have he : simplexH v (simplexD (v::L) f) F=0 := by
      by_cases h : v∈F
      · simp [simplexH,h]
      · have hn' : ¬ (v::F).Sublist (v::L) := fun hp => hF ((List.sublist_cons_self v F).trans hp)
        simp [simplexH,h,simplexD,hn']
    rw [he,hf F hF]
    simp [simplexD,hF]; grind

/-- Every cocycle of a nonempty simplex has an explicit primitive. -/
theorem simplex_exact {L : List V} (h : L≠[]) (hn : L.Nodup)
    {f : List V → R} (hf : simplexSupported L f) (hc : ∀ F,simplexD L f F=0) :
    ∃ g,simplexSupported L g ∧ simplexD L g=f := by
  cases L with
  | nil => contradiction
  | cons v L =>
    obtain ⟨hs,he⟩ := simplex_contraction v L (List.nodup_cons.mp hn).1 hf
    refine ⟨simplexH v f,hs,?_⟩
    funext F
    have hz : simplexH v (simplexD (v::L) f) F=0 := by simp [simplexH,hc]
    have hh := he F
    rw [hz] at hh
    grind

namespace Generators
variable {e : Nat}

abbrev Exponent (e : Nat) := Fin (e+1) → Nat

def positiveSupport (a : Exponent e) : Face e :=
  (List.finRange (e+1)).filter fun j => decide (a j>0)

theorem positive_face_iff (a : Exponent e) (F : Face e) :
    F.Sublist (positiveSupport a) ↔ valid F ∧ ∀ j,j∈F → a j>0 := by
  constructor
  · intro h
    refine ⟨h.trans List.filter_sublist,?_⟩
    intro j hj
    exact decide_eq_true_eq.mp (List.mem_filter.mp (h.subset hj)).2
  · rintro ⟨hv,ha⟩
    unfold positiveSupport
    have he : (F.filter fun j => decide (a j>0))=F :=
      List.filter_eq_self.mpr (fun j hj => decide_eq_true_eq.mpr (ha j hj))
    rw [← he]
    exact hv.filter _

def wedgeExponent (r : Exponent e) (F : Face e) : Exponent e :=
  fun j => r j+if j∈F then 1 else 0

def residualExponent (a : Exponent e) (F : Face e) : Exponent e :=
  fun j => a j-(if j∈F then 1 else 0)

theorem polynomial_wedge_iff (a r : Exponent e) (F : Face e) :
    (valid F ∧ wedgeExponent r F=a) ↔
      F.Sublist (positiveSupport a) ∧ r=residualExponent a F := by
  rw [positive_face_iff]
  constructor
  · rintro ⟨hv,h⟩
    have he j := congrFun h j
    refine ⟨⟨hv,?_⟩,?_⟩
    · intro j hj
      have hh := he j
      simp [wedgeExponent,hj] at hh
      omega
    · funext j
      have hh := he j
      dsimp [wedgeExponent,residualExponent] at *
      omega
  · rintro ⟨⟨hv,ha⟩,rfl⟩
    refine ⟨hv,?_⟩
    funext j
    by_cases hj : j∈F
    · have hh := ha j hj
      simp [wedgeExponent,residualExponent,hj]; omega
    · simp [wedgeExponent,residualExponent,hj]

/-- In any nonzero polynomial monomial multidegree the dual Koszul
component is the augmented simplex of the positive support. It is
exact by the explicit cone homotopy, without assuming regularity. -/
theorem polynomial_koszul_exact (a : Exponent e) (h : ∃ j,a j>0)
    {f : Cochain e R} (hf : simplexSupported (positiveSupport a) f)
    (hc : ∀ F,simplexD (positiveSupport a) f F=0) :
    ∃ g,simplexSupported (positiveSupport a) g ∧
      simplexD (positiveSupport a) g=f := by
  obtain ⟨j,hj⟩ := h
  have hm : j∈positiveSupport a :=
    List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true_eq.mpr hj⟩
  apply simplex_exact (fun h => by unfold positiveSupport at hm; rw [h] at hm; contradiction)
    (List.filter_sublist.nodup (List.nodup_finRange _)) hf hc

def multiplyVariable (r : Exponent e) (j : Fin (e+1)) : Exponent e :=
  fun k => r k+if k=j then 1 else 0

/-- Multiplication by the deleted variable in the polynomial Koszul
differential changes the residual exponent exactly as deleting its
wedge coordinate requires. -/
theorem polynomial_delete {a : Exponent e} {F : Face e}
    (hF : F.Sublist (positiveSupport a)) {t : DeleteTerm (Fin (e+1))}
    (ht : t∈deletions F) :
    multiplyVariable (residualExponent a F) t.vertex=residualExponent a t.rest ∧
      t.rest.Sublist (positiveSupport a) := by
  have hs := (deletion_sublist ht).trans hF
  have hv := (positive_face_iff a F).mp hF
  have hn := hv.1.nodup (List.nodup_finRange _)
  obtain ⟨u,v,hu,hr⟩ := deletion_split ht
  rw [hu] at hn
  have hh := List.nodup_append.mp hn
  have hm : t.vertex∉u++v := by
    intro he
    rcases List.mem_append.mp he with he | he
    · exact hh.2.2 _ he _ (by simp) rfl
    · exact (List.nodup_cons.mp hh.2.1).1 he
  refine ⟨?_,hs⟩
  funext k
  by_cases hk : k=t.vertex
  · subst k
    have hmF : t.vertex∈F := by simp [hu]
    have ha := hv.2 _ hmF
    simp [multiplyVariable,residualExponent,hmF,hr,hm]
    omega
  · have he : k∈F ↔ k∈t.rest := by simp [hu,hr,hk]
    by_cases h : k∈t.rest
    · simp [multiplyVariable,residualExponent,hk,h,he.mpr h]
    · have hnF : k∉F := fun hF => h (he.mp hF)
      simp [multiplyVariable,residualExponent,hk,h,hnF]

/-- Polynomial Koszul wedge basis: the actual signed deletion matrix,
with variable multiplication rather than a posited matrix. -/
def polynomialBoundary (r : Exponent e) (F : Face e) :
    List (Int×(Exponent e×Face e)) :=
  (deletions F).map fun t => (t.sign,multiplyVariable r t.vertex,t.rest)

theorem polynomial_boundary_matrix {a : Exponent e} {F : Face e}
    (hF : F.Sublist (positiveSupport a)) :
    polynomialBoundary (residualExponent a F) F=
      (deletions F).map (fun t => (t.sign,residualExponent a t.rest,t.rest)) := by
  unfold polynomialBoundary
  apply List.map_congr_left
  intro t ht
  rw [(polynomial_delete hF ht).1]

/-- At zero multidegree, only the empty wedge and the scalar monomial
survive, as required by the augmentation to the coefficient field. -/
theorem polynomial_zero_multidegree (r : Exponent e) (F : Face e) :
    valid F ∧ wedgeExponent r F=(fun _ => 0) ↔ F=[] ∧ r=(fun _ => 0) := by
  rw [polynomial_wedge_iff]
  have he : positiveSupport (fun _ : Fin (e+1) => 0)=[] := by
    unfold positiveSupport
    apply List.filter_eq_nil_iff.mpr
    simp
  rw [he]
  constructor
  · rintro ⟨hF,rfl⟩
    have h : F=[] := by exact List.sublist_nil.mp hF
    subst F
    exact ⟨rfl,by funext j; simp [residualExponent]⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨List.Sublist.refl _,by funext j; simp [residualExponent]⟩

#print axioms polynomial_wedge_iff
#print axioms polynomial_koszul_exact
#print axioms polynomial_boundary_matrix
#print axioms polynomial_zero_multidegree
end Generators
end TangentCone
