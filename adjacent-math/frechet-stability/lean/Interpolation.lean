import ArrayEstimate

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
variable [DecidableEq R]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] in
theorem linProduct_at_root (ns : List R) (a : R) (h : a∈ns) : linProduct ns a=0 := by
  induction ns with
  | nil => simp at h
  | cons b ns ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [linProduct]; grind
    · simp only [linProduct,ih h]; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] in
theorem linProduct_nonzero (ns : List R) (a : R) (h : a∉ns) : linProduct ns a≠0 := by
  induction ns with
  | nil => simp [linProduct]; grind
  | cons b ns ih =>
    have hab : a≠b := fun he => h (List.mem_cons.mpr (.inl he))
    have hn : linProduct ns a≠0 := ih (fun he => h (List.mem_cons.mpr (.inr he)))
    simp only [linProduct]; grind

/-- Actual Lagrange basis, with every factor corresponding to a distinct
node other than a. -/
def basis (ns : List R) (a x : R) : R :=
  (linProduct (ns.erase a) a)⁻¹ * linProduct (ns.erase a) x

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem basis_self (ns : List R) (hn : ns.Nodup) (a : R) : basis ns a a=1 := by
  have h := linProduct_nonzero (ns.erase a) a hn.not_mem_erase
  unfold basis
  exact Field.inv_mul_cancel h

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem basis_other (ns : List R) {a b : R} (hb : b∈ns) (hab : b≠a) :
    basis ns a b=0 := by
  have hh := linProduct_at_root (ns.erase a) b ((List.mem_erase_of_ne hab).mpr hb)
  unfold basis; rw [hh]; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem basis_degree (ns : List R) (a h : R) (ha : a∈ns) :
    ∀ x,pureDiff ns.length h (basis ns a) x=0 := by
  have hl := List.length_erase_of_mem ha
  have hp := List.length_pos_of_mem ha
  have he : (ns.erase a).length+1=ns.length := by omega
  have hz := linProduct_zero (ns.erase a) h
  rw [he] at hz
  intro x
  change mixed (List.replicate ns.length h)
    (fun x => (linProduct (ns.erase a) a)⁻¹ * linProduct (ns.erase a) x) x=0
  rw [mixed_mul]
  have hh := hz x
  change mixed (List.replicate ns.length h) (linProduct (ns.erase a)) x=0 at hh
  simp only [hh]; grind

def interpolateAux (ns : List R) (f : R → R) : List R → R → R
  | [] => fun _ => 0
  | a::as => fun x => f a*basis ns a x+interpolateAux ns f as x

def interpolate (ns : List R) (f : R → R) : R → R :=
  interpolateAux ns f ns

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem interpAux_absent (ns as : List R) (f : R → R) (x : R)
    (hn : x∈ns) (h : x∉as) : interpolateAux ns f as x=0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ha : x≠a := fun he => h (List.mem_cons.mpr (.inl he))
    have hs := ih (fun he => h (List.mem_cons.mpr (.inr he)))
    simp only [interpolateAux,basis_other ns hn ha,hs]; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem interpAux_present (ns as : List R) (f : R → R) (x : R)
    (hn : ns.Nodup) (ha : as.Nodup) (hx : x∈ns) (h : x∈as) :
    interpolateAux ns f as x=f x := by
  induction as with
  | nil => simp at h
  | cons a as ih =>
    obtain ⟨hna,hs⟩ := List.nodup_cons.mp ha
    rcases List.mem_cons.mp h with rfl | h
    · simp only [interpolateAux,basis_self ns hn,interpAux_absent ns as f x hx hna]
      grind
    · have hxa : x≠a := fun he => hna (he ▸ h)
      simp only [interpolateAux,basis_other ns hx hxa,ih hs h]
      grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem interpolation_exact (ns : List R) (f : R → R) (hn : ns.Nodup) {x : R} (hx : x∈ns) :
    interpolate ns f x=f x := interpAux_present ns ns f x hn hn hx hx

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem interpAux_degree (ns as : List R) (f : R → R) (h : R)
    (ha : ∀ a∈as,a∈ns) : ∀ x,pureDiff ns.length h (interpolateAux ns f as) x=0 := by
  induction as with
  | nil => intro x; exact congrFun (mixed_zero (List.replicate ns.length h)) x
  | cons a as ih =>
    intro x
    change mixed (List.replicate ns.length h) (fun x => f a*basis ns a x+interpolateAux ns f as x) x=0
    rw [mixed_add,mixed_mul]
    have h₁ := basis_degree ns a h (ha a (by simp)) x
    have h₂ := ih (fun b hb => ha b (by simp [hb])) x
    change mixed (List.replicate ns.length h) (basis ns a) x=0 at h₁
    change mixed (List.replicate ns.length h) (interpolateAux ns f as) x=0 at h₂
    simp only [h₁,h₂]; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem interpolation_degree (ns : List R) (f : R → R) (h : R) :
    ∀ x,pureDiff ns.length h (interpolate ns f) x=0 :=
  interpAux_degree ns ns f h (fun _ h => h)

variable [DecidableRel (α := R) (· ≤ ·)]
def magnitude (x : R) : R := if 0≤x then x else -x

omit [DecidableEq R] in
theorem mag_nonneg (x : R) : 0≤magnitude x := by unfold magnitude; split <;> grind

omit [DecidableEq R] in
theorem mag_bounds (x : R) : within (magnitude x) x := by unfold magnitude within; split <;> grind

def basisSum (ns : List R) (x : R) : List R → R
  | [] => 0
  | a::as => magnitude (basis ns a x)+basisSum ns x as

omit [DecidableEq R] in
theorem mul_within {C u v : R} (hu : within C u) :
    within (C*magnitude v) (u*v) := by
  unfold magnitude within at *
  by_cases hv : 0≤v
  · simp only [ite_eq_left hv]
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hu.1 hv
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hu.2 hv
    have he : -C*v=-(C*v) := by grind
    rw [he] at h₁
    exact ⟨h₁,h₂⟩
  · simp only [ite_eq_right hv]
    have hv' : 0≤-v := by grind
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hu.1 hv'
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hu.2 hv'
    have he : u*(-v)=-(u*v) := by grind
    have he' : -C*(-v)=-(C*(-v)) := by grind
    rw [he,he'] at h₁; rw [he] at h₂
    grind

theorem interpolation_bound (ns as : List R) (f : R → R) (C x : R)
    (hf : ∀ a∈as,within C (f a)) :
    within (C*basisSum ns x as) (interpolateAux ns f as x) := by
  induction as with
  | nil => simp [basisSum,interpolateAux,within]; grind
  | cons a as ih =>
    have ha := mul_within (v := basis ns a x) (hf a (by simp))
    have hs := ih (fun b hb => hf b (by simp [hb]))
    unfold within at *
    simp only [interpolateAux,basisSum]
    have hh : C*(magnitude (basis ns a x)+basisSum ns x as)=
        C*magnitude (basis ns a x)+C*basisSum ns x as := by grind
    rw [hh]
    grind

#print axioms interpolation_exact
#print axioms interpolation_degree
#print axioms interpolation_bound
end Frechet
