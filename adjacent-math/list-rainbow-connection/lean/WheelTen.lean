import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace WheelTen

set_option maxRecDepth 30000

abbrev R := Fin 10
open MvPolynomial

/-- The 25 unordered edges of the complement of the squared ten-cycle,
listed once each. The order makes the kernel coefficient check small. -/
def edgePairs : List (R × R) := [(0,4), (1,4), (4,7), (4,8), (4,9), (0,7), (1,7), (2,7), (3,7), (0,3), (0,5), (0,6), (1,5), (1,6), (1,8), (2,5), (2,6), (2,8), (2,9), (3,6), (3,8), (3,9), (5,8), (5,9), (6,9)]

def exponent (i : R) : Nat := if i = 4 then 0 else if i = 7 then 1 else 3

def decrement (q : R → Nat) (i : R) (j : R) : Nat :=
  if j = i then q j - 1 else q j

/-- Integer coefficient computed by choosing one of the two variables in
 each factor, negatively signed for the second. -/
def coefficient : List (R × R) → (R → Nat) → Int
  | [], q => if (List.finRange 10).all (fun i => q i == 0) then 1 else 0
  | (i,j) :: rest, q =>
     (if q i = 0 then 0 else coefficient rest (decrement q i)) -
     (if q j = 0 then 0 else coefficient rest (decrement q j))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem coefficient_value : coefficient edgePairs exponent = 6 := by
  decide +kernel

noncomputable def edgePoly : List (R × R) → MvPolynomial R ℚ
  | [] => 1
  | (i,j)::rest => edgePoly rest * (X i - X j)

theorem coeff_edgePoly (es : List (R × R)) (q : R →₀ Nat) :
    (edgePoly es).coeff q = (coefficient es q : ℚ) := by
  induction es generalizing q with
  | nil =>
    rw [edgePoly, MvPolynomial.coeff_one, coefficient]
    have h : ((List.finRange 10).all (fun i => q i == 0)) = true ↔ 0 = q := by
      simp only [List.all_eq_true, beq_iff_eq]
      constructor
      · intro h'
        ext i
        simpa using (h' i (List.mem_finRange i)).symm
      · rintro rfl
        simp
    by_cases hz : 0 = q
    · simp [hz, h.mpr hz]
    · have hf : ((List.finRange 10).all (fun i => q i == 0)) = false := by
        exact Bool.eq_false_iff.mpr (fun hv => hz (h.mp hv))
      simp [hz, hf]
  | cons ij es ih =>
    obtain ⟨i,j⟩ := ij
    have dec (s : R) : ⇑((q - Finsupp.single s 1) : R →₀ Nat) = decrement q s := by
      funext a
      rw [Finsupp.tsub_apply]
      by_cases ha : a = s
      · subst a
        simp [decrement]
      · simp [decrement, Finsupp.single_eq_of_ne ha, ha]
    simp only [edgePoly, mul_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_mul_X',
      Finsupp.mem_support_iff, ih, dec, coefficient, Int.cast_sub]
    by_cases hi : q i = 0 <;> by_cases hj : q j = 0 <;> simp [hi,hj]

theorem totalDegree_edgePoly (es : List (R × R)) :
    (edgePoly es).totalDegree ≤ es.length := by
  induction es with
  | nil => simp [edgePoly]
  | cons ij es ih =>
    obtain ⟨i,j⟩ := ij
    have h : (X i - X j : MvPolynomial R ℚ).totalDegree ≤ 1 := by
      simpa using MvPolynomial.totalDegree_sub (X i : MvPolynomial R ℚ) (X j)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using Nat.add_le_add ih h)

theorem exponent_degree :
    (Finsupp.equivFunOnFinite.symm exponent).degree = 25 := by
  rw [Finsupp.degree_eq_sum]
  change (∑ i : R, exponent i) = 25
  decide +kernel

theorem edgePoly_degree : (edgePoly edgePairs).totalDegree =
    (Finsupp.equivFunOnFinite.symm exponent).degree := by
  have hc : (edgePoly edgePairs).coeff (Finsupp.equivFunOnFinite.symm exponent) = 6 := by
    rw [coeff_edgePoly]
    change (coefficient edgePairs exponent : ℚ) = _
    rw [coefficient_value]
    norm_num
  have hn : (edgePoly edgePairs).coeff (Finsupp.equivFunOnFinite.symm exponent) ≠ 0 := by
    rw [hc]
    norm_num
  have hge := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)
  have hle := totalDegree_edgePoly edgePairs
  change _ ≤ 25 at hle
  change (Finsupp.equivFunOnFinite.symm exponent).degree ≤ _ at hge
  rw [exponent_degree] at hge ⊢
  exact le_antisymm hle hge

theorem pair_ne_of_eval_ne (c : R → ℚ) (es : List (R × R))
    (hn : MvPolynomial.eval c (edgePoly es) ≠ 0) (i j : R) (h : (i,j) ∈ es) : c i ≠ c j := by
  induction es with
  | nil => simp at h
  | cons ab es ih =>
    obtain ⟨a,b⟩ := ab
    simp only [edgePoly, map_mul, map_sub, MvPolynomial.eval_X, mul_ne_zero_iff] at hn
    simp only [List.mem_cons] at h
    rcases h with h|h
    · have ha := congrArg Prod.fst h
      have hb := congrArg Prod.snd h
      change i = a at ha
      change j = b at hb
      rw [ha,hb]
      exact sub_ne_zero.mp hn.2
    · exact ih hn.1 h

/-- Four-element lists color the exact complement of the squared ten-cycle. -/
theorem complement_square_choosable (S : R → Finset ℚ) (hS : ∀ i, 4 ≤ (S i).card) :
    ∃ c : R → ℚ, (∀ i, c i ∈ S i) ∧ ∀ i j, (i,j) ∈ edgePairs → c i ≠ c j := by
  let t := Finsupp.equivFunOnFinite.symm exponent
  have hn : (edgePoly edgePairs).coeff t ≠ 0 := by
    rw [coeff_edgePoly]
    change (coefficient edgePairs exponent : ℚ) ≠ 0
    rw [coefficient_value]
    norm_num
  have htS (i : R) : t i < (S i).card := by
    change exponent i < (S i).card
    have he : exponent i < 4 := by unfold exponent; split <;> first | decide | split <;> decide
    exact lt_of_lt_of_le he (hS i)
  obtain ⟨c, hc, he⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    (edgePoly edgePairs) t hn edgePoly_degree S htS
  exact ⟨c,hc,pair_ne_of_eval_ne c edgePairs he⟩

end WheelTen


namespace WheelTen

abbrev V := Fin 11
abbrev E := Fin 20
def hub : V := 10
def rim (i : R) : V := i.castSucc
def spoke (i : R) : E := ⟨i.val, by omega⟩
def arc (i : R) : E := ⟨10+i.val, by omega⟩

def Ends (e : E) : V × V :=
  if h : e.val < 10 then (hub, rim ⟨e.val,h⟩)
  else let i : R := ⟨e.val-10, by omega⟩; (rim i,rim (i+1))

def Joins (e : E) (u v : V) : Prop := Ends e = (u,v) ∨ Ends e = (v,u)
instance (e u v) : Decidable (Joins e u v) := inferInstanceAs (Decidable (_ ∨ _))

def Far (i j : R) : Prop := (i,j) ∈ edgePairs ∨ (j,i) ∈ edgePairs
instance (i j) : Decidable (Far i j) := inferInstanceAs (Decidable (_ ∨ _))

def Near (i j : R) : Prop := j = i+1 ∨ i = j+1
instance (i j) : Decidable (Near i j) := inferInstanceAs (Decidable (_ ∨ _))

inductive Walk : V → V → List E → Prop
  | nil (u) : Walk u u []
  | step {e u v w p} : Joins e u v → Walk v w p → Walk u w (e :: p)

def StrongRainbow {C : Type*} (c : E → C) : Prop :=
  ∀ u v : V, ∃ p, Walk u v p ∧ (∀ q, Walk u v q → p.length ≤ q.length) ∧
    (p.map c).Nodup

def ListStrongRainbow (k : Nat) (C : Type*) : Prop :=
  ∀ L : E → Finset C, (∀ e, k ≤ (L e).card) →
    ∃ c : E → C, (∀ e, c e ∈ L e) ∧ StrongRainbow c

theorem V_cases (u : V) : u = hub ∨ ∃ i, u = rim i := by
  by_cases hu : u.val < 10
  · exact Or.inr ⟨⟨u.val,hu⟩,rfl⟩
  · left
    apply Fin.ext
    change u.val = 10
    omega

theorem spoke_joins : ∀ i : R, Joins (spoke i) hub (rim i) := by decide +kernel
theorem arc_joins : ∀ i : R, Joins (arc i) (rim i) (rim (i+1)) := by decide +kernel
theorem rim_ne_hub : ∀ i : R, rim i ≠ hub := by decide +kernel
theorem rim_inj : ∀ i j : R, rim i = rim j → i = j := by decide +kernel
theorem joins_hub_exact : ∀ i e, Joins e hub (rim i) → e = spoke i := by decide +kernel
theorem joins_rim_near : ∀ i j e, Joins e (rim i) (rim j) → Near i j := by decide +kernel
theorem classify : ∀ i j : R, i = j ∨ Near i j ∨ j = i+1+1 ∨ i = j+1+1 ∨ Far i j := by decide +kernel
theorem near_far : ∀ i j, Far i j → ¬Near i j := by decide +kernel
theorem far_ne : ∀ i j, Far i j → i ≠ j := by decide +kernel
theorem far_no_common : ∀ i j x, Far i j → Near i x → ¬Near x j := by decide +kernel
theorem far_step2_ne : ∀ i : R, rim i ≠ rim (i+1+1) ∧ ¬Near i (i+1+1) := by decide +kernel
theorem transform_near : ∀ i : R, Far (3*i) (3*(i+1)) := by decide +kernel
theorem transform_inverse : ∀ i : R, 7*(3*i) = i := by decide +kernel

theorem joins_symm {e u v} (h : Joins e u v) : Joins e v u := h.symm

theorem walk_nil_ne {u v} (h : Walk u v []) : u = v := by cases h; rfl

theorem walk_single_joins {u v e} (h : Walk u v [e]) : Joins e u v := by
  cases h with
  | step hj ht =>
    cases ht
    exact hj

theorem walk_double_joins {u v e f} (h : Walk u v [e,f]) :
    ∃ x, Joins e u x ∧ Joins f x v := by
  cases h with
  | step hj ht => exact ⟨_, hj, walk_single_joins ht⟩

theorem zero_rainbow {C : Type*} (c : E → C) (u : V) :
    ∃ p, Walk u u p ∧ (∀ q, Walk u u q → p.length ≤ q.length) ∧
      (p.map c).Nodup := by
  exact ⟨[], Walk.nil u, by simp, by simp⟩

theorem one_rainbow {C : Type*} (c : E → C) {e u v} (h : Joins e u v) (hn : u ≠ v) :
    ∃ p, Walk u v p ∧ (∀ q, Walk u v q → p.length ≤ q.length) ∧
      (p.map c).Nodup := by
  refine ⟨[e], Walk.step h (Walk.nil _), ?_, by simp⟩
  intro q hq
  cases q with
  | nil => exact (hn (walk_nil_ne hq)).elim
  | cons e es => simp

theorem two_rainbow {C : Type*} (c : E → C) {e f u v w}
    (he : Joins e u v) (hf : Joins f v w) (hn : u ≠ w)
    (hno : ∀ a, ¬Joins a u w) (hc : c e ≠ c f) :
    ∃ p, Walk u w p ∧ (∀ q, Walk u w q → p.length ≤ q.length) ∧
      (p.map c).Nodup := by
  refine ⟨[e,f], Walk.step he (Walk.step hf (Walk.nil _)), ?_, by simpa⟩
  intro q hq
  rcases q with _ | ⟨a,_ | ⟨b,bs⟩⟩
  · exact (hn (walk_nil_ne hq)).elim
  · exact (hno a (walk_single_joins hq)).elim
  · simp

theorem far_inequality {C : Type*} (c : E → C) (hc : StrongRainbow c)
    {i j : R} (hij : Far i j) : c (spoke i) ≠ c (spoke j) := by
  obtain ⟨p,hp,hshort,hrain⟩ := hc (rim i) (rim j)
  have ht := hshort [spoke i,spoke j]
    (Walk.step (joins_symm (spoke_joins i)) (Walk.step (spoke_joins j) (Walk.nil _)))
  rcases p with _ | ⟨e,_ | ⟨f,_ | ⟨g,gs⟩⟩⟩
  · exact (far_ne i j hij (rim_inj _ _ (walk_nil_ne hp))).elim
  · exact (near_far i j hij (joins_rim_near _ _ _ (walk_single_joins hp))).elim
  · obtain ⟨x,h₁,h₂⟩ := walk_double_joins hp
    rcases V_cases x with hhub | ⟨a,ha⟩
    · subst x
      have he := joins_hub_exact i e (joins_symm h₁)
      have hf := joins_hub_exact j f h₂
      subst e; subst f
      simpa using hrain
    · subst x
      exact (far_no_common _ _ _ hij (joins_rim_near _ _ _ h₁)
        (joins_rim_near _ _ _ h₂)).elim
  · simp at ht

theorem compatible_upper (L : E → Finset ℚ) (hL : ∀ e, 4 ≤ (L e).card) :
    ∃ c : E → ℚ, (∀ e, c e ∈ L e) ∧ StrongRainbow c := by
  obtain ⟨cs, hcs, hsp⟩ := complement_square_choosable (fun i => L (spoke i)) (fun i => hL _)
  obtain ⟨cr, hcr, har⟩ := complement_square_choosable (fun i => L (arc (7*i))) (fun i => hL _)
  let c : E → ℚ := fun e =>
    if h : e.val < 10 then cs ⟨e.val,h⟩ else cr (3*⟨e.val-10, by omega⟩)
  have hs (i : R) : c (spoke i) = cs i := by simp [c,spoke,i.isLt]
  have ha (i : R) : c (arc i) = cr (3*i) := by
    have hv : 10 + i.val - 10 = i.val := by omega
    simp [c,arc,hv]
  have hc (e : E) : c e ∈ L e := by
    by_cases he : e.val < 10
    · let i : R := ⟨e.val,he⟩
      have h : e = spoke i := rfl
      rw [h,hs]
      exact hcs i
    · let i : R := ⟨e.val-10,by omega⟩
      have h : e = arc i := by apply Fin.ext; change e.val = 10+(e.val-10); omega
      rw [h,ha]
      simpa only [transform_inverse] using hcr (3*i)
  have hcs' (i j : R) (h : Far i j) : c (spoke i) ≠ c (spoke j) := by
    rw [hs,hs]
    rcases h with h|h
    · exact hsp _ _ h
    · exact (hsp _ _ h).symm
  have hcr' (i : R) : c (arc i) ≠ c (arc (i+1)) := by
    rw [ha,ha]
    rcases transform_near i with h|h
    · exact har _ _ h
    · exact (har _ _ h).symm
  refine ⟨c,hc,?_⟩
  intro u v
  rcases V_cases u with hu | ⟨i,hu⟩ <;> rcases V_cases v with hv | ⟨j,hv⟩ <;>
    subst u <;> subst v
  · exact zero_rainbow c hub
  · exact one_rainbow c (spoke_joins j) (rim_ne_hub j).symm
  · exact one_rainbow c (joins_symm (spoke_joins i)) (rim_ne_hub i)
  · rcases classify i j with rfl | hn | h | h | hf
    · exact zero_rainbow c _
    · rcases hn with h|h
      · subst j
        exact one_rainbow c (arc_joins i) (by
          intro h'
          have h'' := rim_inj _ _ h'
          have : ∀ i : R, i ≠ i+1 := by decide +kernel
          exact this i h'')
      · subst i
        exact one_rainbow c (joins_symm (arc_joins j)) (by
          intro h'
          have h'' := rim_inj _ _ h'
          have : ∀ i : R, i ≠ i+1 := by decide +kernel
          exact this j h''.symm)
    · subst j
      exact two_rainbow c (arc_joins i) (arc_joins (i+1)) (far_step2_ne i).1
        (fun e hj => (far_step2_ne i).2 (joins_rim_near _ _ e hj)) (hcr' i)
    · subst i
      exact two_rainbow c (joins_symm (arc_joins (j+1))) (joins_symm (arc_joins j))
        (far_step2_ne j).1.symm
        (fun e hj => (far_step2_ne j).2 (joins_rim_near _ _ e (joins_symm hj))) (hcr' j).symm
    · exact two_rainbow c (joins_symm (spoke_joins i)) (spoke_joins j)
        (fun h => far_ne _ _ hf (rim_inj _ _ h))
        (fun e hj => near_far _ _ hf (joins_rim_near _ _ e hj)) (hcs' _ _ hf)

end WheelTen


namespace WheelTen
open scoped BigOperators

theorem four_some_far : ∀ a b c d : R,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      Far a b ∨ Far a c ∨ Far a d ∨ Far b c ∨ Far b d ∨ Far c d := by
  decide +kernel

theorem color_fiber_le_three {C : Type*} [DecidableEq C] (c : R → C)
    (h : ∀ i j, Far i j → c i ≠ c j) (a : C) :
    ((Finset.univ : Finset R).filter (fun i => c i = a)).card ≤ 3 := by
  by_contra! hf
  obtain ⟨i,j,k,l,hi,hj,hk,hl,hij,hik,hil,hjk,hjl,hkl⟩ := Finset.three_lt_card_iff.mp hf
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have hk' := (Finset.mem_filter.mp hk).2
  have hl' := (Finset.mem_filter.mp hl).2
  rcases four_some_far _ _ _ _ hij hik hil hjk hjl hkl with h'|h'|h'|h'|h'|h'
  · exact h _ _ h' (hi'.trans hj'.symm)
  · exact h _ _ h' (hi'.trans hk'.symm)
  · exact h _ _ h' (hi'.trans hl'.symm)
  · exact h _ _ h' (hj'.trans hk'.symm)
  · exact h _ _ h' (hj'.trans hl'.symm)
  · exact h _ _ h' (hk'.trans hl'.symm)

theorem not_three {C : Type*} [DecidableEq C] (P : Finset C) (hP : P.card = 3) :
    ¬ListStrongRainbow 3 C := by
  intro h
  obtain ⟨c,hc,hr⟩ := h (fun _ => P) (fun _ => hP.ge)
  let cs : R → C := fun i => c (spoke i)
  have hcs (i : R) : cs i ∈ P := hc _
  have hfar (i j : R) (hf : Far i j) : cs i ≠ cs j := far_inequality c hr hf
  have hcount := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset R) P cs
  have hfilt : (Finset.univ : Finset R).filter (fun i => cs i ∈ P) = Finset.univ := by
    simp [hcs]
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at hcount
  have hle : (∑ x ∈ P, ((Finset.univ : Finset R).filter (fun i => cs i = x)).card)
      ≤ ∑ _x ∈ P, 3 := by
    exact Finset.sum_le_sum (fun x _ => color_fiber_le_three cs hfar x)
  rw [hcount, Finset.sum_const, hP] at hle
  norm_num at hle

theorem list_strong_rainbow_number_wheel_ten :
    IsLeast { k | ListStrongRainbow k ℚ } 4 := by
  refine ⟨compatible_upper,?_⟩
  intro k hk
  change ListStrongRainbow k ℚ at hk
  by_contra! h
  have hk3 : k ≤ 3 := by omega
  have h3 : ListStrongRainbow 3 ℚ := fun L hL => hk L (fun e => hk3.trans (hL e))
  have hp : ({0,1,2} : Finset ℚ).card = 3 := by decide +kernel
  exact not_three _ hp h3

end WheelTen


namespace WheelTen

/-- Finite lists may have colors in any type; injectively rename the colors
actually appearing in these 20 edge lists into the rational numbers. -/
theorem compatible_upper_any_colors (C : Type*) : ListStrongRainbow 4 C := by
  classical
  intro L hL
  let S := Finset.univ.biUnion L
  let A := {a : C // a ∈ S}
  let enc : A ↪ ℚ :=
    ⟨fun a => (Fintype.equivFin A a).val,
      fun _ _ h => (Fintype.equivFin A).injective (Fin.ext (Nat.cast_injective h))⟩
  let f (e : E) : {a : C // a ∈ L e} ↪ ℚ := {
    toFun := fun a => enc ⟨a.val, Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, a.property⟩⟩
    inj' := by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun x : A => x.val) (enc.injective h)
  }
  let L' (e : E) := (L e).attach.map (f e)
  have hL' (e : E) : 4 ≤ (L' e).card := by
    simpa [L'] using hL e
  obtain ⟨c',hc',hr'⟩ := compatible_upper L' hL'
  have hs (e : E) : ∃ a : {a : C // a ∈ L e}, f e a = c' e := by
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp (hc' e)
    exact ⟨a,ha⟩
  choose cs hs' using hs
  let c : E → C := fun e => (cs e).val
  refine ⟨c, (fun e => (cs e).property), ?_⟩
  intro u v
  obtain ⟨p,hwalk,hshort,hrain⟩ := hr' u v
  refine ⟨p,hwalk,hshort,?_⟩
  have hfactor : c' = fun e => enc ⟨c e,
      Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, (cs e).property⟩⟩ := by
    funext e
    exact (hs' e).symm
  rw [hfactor] at hrain
  have nodup_factor : ∀ p : List E,
      (p.map (fun e => enc ⟨c e, Finset.mem_biUnion.mpr
        ⟨e, Finset.mem_univ _, (cs e).property⟩⟩)).Nodup → (p.map c).Nodup := by
    intro p
    induction p with
    | nil => simp
    | cons e p ih =>
      intro h
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
      refine ⟨?_,ih h.2⟩
      rintro ⟨a,ha,he⟩
      exact h.1 ⟨a,ha,congrArg enc (Subtype.ext he)⟩
  exact nodup_factor p hrain

/-- The minimum list size that works for all color sets on the wheel with ten rim vertices. -/
theorem exact_list_strong_rainbow_number_wheel_ten :
    IsLeast { k | ∀ C : Type, ListStrongRainbow k C } 4 := by
  refine ⟨compatible_upper_any_colors,?_⟩
  intro k hk
  exact list_strong_rainbow_number_wheel_ten.2 (hk ℚ)

end WheelTen

#print axioms WheelTen.exact_list_strong_rainbow_number_wheel_ten

