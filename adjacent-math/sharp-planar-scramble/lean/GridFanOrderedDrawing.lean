import GridFanPadding
import Mathlib.Algebra.Order.Ring.Cast

namespace PlanarScramble.GridFan.Padding

def px : PVertex k p → Int
  | .inl v => x v
  | .inr t => t.val

def py : PVertex k p → Int
  | .inl v => y v
  | .inr _ => -1

theorem padded_coords_injective (u v : PVertex k p)
    (hx : px u = px v) (hy : py u = py v) : u = v := by
  cases u <;> cases v <;> simp [px, py] at hx hy ⊢
  all_goals first | exact coords_injective _ _ hx hy | exact Fin.ext hx

theorem padded_unit_layer (e : PEdge k p) :
    (py (pDst e) = py (pSrc e) ∧ px (pDst e) = px (pSrc e) + 1) ∨
      py (pDst e) = py (pSrc e) + 1 := by
  cases e with
  | inr t => exact .inr (by simp [pSrc, pDst, py, y])
  | inl e =>
    rcases unit_layer e with ⟨hy,hx⟩ | hy
    · exact .inl ⟨congrArg Int.ofNat hy, congrArg Int.ofNat hx⟩
    · exact .inr (congrArg Int.ofNat hy)

def padded_ordered (e f : PEdge k p) : Prop :=
  px (pSrc e) ≤ px (pSrc f) ∧ px (pDst e) ≤ px (pDst f)

theorem padded_layer_coherence (e f : PEdge k p)
    (he : py (pDst e) = py (pSrc e) + 1) (hf : py (pDst f) = py (pSrc f) + 1)
    (hy : py (pSrc e) = py (pSrc f)) :
    padded_ordered e f ∨ padded_ordered f e := by
  cases e <;> cases f
  · simp only [pSrc, pDst, py, ← Int.natCast_succ, Int.ofNat_inj] at he hf hy
    simpa [padded_ordered, px, pSrc, pDst, ordered] using layer_coherence _ _ he hf hy
  · rename_i e t
    change (Int.ofNat (y e.src)) = -1 at hy
    simp at hy
  · rename_i t f
    change -1 = (Int.ofNat (y f.src)) at hy
    simp at hy
  · simp [padded_ordered, pSrc, pDst, px]
    exact le_total _ _

section Ordered

variable {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]

def point (K : Type*) [Ring K] (v : PVertex k p) : K × K := (px v, py v)

def interp (t a b : K) : K := (1-t)*a+t*b

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem interp_constant (t a : K) : interp t a a = a := by
  rw [interp, ← add_mul, sub_add_cancel, one_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem interp_unit (t a : K) : interp t a (a+1) = a+t := by
  rw [interp, mul_add, mul_one, ← add_assoc, ← add_mul, sub_add_cancel, one_mul]

private theorem slot_bounds (a : Int) {t : K} (ht : 0 < t) (hu : t < 1) :
    (a : K) < (a : K)+t ∧ (a : K)+t < ((a+1 : Int) : K) := by
  refine ⟨lt_add_of_pos_right (a : K) ht, ?_⟩
  simpa only [Int.cast_add, Int.cast_one] using add_lt_add_right hu (a : K)

private theorem slot_no_int {a b : Int} {t : K} (ht : 0 < t) (hu : t < 1)
    (h : (b : K) = (a : K)+t) : False := by
  obtain ⟨hl, hr⟩ := slot_bounds a ht hu
  rw [← h] at hl hr
  have hab : a < b := Int.cast_lt.mp hl
  have hba : b < a+1 := Int.cast_lt.mp hr
  omega

private theorem slot_unique {a b : Int} {t s : K} (ht : 0 < t) (hu : t < 1)
    (hs : 0 < s) (hv : s < 1) (h : (a : K)+t = (b : K)+s) : a = b := by
  obtain ⟨hl, hr⟩ := slot_bounds a ht hu
  obtain ⟨hl', hr'⟩ := slot_bounds b hs hv
  rcases lt_trichotomy a b with hab | hab | hab
  · have hab' : ((a+1 : Int) : K) ≤ (b : K) := Int.cast_le.mpr (by omega)
    exact (ne_of_lt (lt_trans (lt_of_lt_of_le hr hab') hl') h).elim
  · exact hab
  · have hba' : ((b+1 : Int) : K) ≤ (a : K) := Int.cast_le.mpr (by omega)
    exact (ne_of_lt (lt_trans (lt_of_lt_of_le hr' hba') hl) h.symm).elim

private theorem int_cast_injective {a b : Int} (h : (a : K) = (b : K)) : a = b :=
  le_antisymm (Int.cast_le.mp (le_of_eq h)) (Int.cast_le.mp (le_of_eq h.symm))

private theorem interp_endpoint_order {a b c d : Int} {t : K}
    (ht : 0<t) (ht' : t<1) (ha : a ≤ c) (hb : b ≤ d)
    (h : interp t (a : K) (b : K) = interp t (c : K) (d : K)) : a = c ∧ b = d := by
  have h₁ := sub_pos.mpr ht'
  have la : (1-t)*(a : K) ≤ (1-t)*(c : K) := mul_le_mul_of_nonneg_left
    (Int.cast_le.mpr ha) (le_of_lt h₁)
  have lb : t*(b : K) ≤ t*(d : K) := mul_le_mul_of_nonneg_left
    (Int.cast_le.mpr hb) (le_of_lt ht)
  constructor
  · by_cases hh : a = c
    · exact hh
    · have hlt : (1-t)*(a:K) < (1-t)*(c:K) :=
        mul_lt_mul_of_pos_left (Int.cast_lt.mpr (lt_of_le_of_ne ha hh)) h₁
      exact (ne_of_lt (add_lt_add_of_lt_of_le hlt lb) h).elim
  · by_cases hh : b = d
    · exact hh
    · have hlt : t*(b:K) < t*(d:K) :=
        mul_lt_mul_of_pos_left (Int.cast_lt.mpr (lt_of_le_of_ne hb hh)) ht
      exact (ne_of_lt (add_lt_add_of_le_of_lt la hlt) h).elim

def OpenOn (e : PEdge k p) (P : K × K) : Prop :=
  ∃ t : K, 0 < t ∧ t < 1 ∧
    P.1 = interp t (point K (pSrc e)).1 (point K (pDst e)).1 ∧
    P.2 = interp t (point K (pSrc e)).2 (point K (pDst e)).2

theorem field_point_injective : Function.Injective (point K : PVertex k p → K × K) := by
  intro u v h
  exact padded_coords_injective _ _ (int_cast_injective (congrArg Prod.fst h))
    (int_cast_injective (congrArg Prod.snd h))

theorem field_no_vertex_in_open_edge (e : PEdge k p) (v : PVertex k p) :
    ¬ OpenOn e (point K v) := by
  rintro ⟨t, ht, hu, hx, hy⟩
  simp only [point] at hx hy
  rcases padded_unit_layer e with ⟨_, h⟩ | h
  · rw [h, Int.cast_add, Int.cast_one, interp_unit] at hx
    exact slot_no_int ht hu hx
  · rw [h, Int.cast_add, Int.cast_one, interp_unit] at hy
    exact slot_no_int ht hu hy

theorem field_no_open_edge_intersection (e f : PEdge k p) (P : K × K)
    (he : OpenOn e P) (hf : OpenOn f P) : e = f := by
  obtain ⟨t, ht, hu, hx, hy⟩ := he
  obtain ⟨s, hs, hv, hx', hy'⟩ := hf
  have hX := hx.symm.trans hx'
  have hY := hy.symm.trans hy'
  simp only [point] at hX hY
  rcases padded_unit_layer e with ⟨heY, heX⟩ | heY <;>
    rcases padded_unit_layer f with ⟨hfY, hfX⟩ | hfY
  · rw [heX, hfX, Int.cast_add, Int.cast_add, Int.cast_one, interp_unit, interp_unit] at hX
    rw [heY, hfY, interp_constant, interp_constant] at hY
    have hSx := slot_unique ht hu hs hv hX
    have hSy := int_cast_injective hY
    exact padded_edge_unique (.inl ⟨padded_coords_injective _ _ hSx hSy,
      padded_coords_injective _ _ (by omega) (by omega)⟩)
  · rw [heY, hfY, Int.cast_add, Int.cast_one, interp_constant, interp_unit] at hY
    exact (slot_no_int hs hv hY).elim
  · rw [heY, hfY, Int.cast_add, Int.cast_one, interp_unit, interp_constant] at hY
    exact (slot_no_int ht hu hY.symm).elim
  · rw [heY, hfY, Int.cast_add, Int.cast_add, Int.cast_one, interp_unit, interp_unit] at hY
    have hSy := slot_unique ht hu hs hv hY
    rw [hSy] at hY
    have hts : t = s := add_left_cancel hY
    subst s
    have hXY : px (pSrc e) = px (pSrc f) ∧ px (pDst e) = px (pDst f) := by
      rcases padded_layer_coherence e f heY hfY hSy with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact interp_endpoint_order ht hu ha hb hX
      · obtain ⟨ha', hb'⟩ := interp_endpoint_order ht hu ha hb hX.symm
        exact ⟨ha'.symm, hb'.symm⟩
    exact padded_edge_unique (.inl ⟨padded_coords_injective _ _ hXY.1 hSy,
      padded_coords_injective _ _ hXY.2 (by omega)⟩)

end Ordered

/-- Straight-line planarity expressed directly in coordinates, not inferred
from a drawing only checked on finitely or countably many parameters. -/
theorem straight_line_drawing (K : Type*) [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    (k p : Nat) :
    Function.Injective (point K : PVertex k p → K × K) ∧
    (∀ (v : PVertex k p) (e : PEdge k p), ¬ OpenOn e (point K v)) ∧
    (∀ (e f : PEdge k p) (P : K × K), OpenOn e P → OpenOn f P → e = f) :=
  ⟨field_point_injective, fun v e => field_no_vertex_in_open_edge e v, field_no_open_edge_intersection⟩

/-- One certificate for each N ≥ 17: a simple, straight-line planar graph
with exactly N vertices and a scramble whose hitting and edge-deletion
thresholds are at least M, with N² ≤ 365 M³. -/
theorem planar_scramble_lower_all_sizes
    (K : Type*) [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    (N : Nat) (hn : 17 ≤ N) :
    ∃ k p M : Nat, 2 ≤ k ∧ N^2 ≤ 365*M^3 ∧
       (pVertices k p).Nodup ∧ (∀ v : PVertex k p, v ∈ pVertices k p) ∧
       (pVertices k p).length = N ∧
       (∀ e : PEdge k p, pSrc e ≠ pDst e) ∧
       (∀ e f : PEdge k p,
          ((pSrc e = pSrc f ∧ pDst e = pDst f) ∨
           (pSrc e = pDst f ∧ pDst e = pSrc f)) → e = f) ∧
       Function.Injective (point K : PVertex k p → K × K) ∧
       (∀ (v : PVertex k p) (e : PEdge k p), ¬ OpenOn e (point K v)) ∧
       (∀ (e f : PEdge k p) (P : K × K), OpenOn e P → OpenOn f P → e = f) ∧
       let q := (k+1)/2
       M = k*q ∧
       (∀ E : Egg k q, ∃ v : PVertex k p, eggPoints E v) ∧
       (∀ (E : Egg k q) (v w : PVertex k p),
          eggPoints E v → eggPoints E w → PWithin (eggPoints E) v w) ∧
       (∀ H : List (PVertex k p),
          (∀ E : Egg k q, ∃ v, v ∈ H ∧ eggPoints E v) → M ≤ H.length) ∧
       (∀ (E F : Egg k q) (D : List (PEdge k p)),
          (∀ u v, eggPoints E u → eggPoints F v → ¬ PReach D u v) → M ≤ D.length) := by
  obtain ⟨k,p,hk,⟨hnd,hall,hlen⟩,hbound,hhit,hcut⟩ := lower_bound_all_sizes N hn
  obtain ⟨hinj,hvertex,hedge⟩ := straight_line_drawing K k p
  exact ⟨k,p,k*((k+1)/2),hk,hbound,hnd,hall,hlen,padded_no_loops,
    fun _ _ h => padded_edge_unique h,hinj,hvertex,hedge,rfl,
    fun E => egg_nonempty_padded E (by omega), fun E _ _ => egg_connected_padded E,
    hhit,hcut⟩

#print axioms straight_line_drawing
#print axioms planar_scramble_lower_all_sizes

end PlanarScramble.GridFan.Padding
