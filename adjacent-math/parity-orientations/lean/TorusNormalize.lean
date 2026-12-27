import TorusArcs

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates

def mirrorCol (q i : Nat) : Nat := if 0<i ∧ i<q then q-i else i

def mirrorRow (r : Fin 3) : Fin 3 := ⟨(3-r.val)%3,Nat.mod_lt _ (by decide)⟩

theorem mirrorCol_inv (q i : Nat) : mirrorCol q (mirrorCol q i) = i := by
  unfold mirrorCol
  split <;> (try split) <;> omega

theorem mirrorCol_valid (q i : Nat) : mirrorCol q i < q ↔ i < q := by
  unfold mirrorCol
  split <;> omega

theorem mirrorRow_inv (r : Fin 3) : mirrorRow (mirrorRow r) = r := by
  apply Fin.ext
  change (3-((3-r.val)%3))%3 = r.val
  have h := r.isLt
  omega

def reflect (q : Nat) (cols rows : Bool) (v : Vertex) : Vertex :=
  (if cols then mirrorCol q v.1 else v.1, if rows then mirrorRow v.2 else v.2)

theorem reflect_inv (q : Nat) (cols rows : Bool) (v : Vertex) :
    reflect q cols rows (reflect q cols rows v) = v := by
  cases cols <;> cases rows <;> simp [reflect,mirrorCol_inv,mirrorRow_inv]

theorem reflect_injective (q : Nat) (cols rows : Bool) : Function.Injective (reflect q cols rows) := by
  intro x y h
  have he := congrArg (reflect q cols rows) h
  rwa [reflect_inv,reflect_inv] at he

theorem reflect_valid (q : Nat) (cols rows : Bool) (v : Vertex) :
    (reflect q cols rows v).1 < q ↔ v.1 < q := by
  cases cols <;> simp [reflect,mirrorCol_valid]

theorem reflect_origin (q : Nat) (cols rows : Bool) :
    reflect q cols rows evenHole = evenHole := by
  cases cols <;> cases rows <;> simp [reflect,mirrorCol,mirrorRow,evenHole]

theorem mirrorCol_adj {q i j : Nat} (hi : i < q) (hj : j < q) :
    columnAdjacent q (mirrorCol q i) (mirrorCol q j) ↔ columnAdjacent q i j := by
  unfold columnAdjacent mirrorCol
  split <;> split <;> omega

theorem mirrorCol_injective (q : Nat) : Function.Injective (mirrorCol q) := by
  intro i j h
  have he := congrArg (mirrorCol q) h
  rwa [mirrorCol_inv,mirrorCol_inv] at he

theorem mirrorRow_injective : Function.Injective mirrorRow := by
  intro i j h
  have he := congrArg mirrorRow h
  rwa [mirrorRow_inv,mirrorRow_inv] at he

theorem reflect_adj {q : Nat} (c d : Bool) (v w : Vertex)
    (hv : v.1 < q) (hw : w.1 < q) :
    Adj q (reflect q c d v) (reflect q c d w) = Adj q v w := by
  have hr : (reflect q c d v).2 = (reflect q c d w).2 ↔ v.2 = w.2 := by
    cases d
    · rfl
    · exact ⟨fun h => mirrorRow_injective h,congrArg mirrorRow⟩
  have hcol : (reflect q c d v).1 = (reflect q c d w).1 ↔ v.1 = w.1 := by
    cases c
    · rfl
    · exact ⟨fun h => mirrorCol_injective q h,congrArg (mirrorCol q)⟩
  have ha : columnAdjacent q (reflect q c d v).1 (reflect q c d w).1 ↔
      columnAdjacent q v.1 w.1 := by
    cases c
    · rfl
    · exact mirrorCol_adj hv hw
  have he : ((reflect q c d v).1 = (reflect q c d w).1 ∧
      (reflect q c d v).2 ≠ (reflect q c d w).2 ∨
      (reflect q c d v).2 = (reflect q c d w).2 ∧
      columnAdjacent q (reflect q c d v).1 (reflect q c d w).1) ↔
      (v.1 = w.1 ∧ v.2 ≠ w.2 ∨ v.2 = w.2 ∧ columnAdjacent q v.1 w.1) := by
    simp only [hr,hcol,ha,not_congr hr]
  unfold Adj
  rw [Bool.eq_iff_iff]
  exact (Iff.of_eq decide_eq_true_eq).trans (he.trans (Iff.of_eq decide_eq_true_eq).symm)

theorem dual_map_on {A B : Type} (f : A → B) {R : A → A → Bool} {S : B → B → Bool}
    {ok : A → Prop} {l : List A}
    (e : ∀ a b, ok a → ok b → S (f a) (f b) = R a b)
    (hl : ∀ x ∈ l, ok x) (h : Dual R l) : Dual S (l.map f) := by
  induction h with
  | nil => exact .nil
  | singleton x => exact .singleton _
  | @append l x h hne hodd ih =>
    rw [List.map_append]
    have hOK : ∀ y ∈ l, ok y := fun y hy => hl y (List.mem_append_left [x] hy)
    have hx := hl x (by simp)
    have hh : (l.map f).countP (S (f x)) = l.countP (R x) := by
      rw [List.countP_map]
      apply List.countP_congr
      intro y hy
      exact Bool.eq_iff_iff.mp (e x y hx (hOK y hy))
    exact Dual.append (ih hOK) (by simpa using hne) (hh ▸ hodd)

theorem map_two_hole_on {q : Nat} {f : Vertex → Vertex}
    (hi : Function.Injective f) (hv : ∀ v, (f v).1 < q ↔ v.1 < q)
    (hs : ∀ v : Vertex, v.1 < q → ∃ u : Vertex, u.1 < q ∧ f u = v)
    {a b : Vertex} {l : List Vertex} (h : TwoHoleOrder q a b l) :
    TwoHoleOrder q (f a) (f b) (l.map f) := by
  refine ⟨map_nodup _ hi h.1,?_⟩
  intro v
  constructor
  · intro hh
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hh
    obtain ⟨hc,ha,hb⟩ := (h.2 u).mp hu
    exact ⟨(hv u).mpr hc, fun h => ha (hi h), fun h => hb (hi h)⟩
  · rintro ⟨hc,ha,hb⟩
    obtain ⟨u,hu,rfl⟩ := hs v hc
    exact List.mem_map.mpr ⟨u,(h.2 _).mpr ⟨hu,fun h => ha (congrArg f h),fun h => hb (congrArg f h)⟩,rfl⟩

theorem shift_surj_on {q : Nat} {a v : Vertex} (ha : a.1 < q) (hv : v.1 < q) :
    ∃ u : Vertex, u.1 < q ∧ shift q a u = v := by
  obtain ⟨i,hi,he⟩ := rotateIndex_surj_on ha hv
  obtain ⟨r,hr⟩ := rowShift_surjective a.2 v.2
  exact ⟨(i,r),hi,Prod.ext he hr⟩

/-- Every nonadjacent pair on every odd q≥5 torus has a dual-critical
two-hole residual graph. The normalization and two-arc induction
are certified, including both possible row types. -/
theorem odd_two_hole_dual (n : Nat) {a b : Vertex} (ha : a.1 < 5+2*n) (hb : b.1 < 5+2*n)
    (hab : a ≠ b) (hne : Adj (5+2*n) a b = false) :
    ∃ l, TwoHoleOrder (5+2*n) a b l ∧ Dual (Adj (5+2*n)) l := by
  let q := 5+2*n
  obtain ⟨z,hz,hzb⟩ := shift_surj_on ha hb
  have h0 : evenHole.1 < q := by simp [evenHole]; omega
  have hz₀ : z ≠ evenHole := by
    intro h
    rw [h,shift_origin ha] at hzb
    exact hab hzb
  have hzne : Adj q evenHole z = false := by
    rw [← shift_adj ha evenHole z h0 hz,shift_origin ha,hzb]
    exact hne
  have hzcol : 0 < z.1 := by
    by_cases h : 0 < z.1
    · exact h
    · have hcol : z.1 = 0 := by omega
      have hrow : z.2 ≠ 0 := fun he => hz₀ (Prod.ext hcol he)
      have hh : Adj q evenHole z = true := by
        simp [Adj,evenHole,hcol,Ne.symm hrow]
      rw [hh] at hzne
      contradiction
  let cols := decide (z.1%2=0)
  let rows := decide (z.2=2)
  let w := reflect q cols rows z
  have hw : w.1 < q := (reflect_valid q cols rows z).mpr hz
  have hwne : Adj q evenHole w = false := by
    have he := reflect_adj cols rows evenHole z h0 hz
    rw [reflect_origin] at he
    exact he.trans hzne
  have hL : w.1%2 = 1 := by
    unfold w cols
    by_cases he : z.1%2=0
    · simp [reflect,he,mirrorCol,hzcol,hz,q]
      omega
    · simp [reflect,he]
      omega
  have hrow : w.2 = 0 ∨ w.2 = 1 := by
    have ht : z.2 = 0 ∨ z.2 = 1 ∨ z.2 = 2 := by omega
    unfold w rows
    rcases ht with h|h|h <;> simp [h,reflect,mirrorRow]
  have hR : (q-w.1)%2 = 0 := by dsimp [q] at hw ⊢; omega
  have hR₀ : 2 ≤ q-w.1 := by omega
  have hnear : w.1 = 1 → w.2 = 1 := by
    intro hh
    rcases hrow with h|h
    · have hc : Adj q evenHole w = true := by simp [Adj,evenHole,columnAdjacent,hh,h]
      rw [hc] at hwne
      contradiction
    · exact h
  obtain ⟨l,hl,hd⟩ := normalized_double_dual hL hR hR₀ hrow hnear
  have hq : w.1 + (q-w.1) = q := by omega
  rw [hq] at hl hd
  let f := fun v => shift q a (reflect q cols rows v)
  have fe : f evenHole = a := by unfold f; rw [reflect_origin,shift_origin ha]
  have fw : f w = b := by unfold f w; rw [reflect_inv,hzb]
  have fi : Function.Injective f := fun _ _ h => reflect_injective q cols rows (shift_injective ha h)
  have fv (v : Vertex) : (f v).1 < q ↔ v.1 < q :=
    (rotateIndex_range ha).trans (reflect_valid q cols rows v)
  have fs (v : Vertex) (hv : v.1 < q) : ∃ u : Vertex, u.1 < q ∧ f u = v := by
    obtain ⟨u,hu,he⟩ := shift_surj_on ha hv
    exact ⟨reflect q cols rows u,(reflect_valid q cols rows u).mpr hu,by unfold f; rw [reflect_inv,he]⟩
  have huu : TwoHoleOrder q a b (l.map f) := by
    have hh := map_two_hole_on fi fv fs hl
    change TwoHoleOrder q (f evenHole) (f w) (l.map f) at hh
    rwa [fe,fw] at hh
  refine ⟨_,huu,dual_map_on f ?_ (fun v hv => ((hl.2 v).mp hv).1) hd⟩
  intro v u hv hu
  unfold f
  exact (shift_adj ha _ _ ((reflect_valid _ _ _ _).mpr hv) ((reflect_valid _ _ _ _).mpr hu)).trans
    (reflect_adj cols rows v u hv hu)

#print axioms odd_two_hole_dual
end ParityOrientation.TorusCoordinates
