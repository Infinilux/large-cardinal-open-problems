import PolynomialLimit

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
variable [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem count_add (a b : Nat) : countR (R := R) (a+b)=countR a+countR b := by
  induction b with
  | zero => simp [countR]; grind
  | succ b ih =>
    change countR (R := R) (a+b)+1=countR a+(countR b+1)
    rw [ih]; grind

def halfMesh (h : R) : Nat → R
  | 0 => h
  | k+1 => halfMesh h k/2

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem halfMesh_pos {h : R} (hh : 0<h) (k : Nat) : 0<halfMesh h k := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    change 0 < halfMesh h k / 2
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos ih (inv_pos (show (0:R)<2 by grind))

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem halfMesh_double (h : R) (k : Nat) : halfMesh h (k+1)+halfMesh h (k+1)=halfMesh h k := by
  simp only [halfMesh]; grind

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem halfMesh_factor (h : R) (k : Nat) : countR (2^k)*halfMesh h k=h := by
  induction k with
  | zero => simp [halfMesh,countR]; grind
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    have he : 2*2^k=2^k+2^k := by omega
    rw [he,count_add]
    have hh := halfMesh_double h k
    grind

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem halfMesh_small (ha : Archimedean (R := R)) {h δ : R} (hh : 0<h) (hd : 0<δ) :
    ∃ k,0<halfMesh h k ∧ halfMesh h k<δ := by
  obtain ⟨N,hN⟩ := ha (h/δ)
  have hpow := two_pow_ge N
  have hm := count_mono (R := R) (show N≤2^N by omega)
  have hc : h/δ<countR (R := R) (2^N) := by grind
  have hcmp := OrderedRing.mul_lt_mul_of_pos_right hc hd
  have he : h/δ*δ=h := by grind
  rw [he] at hcmp
  have hfac := halfMesh_factor h N
  have hcpos : 0<countR (R := R) (2^N) := by
    have h₂ : 0<2^N := Nat.two_pow_pos N
    cases he' : 2^N with
    | zero => omega
    | succ n => exact count_pos n
  have hp := halfMesh_pos hh N
  refine ⟨N,hp,?_⟩
  by_cases hneg : halfMesh h N<δ
  · exact hneg
  · have hle : δ≤halfMesh h N := by grind
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left hle (show 0≤countR (R := R) (2^N) by grind)
    grind

omit [DecidableEq R] in
theorem dyadic_grid_zero (ha : Archimedean (R := R)) (m : Nat) (u : R → R) (x h : R)
    (hz : ∀ d y,pureDiff m d u y=0) (hi : ∀ j : Nat,j<m → u (x+j • h)=0) :
    ∀ k n : Nat,u (x+n • halfMesh h k)=0 := by
  intro k
  induction k with
  | zero =>
    intro n
    change u (x+n • h)=0
    have hf : ∀ j, diffN m (fun n => u (x+n • h)) j=0 := by
      intro j; rw [diffN_along]; exact hz _ _
    have hb := zero_initial_bound m n (fun j => u (x+j • h)) 0
      (IsPreorder.le_refl _) hi (fun j _ => by rw [hf]; unfold within; grind) n (Nat.le_refl _)
    unfold within at hb
    grind
  | succ k ih =>
    apply grid_zero_unique ha m u x (halfMesh h (k+1)) (hz _) (hz _)
    intro j hj
    have hh := halfMesh_double h k
    have he : (2*j:Nat) • halfMesh h (k+1)=j • halfMesh h k := by
      rw [← hh]
      simp only [← IntModule.zsmul_natCast_eq_nsmul,Int.natCast_mul,IntModule.zsmul_add]
      grind
    rw [he]
    exact ih j

/-- Polynomial reproduction along a real ray: dense dyadic subdivisions
and continuity eliminate the need for a separate polynomial root theorem. -/
theorem ray_zero (ha : Archimedean (R := R)) (m : Nat) (u : R → R) (x h : R)
    (hh : 0<h) (hz : ∀ d y,pureDiff m d u y=0)
    (hi : ∀ j : Nat,j<m → u (x+j • h)=0)
    (hc : ∀ y,x≤y → continuousAt u y) :
    ∀ y,x≤y → u y=0 := by
  intro y hy
  by_cases hzero : u y=0
  · exact hzero
  · exfalso
    have hp : 0<magnitude (u y) := by
      unfold magnitude; split <;> grind
    obtain ⟨δ,hδ,hnear⟩ := hc y hy (magnitude (u y)) hp
    obtain ⟨k,hk,hk'⟩ := halfMesh_small ha hh hδ
    obtain ⟨n,hn,hn'⟩ := mesh_cross ha hk (show 0≤y-x by grind)
    let z := x+countR n*halfMesh h k
    have hzn : near z y δ := by dsimp [z]; unfold near; grind
    have hzz : u z=0 := by
      have he : countR n*halfMesh h k=n • halfMesh h k := by
        rw [count_smul]
        -- natural scalar multiplication distributes through field multiplication
        simp only [← IntModule.zsmul_natCast_eq_nsmul]
        grind
      dsimp [z]; rw [he]; exact dyadic_grid_zero ha m u x h hz hi k n
    have hn := hnear z hzn
    rw [hzz] at hn
    unfold near magnitude at hn
    split at hn <;> grind

#print axioms ray_zero

def halfBase (side : Bool) : R := if side then 1 else 0

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem half_grid_mem (m : Nat) (side : Bool) {j : Nat} (hj : j<m) :
    halfBase (R := R) side+j • (1:R) ∈ halfNodes m side := by
  have hm := nodes_mem (R := R) 1 m hj
  rw [Nat.one_mul] at hm
  apply List.mem_map.mpr
  refine ⟨countR j,hm,?_⟩
  rw [count_smul]
  cases side <;> simp [halfBase] <;> grind

theorem half_reproduction (ha : Archimedean (R := R)) (m : Nat) (side : Bool)
    (p : R → R) (hp : ∀ h x,pureDiff m h p x=0)
    (hc : ∀ x,continuousAt p x) (x : R) (hx : halfBase side≤x) :
    interpolate (halfNodes m side) p x=p x := by
  let q := interpolate (halfNodes m side) p
  have hq : ∀ h x,pureDiff m h q x=0 := by
    intro h x
    have h := interpolation_degree (halfNodes m side) p h x
    rw [halfNodes_length] at h
    exact h
  have hz : ∀ h x,pureDiff m h (fun y => p y-q y) x=0 := by
    intro h y
    change mixed (List.replicate m h) (fun y => p y-q y) y=0
    rw [mixed_sub]
    change pureDiff m h p y-pureDiff m h q y=0
    rw [hp,hq]; grind
  have hi : ∀ j : Nat,j<m → p (halfBase side+j • (1:R))-q (halfBase side+j • (1:R))=0 := by
    intro j hj
    have he := interpolation_exact (halfNodes m side) p (halfNodes_nodup m side) (half_grid_mem m side hj)
    change q (halfBase side+j • (1:R))=_ at he
    grind
  have hcont : ∀ y,halfBase side≤y → continuousAt (fun y => p y-q y) y := by
    intro y _
    apply sequential_continuity ha
    intro s hs
    exact lim_sub (lim_continuous hs (hc y)) (interpolation_lim _ _ hs)
  have h := ray_zero ha m (fun y => p y-q y) (halfBase side) 1
    (OrderedRing.zero_lt_one) hz hi hcont x hx
  change p x-q x=0 at h
  change q x=p x
  grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableRel (α := R) (· ≤ ·)] in
theorem interpolate_sub (ns : List R) (u v : R → R) (x : R) :
    interpolate ns (fun y => u y-v y) x=interpolate ns u x-interpolate ns v x := by
  unfold interpolate
  have hh : ∀ as : List R,interpolateAux ns (fun y => u y-v y) as x=
      interpolateAux ns u as x-interpolateAux ns v as x := by
    intro as
    induction as with
    | nil => simp [interpolateAux]; grind
    | cons a as ih => simp only [interpolateAux,ih]; grind
  exact hh ns

/-- Quantitative dyadic cell refinement in normalized coordinates.
Coarse nodes are 0,2,...,2(m−1); each child has m unit-spaced nodes
starting at 0 or 1. The bound is uniform on each child cell and
depends only on m and the field, not the data z or the cell. -/
def refinementConstant (m : Nat) (side : Bool) : R :=
  evenConstant m (2*m-1)*majorant (halfNodes m side) (countR (2*m-1)) (halfNodes m side)

theorem refinement_bound (ha : Archimedean (R := R)) (m : Nat) (hm : 2≤m)
    (z : R → R) (E : R) (hE : 0≤E)
    (hd : ∀ j,j+m≤2*m-1 → within E (diffN m (fun n => z (countR n)) j))
    (side : Bool) (x : R) (hx : halfBase side≤x ∧ x≤halfBase side+1) :
    within (refinementConstant m side*E)
      (interpolate (halfNodes m side) z x-interpolate (indexNodes 2 m) z x) := by
  let L := 2*m-1
  let p := interpolate (indexNodes 2 m) z
  let B := evenConstant (R := R) m L*E
  have hp : ∀ h y,pureDiff m h p y=0 := by
    intro h y
    have hh := interpolation_degree (indexNodes 2 m) z h y
    rw [nodes_length] at hh
    exact hh
  have hzero : ∀ j,j<m → z (countR (2*j))-p (countR (2*j))=0 := by
    intro j hj
    have heq := interpolation_exact (indexNodes 2 m) z (nodes_nodup (by decide : 0<2) m)
      (nodes_mem 2 m hj)
    change p _=z _ at heq
    grind
  have hd' : ∀ j,j+m≤L → within E (diffN m (fun n => z (countR n)-p (countR n)) j) := by
    intro j hj
    have hh := poly_seq_zero p m (hp 1) j
    rw [diffN_sub]
    change within E (diffN m (fun n => z (countR n)) j-diffN m (fun n => p (countR n)) j)
    rw [hh]
    have heq : diffN m (fun n => z (countR n)) j-0=diffN m (fun n => z (countR n)) j := by grind
    rw [heq]; exact hd j hj
  have hb := even_array_bound ha m L (by dsimp [L]; omega) (fun y => z y-p y) E hE hzero hd'
  have hnodes : ∀ a : R, a ∈ halfNodes m side → 0≤a ∧ a≤countR L := by
    intro a hmem
    obtain ⟨j,hj,rfl⟩ := halfNodes_mem m side a hmem
    refine ⟨count_nonneg _,count_mono ?_⟩
    dsimp [L]; cases side <;> simp <;> omega
  have hbound : ∀ a ∈ halfNodes m side,within B (z a-p a) := by
    intro a hmem
    obtain ⟨j,hj,rfl⟩ := halfNodes_mem m side a hmem
    apply hb
    dsimp [L]; cases side <;> simp <;> omega
  have hB : 0≤B := OrderedRing.mul_nonneg (evenConstant_nonneg m L) hE
  have hx0 : 0≤x := by cases side <;> simp [halfBase] at hx <;> grind
  have hxL : x≤countR L := by
    have hL : 2≤L := by dsimp [L]; omega
    have hL' := count_mono (R := R) hL
    have htwo : countR (R := R) 2=2 := by simp [countR]; grind
    rw [htwo] at hL'
    cases side <;> simp [halfBase] at hx <;> grind
  have hi := interpolation_uniform (halfNodes m side) (fun y => z y-p y) B x (countR L)
    hB (count_nonneg L) ⟨hx0,hxL⟩ hnodes hbound
  have hrepro := half_reproduction ha m side p hp (fun y => interpolation_continuous ha _ _ y) x hx.1
  rw [interpolate_sub,hrepro] at hi
  have heq : refinementConstant m side*E=B*majorant (halfNodes m side) (countR L) (halfNodes m side) := by
    unfold refinementConstant B L; grind
  rw [heq]
  exact hi

#print axioms refinement_bound
end Frechet
