import UniformLimit

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def continuousWithin (J : R → Prop) (f : R → R) (x : R) : Prop :=
  ∀ ε : R,0<ε → ∃ δ : R,0<δ ∧ ∀ y,J y → near y x δ → near (f y) (f x) ε

/-- A uniform controlled limit of continuous functions remains continuous
on the same set. The proof uses explicit epsilon/three estimates. -/
theorem uniform_continuous (J : R → Prop) (S : Nat → R → R) (g : R → R)
    (T : Nat → R) (N : Nat)
    (hlim : converges T 0)
    (hcont : ∀ k,N≤k → ∀ x,J x → continuousWithin J (S k) x)
    (herror : ∀ k,N≤k → ∀ x,J x → within (T k) (g x-S k x)) :
    ∀ x,J x → continuousWithin J g x := by
  intro x hx ε he
  have h3 : (0:R)<3 := by grind
  have hp : 0<ε/3 := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos he (inv_pos h3)
  obtain ⟨M,hM⟩ := hlim (ε/3) hp
  let k := max N M
  have hk : N≤k := Nat.le_max_left _ _
  have hsmall := hM k (Nat.le_max_right _ _)
  obtain ⟨δ,hδ,hd⟩ := hcont k hk x hx (ε/3) hp
  refine ⟨δ,hδ,?_⟩
  intro y hy hnear
  have h₁ := herror k hk x hx
  have h₂ := herror k hk y hy
  have h₃ := hd y hy hnear
  have heq : ε/3+ε/3+ε/3=ε := by grind
  unfold near within at *
  grind

theorem within_open_continuous (I : OpenInterval R) (f : R → R) (x : R)
    (hx : I.contains x) (hf : continuousWithin I.contains f x) : continuousAt f x := by
  intro ε hε
  obtain ⟨d,hd,h₁⟩ := hf ε hε
  obtain ⟨e,he,h₂⟩ := I.isOpen x hx
  classical
  let δ := if d≤e then d else e
  have hδ : 0<δ := by dsimp [δ]; split <;> assumption
  have hδd : δ≤d := by dsimp [δ]; split <;> grind
  have hδe : δ≤e := by dsimp [δ]; split <;> grind
  refine ⟨δ,hδ,?_⟩
  intro y hy
  have hye : near y x e := by unfold near at *; grind
  have hyd : near y x d := by unfold near at *; grind
  exact h₁ y (h₂ y hye) hyd

noncomputable def minR (a b : R) : R := by
  classical exact if a≤b then a else b

omit [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem minR_pos {a b : R} (ha : 0<a) (hb : 0<b) : 0<minR a b := by
  unfold minR; split <;> assumption

theorem minR_left (a b : R) : minR a b≤a := by
  unfold minR; split <;> grind

theorem minR_right (a b : R) : minR a b≤b := by
  unfold minR; split <;> grind

theorem near_mono {x y a b : R} (h : near x y a) (hab : a≤b) : near x y b := by
  unfold near at *; grind

variable [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)]

theorem cellInterp_continuous (ha : Archimedean (R := R)) (f : R → R) (m : Nat)
    (a h x : R) : continuousAt (cellInterp f m a h) x := by
  apply sequential_continuity ha
  intro u hu
  have hs := lim_mul (lim_sub hu (lim_const a)) (lim_const h⁻¹)
  have hfun : (fun n => (u n-a)*h⁻¹)=(fun n => (u n-a)/h) := by funext n; rw [Field.div_eq_mul_inv]
  rw [hfun,← Field.div_eq_mul_inv] at hs
  exact interpolation_lim (indexNodes 1 m) (fun t => f (a+h*t)) hs

omit [DecidableRel (α := R) (· ≤ ·)] in
theorem cellInterp_at_right (f : R → R) {m : Nat} (hm : 2≤m) (a h : R) (hh : 0<h) :
    cellInterp f m a h (a+h)=f (a+h) := by
  unfold cellInterp
  have he : ((a+h)-a)/h=(1:R) := by grind
  rw [he]
  have hm' : (1:R)∈indexNodes 1 m := by
    have hmem := nodes_mem (R := R) 1 m (show 1<m by omega)
    have he : countR (R := R) (1*1)=1 := by simp [countR]; grind
    rwa [he] at hmem
  rw [interpolation_exact _ _ (nodes_nodup (by decide) m) hm']
  grind

theorem grid_cell_formula (ha : Archimedean (R := R)) (f : R → R) (m : Nat)
    {b h y : R} (hh : 0<h) {k : Nat} (hk : IsCell b h y k) :
    gridInterp ha f m b h y=cellInterp f m (baseAt b h k) h y := by
  have hbase : b≤baseAt b h k := by
    have hn := OrderedRing.mul_nonneg (count_nonneg (R := R) k) (show 0≤h by grind)
    unfold baseAt; grind
  have hy : b≤y := by exact IsPreorder.le_trans _ _ _ hbase hk.1
  have he := cell_unique hh (cell_spec ha hh hy) hk
  unfold gridInterp; rw [he]

/-- The glued piecewise Lagrange interpolant is continuous at every
point strictly to the right of its base. At a grid seam, the two
ordinary interpolants both have the exact original node value. -/
theorem gridInterp_continuous (ha : Archimedean (R := R)) (f : R → R) (m : Nat) (hm : 2≤m)
    (b h x : R) (hh : 0<h) (hx : b<x) :
    continuousAt (gridInterp ha f m b h) x := by
  let k := cell ha b h x
  let a := baseAt b h k
  have hb : b≤x := by grind
  have hk := cell_spec ha hh hb
  change a≤x ∧ x<baseAt b h (k+1) at hk
  rw [base_next] at hk
  have hxform := grid_cell_formula ha f m hh (cell_spec ha hh hb)
  change gridInterp ha f m b h x=cellInterp f m a h x at hxform
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := cellInterp_continuous ha f m a h x ε hε
  by_cases hax : a<x
  · let d := minR δ (minR (x-a) (a+h-x))
    have hd : 0<d := minR_pos hδ (minR_pos (by grind) (by grind))
    refine ⟨d,hd,?_⟩
    intro y hy
    have hdδ := minR_left δ (minR (x-a) (a+h-x))
    have hd₁ := IsPreorder.le_trans _ _ _ (minR_right δ _) (minR_left (x-a) (a+h-x))
    have hd₂ := IsPreorder.le_trans _ _ _ (minR_right δ _) (minR_right (x-a) (a+h-x))
    have hcell : IsCell b h y k := by
      change a≤y ∧ y<baseAt b h (k+1)
      rw [base_next]
      have h1 := near_mono hy hd₁
      have h2 := near_mono hy hd₂
      unfold near at *
      grind
    rw [grid_cell_formula ha f m hh hcell,hxform]
    exact hc y (near_mono hy hdδ)
  · have he : x=a := by grind
    have hkpos : 0<k := by
      by_cases hk0 : k=0
      · have hbase : a=b := by
          dsimp [a]; rw [hk0]; simp [baseAt,countR]; grind
        grind
      · omega
    let l := k-1
    let c := baseAt b h l
    have hl : l+1=k := by dsimp [l]; omega
    have hca : c+h=a := by
      have hh' := base_next b h l
      rw [hl] at hh'; exact hh'.symm
    have hright : cellInterp f m a h x=f x := by
      rw [he]; exact cellInterp_at_grid f (by omega) a h (by grind)
    have hleft : cellInterp f m c h x=f x := by
      have hxc : x=c+h := he.trans hca.symm
      rw [hxc]; exact cellInterp_at_right f hm c h hh
    obtain ⟨η,hη,hc'⟩ := cellInterp_continuous ha f m c h x ε hε
    let d := minR h (minR δ η)
    refine ⟨d,minR_pos hh (minR_pos hδ hη),?_⟩
    intro y hy
    have hdh := minR_left h (minR δ η)
    have hdδ := IsPreorder.le_trans _ _ _ (minR_right h _) (minR_left δ η)
    have hdη := IsPreorder.le_trans _ _ _ (minR_right h _) (minR_right δ η)
    by_cases hyx : y<x
    · have hcell : IsCell b h y l := by
        change c≤y ∧ y<baseAt b h (l+1)
        rw [hl]
        have hh' := near_mono hy hdh
        unfold near at hh'
        exact ⟨by grind,by grind⟩
      rw [grid_cell_formula ha f m hh hcell,hxform,hright,← hleft]
      exact hc' y (near_mono hy hdη)
    · have hcell : IsCell b h y k := by
        change a≤y ∧ y<baseAt b h (k+1)
        rw [base_next]
        have hh' := near_mono hy hdh
        unfold near at hh'
        grind
      rw [grid_cell_formula ha f m hh hcell,hxform]
      exact hc y (near_mono hy hdδ)

#print axioms gridInterp_continuous
end Frechet
