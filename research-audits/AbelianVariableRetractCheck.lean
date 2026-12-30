import AbelianTaggedEpimorphismCheck

/-!
# Abelian Nielsen–Schreier, §6: the variable-modulus retract calculation

For the Foundation-free version, the residue operation is taken on the
standard integer coefficients of the ambient free module *before*
applying the retraction. The returned residue is independent of the
auxiliary point; division is in the target free module, not in the
congruence subgroup. We recover exactly the total single-valued lifts
with block sum 1 modulo the prescribed modulus required by §3.

The minimum-residue recursion of §3 is the previously checked proof;
this file verifies the new input to it, not the internal ZF language.
-/
namespace AbelianVariableRetract
open AbelianRingRetract AbelianTaggedEpimorphism
set_option autoImplicit false
universe v w x
variable {I : Type v} {X : I → Type w} [DecidableEq I] [DecidableEq (Sigma X)]
variable {J : Type x}

abbrev CongVec (m : I → Int) := {f : Vec Int (Sigma X) // VarKernel m f}

theorem var_sub {m : I → Int} {f g : Vec Int (Sigma X)}
    (hf : VarKernel m f) (hg : VarKernel m g) : VarKernel m (f.sub g) := by
  intro i b hb
  obtain ⟨r,hr⟩ := block_exists i f
  obtain ⟨s,hs⟩ := block_exists i g
  rw [sum_unique hb (block_sub hr hs)]
  exact multiple_sub (hf i r hr) (hg i s hs)

theorem var_scale {m : I → Int} {f : Vec Int (Sigma X)} (a : Int)
    (hf : VarKernel m f) : VarKernel m (f.scale a) := by
  intro i b hb
  obtain ⟨r,hr⟩ := block_exists i f
  rw [sum_unique hb (block_scale a hr)]
  exact multiple_mul a (hf i r hr)

abbrev unit (i : I) (z : X i) : Vec Int (Sigma X) :=
  Vec.unit ⟨i,z⟩

theorem scaled_unit_mem (m : I → Int) (i : I) (x : X i) :
    VarKernel m ((unit i x).scale (m i)) := by
  intro j b hb
  rw [sum_unique hb (block_scale (m i) (block_unit j (⟨i,x⟩ : Sigma X)))]
  by_cases he : i = j
  · subst j
    simpa using multiple_self (m i)
  · simpa [he] using multiple_zero (m j)

theorem unit_diff_mem (m : I → Int) (i : I) (x y : X i) :
    VarKernel m ((unit i x).sub (unit i y)) := by
  intro j b hb
  rw [sum_unique hb (block_sub (block_unit j (⟨i,x⟩ : Sigma X))
    (block_unit j (⟨i,y⟩ : Sigma X))),Int.sub_self]
  exact multiple_zero (m j)

def scaled_unit (m : I → Int) (i : I) (x : X i) : CongVec (X := X) m :=
  ⟨(unit i x).scale (m i),scaled_unit_mem m i x⟩

section Rem
variable {A : Type w}

def remVec (m : Int) (f : Vec Int A) : Vec Int A where
  coeff i := f.coeff i % m
  finite := by
    obtain ⟨l,hl⟩ := f.finite
    refine ⟨l,fun i hi => hl i (fun h => hi ?_)⟩
    change f.coeff i % m = 0
    rw [h,Int.zero_emod]

def divVec (m : Int) (f : Vec Int A) : Vec Int A where
  coeff i := f.coeff i / m
  finite := by
    obtain ⟨l,hl⟩ := f.finite
    refine ⟨l,fun i hi => hl i (fun h => hi ?_)⟩
    change f.coeff i / m = 0
    rw [h,Int.zero_ediv]

theorem rem_sub (m : Int) (f : Vec Int A) : f.sub (remVec m f) = (divVec m f).scale m := by
  ext i
  change f.coeff i - f.coeff i % m = m * (f.coeff i / m)
  have h := Int.mul_ediv_add_emod (f.coeff i) m
  omega

theorem rem_eq_of_sub_multiple (m : Int) {f g d : Vec Int A} (h : f.sub g = d.scale m) :
    remVec m f = remVec m g := by
  ext i
  have he : f.coeff i - g.coeff i = m * d.coeff i := congrArg (fun v : Vec Int A => v.coeff i) h
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [he, Int.mul_emod_right])

end Rem

theorem linear_map_sub {A : Type v} {B : Type w} (t : LinearMap Int A B) (f g : Vec Int A) :
    t.map (f.sub g) = (t.map f).sub (t.map g) := by
  have he : t.map f = (t.map (f.sub g)).add (t.map g) := by
    rw [← t.add, Vec.sub_add_cancel]
  exact (Vec.sub_eq_iff.mpr he).symm

section Lift
variable {m : I → Int}
variable (q : Vec Int (Sigma X) → Vec Int I) (q_correct : ∀ f, TaggedGraph f (q f))
variable (M : PullbackRetract (X := X) m J)

def sVec (f : CongVec (X := X) m) : Vec Int J :=
  M.s (int_pullback_lift m q q_correct f)

theorem sVec_sub (hm : ∀ i : I, m i ≠ 0) (f g : CongVec (X := X) m) :
    sVec q q_correct M ⟨f.val.sub g.val,var_sub f.property g.property⟩ =
      (sVec q q_correct M f).sub (sVec q q_correct M g) := by
  unfold sVec
  rw [← M.s_sub]
  apply congrArg M.s
  apply lift_unique (fun i _ _ h => Int.eq_of_mul_eq_mul_left (hm i) h)
  rfl

theorem sVec_scale (hm : ∀ i : I, m i ≠ 0) (a : Int) (f : CongVec (X := X) m) :
    sVec q q_correct M ⟨f.val.scale a,var_scale a f.property⟩ =
      (sVec q q_correct M f).scale a := by
  unfold sVec
  rw [← M.s_scale]
  apply congrArg M.s
  apply lift_unique (fun i _ _ h => Int.eq_of_mul_eq_mul_left (hm i) h)
  rfl

theorem t_s (f : CongVec (X := X) m) :
    M.t₁.map (sVec q q_correct M f) = f.val :=
  congrArg Prod.fst (M.retract (int_pullback_lift m q q_correct f))

def residue_at (i : I) (x : X i) : Vec Int (Sigma X) :=
  M.t₁.map (remVec (m i) (sVec q q_correct M (scaled_unit m i x)))

theorem residue_independent (hm : ∀ i : I, m i ≠ 0) (i : I) (x y : X i) :
    residue_at q q_correct M i x = residue_at q q_correct M i y := by
  let d : CongVec (X := X) m := ⟨(unit i x).sub (unit i y), unit_diff_mem m i x y⟩
  have h : (sVec q q_correct M (scaled_unit m i x)).sub
      (sVec q q_correct M (scaled_unit m i y)) = (sVec q q_correct M d).scale (m i) := by
    rw [← sVec_sub q q_correct M hm, ← sVec_scale q q_correct M hm]
    apply congrArg (sVec q q_correct M)
    apply Subtype.ext
    exact (Vec.scale_sub (m i) (unit i x) (unit i y)).symm
  exact congrArg M.t₁.map (rem_eq_of_sub_multiple (m i) h)

/-- Formula for z_i in the paper: r_i was computed using one auxiliary
x in the block, but this relation has exactly one value and needs no
function choosing all such x. -/
def Lift (i : I) (z : Vec Int (Sigma X)) : Prop :=
  ∃ x : X i, z.scale (m i) = residue_at q q_correct M i x

private theorem scale_inj {A : Type w} {a : Int} (ha : a ≠ 0)
    {f g : Vec Int A} (h : f.scale a = g.scale a) : f = g :=
  Vec.ext (fun i => Int.eq_of_mul_eq_mul_left ha (congrArg (fun f : Vec Int A => f.coeff i) h))

theorem lift_unique_value (hm : ∀ i : I, m i ≠ 0) {i : I} {z z' : Vec Int (Sigma X)}
    (h : Lift q q_correct M i z) (h' : Lift q q_correct M i z') : z = z' := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := h'
  exact scale_inj (hm i) (hx.trans ((residue_independent q q_correct M hm i x y).trans hy.symm))

private theorem constructed_lift (i : I) (x : X i) :
    let c := sVec q q_correct M (scaled_unit m i x)
    let v := M.t₁.map (divVec (m i) c)
    ((unit i x).sub v).scale (m i) = residue_at q q_correct M i x := by
  dsimp only
  let c := sVec q q_correct M (scaled_unit m i x)
  let v := M.t₁.map (divVec (m i) c)
  have hd : ((unit i x).scale (m i)).sub (residue_at q q_correct M i x) = v.scale (m i) := by
    have hc := congrArg M.t₁.map (rem_sub (m i) c)
    rw [linear_map_sub,M.t₁.scale,t_s] at hc
    exact hc
  have he := (Vec.sub_eq_iff.mp hd).trans (Vec.add_comm _ _)
  rw [Vec.scale_sub,he,Vec.add_sub_cancel]

theorem lift_total (i : I) (H : Nonempty (X i)) :
    ∃ z, Lift q q_correct M i z := by
  obtain ⟨x⟩ := H
  let c := sVec q q_correct M (scaled_unit m i x)
  exact ⟨(unit i x).sub (M.t₁.map (divVec (m i) c)),x,constructed_lift q q_correct M i x⟩

/-- This is the exact modular block-sum premise for the already-verified
finite-size recursion. In particular the output vector is in the
ambient module; its block sum is not zero modulo m_i. -/
theorem lift_block_sum
    (hmod : ∀ i : I, m i ≠ 0) (i : I) (z : Vec Int (Sigma X))
    (hz : Lift q q_correct M i z) :
    ∃ b : Int, BlockSum i z b ∧ b % m i = 1 % m i := by
  obtain ⟨x,hx⟩ := hz
  let c := sVec q q_correct M (scaled_unit m i x)
  let u := divVec (m i) c
  let v := M.t₁.map u
  have hid : z = (unit i x).sub v :=
    scale_inj (hmod i) (hx.trans (constructed_lift q q_correct M i x).symm)
  obtain ⟨b,hb⟩ := block_exists i v
  have hv : VarKernel m v := (varKernel_iff_lift m v).mpr
    ⟨⟨(M.t₁.map u,M.t₂.map u),M.t_mem u⟩,rfl⟩
  have hd : b % m i = 0 := Int.emod_eq_zero_of_dvd (hv i b hb)
  refine ⟨1 - b,?_ ,?_⟩
  · rw [hid]
    exact block_sub (by simpa using block_unit (R := Int) i (⟨i,x⟩ : Sigma X)) hb
  · rw [Int.sub_emod,hd,Int.sub_zero,Int.emod_emod]

end Lift
end AbelianVariableRetract

#print axioms AbelianVariableRetract.residue_independent
#print axioms AbelianVariableRetract.lift_unique_value
#print axioms AbelianVariableRetract.lift_total
#print axioms AbelianVariableRetract.lift_block_sum
