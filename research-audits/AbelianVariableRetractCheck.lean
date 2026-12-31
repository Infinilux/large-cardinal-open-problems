import AbelianTaggedEpimorphismCheck

/-!
# Abelian Nielsen–Schreier, §6: the variable-modulus retract calculation

For the Foundation-free version, the residue operation is taken on the
standard integer coefficients of the ambient free module *before*
applying the retraction. The returned residue is independent of the
auxiliary point; division is in the target free module, not in the
congruence subgroup. We recover exactly the total single-valued lifts
with block sum 1 modulo the prescribed modulus required by §3.

下文也证明第 3 节有限递降的关键一步：最小余数确定的子集非空，
且严格小于原块；这里不声称已给出 ZF 内部语言中的形式化。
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

/-- 提升向量在原自由模中，其对应块的系数和模该块的整数等于 1。 -/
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

/-- 对有限块按其基数取模。最小余数的位置组成非空真子集；
    枚举仅见证基数，子集谓词本身不使用任何顺序。 -/
theorem ns_min_residue_block (i : I) (l : List (X i)) (hl : l.Nodup)
    (h_all : ∀ x : X i, x ∈ l) (h₂ : 2 ≤ l.length) (h_m : m i = (l.length : Int))
    (hm : ∀ j : I, m j ≠ 0) :
    ∃ z, Lift q q_correct M i z ∧
      let P := fun x : X i => ∀ y : X i,
        z.coeff ⟨i,x⟩ % m i ≤ z.coeff ⟨i,y⟩ % m i
      ∃ s : List (X i), s.Nodup ∧ s ≠ [] ∧ s.length < l.length ∧
        ∀ x, x ∈ s ↔ P x := by
  have h_ne : l ≠ [] := by rintro rfl; simp at h₂
  obtain ⟨a,ha⟩ : ∃ a, a ∈ l := by
    cases l with
    | nil => exact False.elim (h_ne rfl)
    | cons x _ => exact ⟨x,List.mem_cons_self⟩
  obtain ⟨z,hz⟩ := lift_total q q_correct M i ⟨a⟩
  refine ⟨z,hz,?_⟩
  obtain ⟨b,hb,hb₁⟩ := lift_block_sum q q_correct M hm i z hz
  let c := fun x : X i => z.coeff ⟨i,x⟩
  let r := fun x : X i => c x % m i
  change ∃ s : List (X i), s.Nodup ∧ s ≠ [] ∧ s.length < l.length ∧
    ∀ x, x ∈ s ↔ ∀ y, r x ≤ r y
  have h_sum : BlockSum i z ((l.map c).sum) := by
    let t := fun x : X i => (⟨i,x⟩ : Sigma X)
    refine ⟨l.map t, List.Pairwise.map t (fun _ _ hn h => hn (eq_of_heq (Sigma.mk.inj h).2)) hl, ?_, ?_⟩
    · rintro ⟨j,x⟩ hx
      by_cases h : j = i
      · subst j
        exact List.mem_map.mpr ⟨x,h_all x,rfl⟩
      · exact False.elim (hx (by simp [blockRestrict,h]))
    · simp [val,List.map_map,Function.comp_def,t,blockRestrict,c]
  have h_mod : (l.map c).sum % m i = 1 % m i := (sum_unique h_sum hb) ▸ hb₁
  have h_min (s : List (X i)) (x : X i) :
      ∃ y, y ∈ x :: s ∧ ∀ u ∈ x :: s, r y ≤ r u := by
    induction s generalizing x with
    | nil =>
      refine ⟨x,List.mem_cons_self,?_⟩
      intro u hu
      have e : u = x := by simpa using hu
      rw [e]
      exact Int.le_refl _
    | cons v s ih =>
      obtain ⟨y,hy,hyl⟩ := ih v
      by_cases h : r x ≤ r y
      · refine ⟨x,List.mem_cons_self,fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with e | hu
        · subst u; exact Int.le_refl _
        · exact Int.le_trans h (hyl u hu)
      · refine ⟨y,List.mem_cons_of_mem _ hy,fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with e | hu
        · subst u; omega
        · exact hyl u hu
  obtain ⟨y,hy⟩ : ∃ y, ∀ u, r y ≤ r u := by
    cases l with
    | nil => exact False.elim (h_ne rfl)
    | cons x s =>
      obtain ⟨y,_,h⟩ := h_min s x
      exact ⟨y,fun u => h u (h_all u)⟩
  -- 若每个余数都相等，有限求和后必被块的基数整除。
  have h_const (s : List (X i)) (hs : ∀ u ∈ s, r u = r y) :
      (s.map c).sum % m i = ((s.length : Int) * r y) % m i := by
    induction s with
    | nil => simp
    | cons x s ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ]
      rw [Int.add_mul,Int.one_mul]
      calc
        (c x + (s.map c).sum) % m i =
            (r x + (s.map c).sum % m i) % m i := Int.add_emod _ _ _
        _ = (r y + ((s.length : Int) * r y) % m i) % m i := by
          rw [hs x List.mem_cons_self,ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))]
        _ = (((s.length : Int) * r y) % m i + r y % m i) % m i := by
          rw [Int.add_comm (r y)]
          simp only [r,Int.emod_emod]
        _ = ((s.length : Int) * r y + r y) % m i := (Int.add_emod _ _ _).symm
  have h_dich (s : List (X i)) :
      (∀ u ∈ s, r u = r y) ∨ ∃ u ∈ s, r u ≠ r y := by
    induction s with
    | nil => exact Or.inl (by simp)
    | cons x s ih =>
      by_cases h : r x = r y
      · rcases ih with hs | ⟨u,hu,hn⟩
        · exact Or.inl (fun u hu => (List.mem_cons.mp hu).elim (fun e => e ▸ h) (hs u))
        · exact Or.inr ⟨u,List.mem_cons_of_mem _ hu,hn⟩
      · exact Or.inr ⟨x,List.mem_cons_self,h⟩
  have h_var : ∃ x, r x ≠ r y := by
    rcases h_dich l with he | ⟨x,_,hx⟩
    · have h_bad := h_const l he
      rw [← h_m,Int.mul_emod_right,h_mod] at h_bad
      have h_pos : 1 < m i := by omega
      rw [Int.emod_eq_of_lt (by omega) h_pos] at h_bad
      contradiction
    · exact ⟨x,hx⟩
  -- 用一次枚举证明严格缩短；成员由所有点上的比较来刻画。
  let p := fun x => decide (r x = r y)
  have h_mem (x : X i) : x ∈ l.filter p ↔ r x = r y := by
    simp [p,h_all x]
  refine ⟨l.filter p,List.Pairwise.filter p hl,?_,?_,?_⟩
  · intro h
    have hy' := (h_mem y).mpr rfl
    rw [h] at hy'
    exact List.not_mem_nil hy'
  · obtain ⟨x,hx⟩ := h_var
    exact List.length_filter_lt_length_iff_exists.mpr ⟨x,h_all x,by simpa [p] using hx⟩
  · intro x
    exact (h_mem x).trans ⟨fun h u => h.symm ▸ hy u,
      fun h => Int.le_antisymm (h y) (hy x)⟩

end Lift
end AbelianVariableRetract

#print axioms AbelianVariableRetract.residue_independent
#print axioms AbelianVariableRetract.lift_unique_value
#print axioms AbelianVariableRetract.lift_total
#print axioms AbelianVariableRetract.lift_block_sum
