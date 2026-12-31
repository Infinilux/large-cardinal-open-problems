import Std

/-! 阿贝尔 Nielsen–Schreier 猜想的类型层归约。
逐块见证一律用关系描述，绝不先从各块同时挑出元素。 -/
namespace AbelianChoice
universe u v w
set_option autoImplicit false

def Covers {α : Type u} (f : α → Int) (l : List α) : Prop :=
  ∀ x, f x ≠ 0 → x ∈ l

structure Vec (α : Type u) where
  coeff : α → Int
  finite : ∃ l : List α, Covers coeff l

@[ext] theorem Vec.ext {α : Type u} {f g : Vec α}
    (h : ∀ x, f.coeff x = g.coeff x) : f = g := by
  cases f; cases g
  congr
  exact funext h

private theorem covers_mono {α : Type u} {f : α → Int} {l r : List α}
    (h : Covers f l) (inc : ∀ a, a ∈ l → a ∈ r) : Covers f r :=
  fun a hn => inc a (h a hn)

theorem nodup_cover {α : Type u} [DecidableEq α] (l : List α) :
    ∃ r : List α, r.Nodup ∧ ∀ a, a ∈ l → a ∈ r := by
  induction l with
  | nil => exact ⟨[], List.nodup_nil, by simp⟩
  | cons a l ih =>
    obtain ⟨r, hn, hc⟩ := ih
    by_cases ha : a ∈ r
    · refine ⟨r, hn, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with h | h
      · exact h ▸ ha
      · exact hc b h
    · refine ⟨a :: r, List.nodup_cons.mpr ⟨ha, hn⟩, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons.mpr (Or.inr (hc b h))

def Vec.sub {α : Type u} (f g : Vec α) : Vec α where
  coeff x := f.coeff x - g.coeff x
  finite := by
    obtain ⟨l, hl⟩ := f.finite
    obtain ⟨r, hr⟩ := g.finite
    refine ⟨l ++ r, fun a ha => ?_⟩
    by_cases h : f.coeff a = 0
    · exact List.mem_append_right _ (hr a (by simpa [h] using ha))
    · exact List.mem_append_left _ (hl a h)

def Vec.scale {α : Type u} (m : Int) (f : Vec α) : Vec α where
  coeff x := m * f.coeff x
  finite := by
    obtain ⟨l, hl⟩ := f.finite
    exact ⟨l, fun a ha => hl a (fun h => ha (by simp [h]))⟩

def Vec.rem {α : Type u} (m : Int) (f : Vec α) : Vec α where
  coeff x := f.coeff x % m
  finite := by
    obtain ⟨l, hl⟩ := f.finite
    exact ⟨l, fun a ha => hl a (fun h => ha (by simp [h]))⟩

def Vec.div {α : Type u} (m : Int) (f : Vec α) : Vec α where
  coeff x := f.coeff x / m
  finite := by
    obtain ⟨l, hl⟩ := f.finite
    exact ⟨l, fun a ha => hl a (fun h => ha (by simp [h]))⟩

def Vec.unit {α : Type u} [DecidableEq α] (a : α) : Vec α where
  coeff x := if x = a then 1 else 0
  finite := by
    refine ⟨[a], fun x hx => ?_⟩
    by_cases h : x = a <;> simp_all

def val {α : Type u} (f : α → Int) (l : List α) : Int :=
  (l.map f).sum

def Sum {α : Type u} (f : α → Int) (z : Int) : Prop :=
  ∃ l : List α, l.Nodup ∧ Covers f l ∧ val f l = z

private theorem perm_val {α : Type u} (f : α → Int) {l r : List α}
    (h : l.Perm r) : val f l = val f r := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [val, List.map_cons, List.sum_cons] at *
    rw [ih]
  | swap a b l => simp only [val, List.map_cons, List.sum_cons]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

private theorem filt_nodup {α : Type u} (p : α → Bool) {l : List α}
    (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a r ih =>
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp h
    cases hp : p a
    · simpa [List.filter_cons, hp] using ih hr
    · simpa [List.filter_cons, hp, List.nodup_cons, List.mem_filter, ha] using ih hr

private theorem val_filter {α : Type u} (f : α → Int) (l : List α) :
    val f (l.filter (fun x => decide (f x ≠ 0))) = val f l := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    by_cases h : f a = 0 <;> simp [h, val] at * <;> exact ih

private theorem perm_head {α : Type u} {a : α} {l : List α} (ha : a ∈ l) :
    ∃ t, l.Perm (a :: t) := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons b r ih =>
    rcases List.mem_cons.mp ha with hh | hh
    · subst b
      exact ⟨r, List.Perm.refl _⟩
    · obtain ⟨t, hp⟩ := ih hh
      exact ⟨b :: t, (List.Perm.cons b hp).trans (List.Perm.swap a b t)⟩

theorem perm_exact {α : Type u} {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ r) :
    l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact List.Perm.nil
    | cons a r => exact False.elim (List.not_mem_nil ((h a).mpr List.mem_cons_self))
  | cons a l ih =>
    obtain ⟨s, hs⟩ := perm_head ((h a).mp List.mem_cons_self)
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨hb, hs'⟩ := List.nodup_cons.mp (hs.nodup_iff.mp hr)
    apply (List.Perm.cons a (ih hl' hs' ?_)).trans hs.symm
    intro x
    constructor
    · intro hx
      have hx₁ := hs.mem_iff.mp ((h x).mp (List.mem_cons_of_mem a hx))
      rcases List.mem_cons.mp hx₁ with he | he
      · exact False.elim (ha (he ▸ hx))
      · exact he
    · intro hx
      have hx₁ := (h x).mpr (hs.mem_iff.mpr (List.mem_cons_of_mem a hx))
      rcases List.mem_cons.mp hx₁ with he | he
      · exact False.elim (hb (he ▸ hx))
      · exact he

theorem sum_unique {α : Type u} {f : α → Int} {a b : Int}
    (ha : Sum f a) (hb : Sum f b) : a = b := by
  obtain ⟨l, hn, hl, rfl⟩ := ha
  obtain ⟨r, hm, hr, rfl⟩ := hb
  let p : α → Bool := fun x => decide (f x ≠ 0)
  have hp : (l.filter p).Perm (r.filter p) := by
    apply perm_exact (filt_nodup p hn) (filt_nodup p hm)
    intro x
    simp only [List.mem_filter, p, decide_eq_true_eq]
    exact ⟨fun h => ⟨hr x h.2, h.2⟩, fun h => ⟨hl x h.2, h.2⟩⟩
  exact (val_filter f l).symm.trans ((perm_val f hp).trans (val_filter f r))

private theorem val_sub {α : Type u} (f g : α → Int) (l : List α) :
    val (fun x => f x - g x) l = val f l - val g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [val, List.map_cons, List.sum_cons] at *
    omega

private theorem val_scale {α : Type u} (a : Int) (f : α → Int) (l : List α) :
    val (fun x => a * f x) l = a * val f l := by
  induction l with
  | nil => simp [val]
  | cons x l ih =>
    simp only [val, List.map_cons, List.sum_cons, Int.mul_add] at *
    rw [ih]

theorem sum_scale {α : Type u} {f : α → Int} {z : Int} (m : Int)
    (h : Sum f z) : Sum (fun x => m * f x) (m * z) := by
  obtain ⟨l, hn, hl, hz⟩ := h
  exact ⟨l, hn, fun a ha => hl a (fun h => ha (by simp [h])), by rw [val_scale, hz]⟩

theorem sum_sub {α : Type u} [DecidableEq α] {f g : α → Int} {a b : Int}
    (hf : Sum f a) (hg : Sum g b) : Sum (fun x => f x - g x) (a - b) := by
  have hf' := hf
  have hg' := hg
  obtain ⟨l, _, hl, _⟩ := hf'
  obtain ⟨r, _, hr, _⟩ := hg'
  obtain ⟨s, hn, hs⟩ := nodup_cover (l ++ r)
  have hs₁ := covers_mono hl (fun _ h => hs _ (List.mem_append_left _ h))
  have hs₂ := covers_mono hr (fun _ h => hs _ (List.mem_append_right _ h))
  refine ⟨s, hn, fun x hx => ?_, ?_⟩
  · by_cases h : f x = 0
    · exact hs₂ x (by simpa [h] using hx)
    · exact hs₁ x h
  · rw [val_sub, sum_unique ⟨s, hn, hs₁, rfl⟩ hf, sum_unique ⟨s, hn, hs₂, rfl⟩ hg]

private theorem sum_exists {α : Type u} [DecidableEq α] (f : α → Int)
    (h : ∃ l, Covers f l) : ∃ z, Sum f z := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨r, hn, hr⟩ := nodup_cover l
  exact ⟨val f r, r, hn, covers_mono hl hr, rfl⟩


section Blocks
variable {I : Type u} {X : I → Type v} [DecidableEq I] [DecidableEq (Sigma X)]

def restriction (i : I) (f : Vec (Sigma X)) (x : Sigma X) : Int :=
  if x.1 = i then f.coeff x else 0

def BlockSum (i : I) (f : Vec (Sigma X)) (z : Int) : Prop :=
  Sum (restriction i f) z

theorem block_exists (i : I) (f : Vec (Sigma X)) : ∃ z : Int, BlockSum i f z := by
  apply sum_exists
  obtain ⟨l, hl⟩ := f.finite
  exact ⟨l, fun x hx => hl x (fun h => hx (by simp [restriction, h]))⟩

theorem block_sub {i : I} {f g : Vec (Sigma X)} {a b : Int}
    (hf : BlockSum i f a) (hg : BlockSum i g b) : BlockSum i (f.sub g) (a - b) := by
  have h : restriction i (f.sub g) = fun x => restriction i f x - restriction i g x := by
    funext x
    by_cases hx : x.1 = i <;> simp [restriction, Vec.sub, hx]
  unfold BlockSum
  rw [h]
  exact sum_sub hf hg

omit [DecidableEq (Sigma X)] in
theorem block_scale {i : I} {f : Vec (Sigma X)} {a : Int} (m : Int)
    (hf : BlockSum i f a) : BlockSum i (f.scale m) (m * a) := by
  have h : restriction i (f.scale m) = fun x => m * restriction i f x := by
    funext x
    by_cases hx : x.1 = i <;> simp [restriction, Vec.scale, hx]
  unfold BlockSum
  rw [h]
  exact sum_scale m hf

theorem block_unit (i : I) (y : Sigma X) :
    BlockSum i (Vec.unit y) (if y.1 = i then 1 else 0) := by
  refine ⟨[y], by simp, fun x hx => ?_, by simp [val, restriction, Vec.unit]⟩
  by_cases h : x = y
  · simp [h]
  · exact False.elim (hx (by simp [restriction, Vec.unit, h]))

def Kernel (m : I → Int) (f : Vec (Sigma X)) : Prop :=
  ∀ i z, BlockSum i f z → z % m i = 0

theorem kernel_sub {m : I → Int} {f g : Vec (Sigma X)} (hf : Kernel m f) (hg : Kernel m g) :
    Kernel m (f.sub g) := by
  intro i z hz
  obtain ⟨a,ha⟩ := block_exists i f
  obtain ⟨b,hb⟩ := block_exists i g
  rw [sum_unique hz (block_sub ha hb), Int.sub_emod, hf i a ha, hg i b hb]
  simp

theorem kernel_scale {m : I → Int} {f : Vec (Sigma X)} (hf : Kernel m f) (k : Int) :
    Kernel m (f.scale k) := by
  intro i z hz
  obtain ⟨a,ha⟩ := block_exists i f
  rw [sum_unique hz (block_scale k ha), Int.mul_emod, hf i a ha]
  simp

theorem mul_unit_mem (m : I → Int) (i : I) (x : X i) :
    Kernel m ((Vec.unit ⟨i,x⟩).scale (m i)) := by
  intro j z hz
  have he := sum_unique hz (block_scale (m i) (block_unit j (⟨i,x⟩ : Sigma X)))
  rw [he]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

theorem unit_diff_mem (m : I → Int) (i : I) (x y : X i) :
    Kernel m ((Vec.unit ⟨i,x⟩).sub (Vec.unit ⟨i,y⟩)) := by
  intro j z hz
  have he := sum_unique hz (block_sub (block_unit j (⟨i,x⟩ : Sigma X))
    (block_unit j (⟨i,y⟩ : Sigma X)))
  rw [he]
  simp

/-- 基的有限支撑整数坐标映到自由群中，像恰为同余子群。 -/
structure FreeCoordinates (m : I → Int) (B : Type w) where
  toVec : Vec B → Vec (Sigma X)
  injective : ∀ a b, toVec a = toVec b → a = b
  sub : ∀ a b, toVec (a.sub b) = (toVec a).sub (toVec b)
  scale : ∀ k a, toVec (a.scale k) = (toVec a).scale k
  range : ∀ f, Kernel m f ↔ ∃ a, toVec a = f

private theorem sub_rem {α : Type u} (m : Int) (c : Vec α) :
    c.sub (c.rem m) = (c.div m).scale m := by
  ext x
  change c.coeff x - c.coeff x % m = m * (c.coeff x / m)
  have hh := Int.mul_ediv_add_emod (c.coeff x) m
  omega

private theorem same_rem {α : Type u} {m : Int} {c d w : Vec α}
    (h : c.sub d = w.scale m) : c.rem m = d.rem m := by
  ext x
  have hc := congrArg (fun v : Vec α => v.coeff x) h
  change c.coeff x - d.coeff x = m * w.coeff x at hc
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [hc, Int.mul_emod_right])

variable {m : I → Int} {B : Type w} (A : FreeCoordinates (X := X) m B)

def FreeCoordinates.Residue (i : I) (r : Vec (Sigma X)) : Prop :=
  ∃ (x : X i) (c : Vec B),
    A.toVec c = (Vec.unit (⟨i,x⟩ : Sigma X)).scale (m i) ∧
    r = A.toVec (c.rem (m i))

theorem FreeCoordinates.residue_unique {i : I} {r s : Vec (Sigma X)}
    (hr : A.Residue i r) (hs : A.Residue i s) : r = s := by
  obtain ⟨x,c,hc,rfl⟩ := hr
  obtain ⟨y,d,hd,rfl⟩ := hs
  obtain ⟨w,hw⟩ := (A.range _).mp (unit_diff_mem m i x y)
  have h : c.sub d = w.scale (m i) := by
    apply A.injective
    rw [A.sub, A.scale, hc, hd, hw]
    ext z
    change m i * (Vec.unit (⟨i,x⟩ : Sigma X)).coeff z -
        m i * (Vec.unit (⟨i,y⟩ : Sigma X)).coeff z =
      m i * ((Vec.unit (⟨i,x⟩ : Sigma X)).coeff z -
        (Vec.unit (⟨i,y⟩ : Sigma X)).coeff z)
    rw [Int.mul_sub]
  exact congrArg A.toVec (same_rem h)

def FreeCoordinates.Lift (i : I) (z : Vec (Sigma X)) : Prop :=
  A.Residue i (z.scale (m i))

theorem FreeCoordinates.lift_unique {i : I} (hm : m i ≠ 0) {z z' : Vec (Sigma X)}
    (hz : A.Lift i z) (hz' : A.Lift i z') : z = z' := by
  have h := A.residue_unique hz hz'
  ext x
  apply Int.eq_of_mul_eq_mul_left hm
  exact congrArg (fun v : Vec (Sigma X) => v.coeff x) h

theorem FreeCoordinates.lift_exists (i : I) (H : Nonempty (X i)) :
    ∃ z, A.Lift i z := by
  obtain ⟨x⟩ := H
  obtain ⟨c,hc⟩ := (A.range _).mp (mul_unit_mem m i x)
  have hcalc : ( (Vec.unit (⟨i,x⟩ : Sigma X)).scale (m i)).sub (A.toVec (c.rem (m i))) =
      (A.toVec (c.div (m i))).scale (m i) := by
    rw [← hc, ← A.sub, sub_rem, A.scale]
  let z := (Vec.unit (⟨i,x⟩ : Sigma X)).sub (A.toVec (c.div (m i)))
  refine ⟨z, x,c,hc,?_⟩
  ext y
  have hh := congrArg (fun v : Vec (Sigma X) => v.coeff y) hcalc
  simp only [Vec.sub, Vec.scale] at hh
  change m i * ((Vec.unit (⟨i,x⟩ : Sigma X)).coeff y - (A.toVec (c.div (m i))).coeff y)
    = (A.toVec (c.rem (m i))).coeff y
  rw [Int.mul_sub]
  omega

theorem FreeCoordinates.lift_block {i : I} (hm : m i ≠ 0) {z : Vec (Sigma X)} (hz : A.Lift i z) :
    ∃ a : Int, BlockSum i z a ∧ a % m i = 1 % m i := by
  obtain ⟨x,c,hc,hr⟩ := hz
  let f := A.toVec (c.div (m i))
  have hcalc : ((Vec.unit (⟨i,x⟩ : Sigma X)).scale (m i)).sub (z.scale (m i)) =
      f.scale (m i) := by
    change _ = (A.toVec (c.div (m i))).scale (m i)
    rw [hr, ← hc, ← A.sub, sub_rem, A.scale]
  have hident : z = (Vec.unit (⟨i,x⟩ : Sigma X)).sub f := by
    ext y
    apply Int.eq_of_mul_eq_mul_left hm
    have hh := congrArg (fun v : Vec (Sigma X) => v.coeff y) hcalc
    simp only [Vec.sub, Vec.scale] at hh
    simp only [Vec.sub, Int.mul_sub]
    omega
  obtain ⟨a, ha⟩ := block_exists i f
  have hk : Kernel m f := (A.range _).mpr ⟨c.div (m i), rfl⟩
  refine ⟨1 - a, ?_, ?_⟩
  · rw [hident]
    apply block_sub _ ha
    simpa using block_unit i (⟨i,x⟩ : Sigma X)
  · rw [Int.sub_emod, hk i a ha, Int.sub_zero, Int.emod_emod]

private theorem nonzero_val {α : Type u} (f : α → Int) (l : List α)
    (h : val f l ≠ 0) : ∃ x, x ∈ l ∧ f x ≠ 0 := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons a l ih =>
    by_cases ha : f a = 0
    · obtain ⟨x, hx, hn⟩ := ih (by simpa [val, ha] using h)
      exact ⟨x, List.mem_cons_of_mem a hx, hn⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

private def project (i : I) (l : List (Sigma X)) : List (X i) :=
  l.filterMap (fun x => if h : x.1 = i then some (h ▸ x.2) else none)

omit [DecidableEq (Sigma X)] in
private theorem mem_project {i : I} {l : List (Sigma X)} {x : X i}
    (h : (⟨i,x⟩ : Sigma X) ∈ l) : x ∈ project i l := by
  apply List.mem_filterMap.mpr
  refine ⟨⟨i,x⟩, h, ?_⟩
  simp

def FreeCoordinates.Selected (i : I) (x : X i) : Prop :=
  ∃ z, A.Lift i z ∧ z.coeff ⟨i,x⟩ ≠ 0

/-- 每个非空块都有由提升向量唯一确定的有限非空子集。 -/
theorem FreeCoordinates.multiple_choice (H : ∀ i, Nonempty (X i))
    (hm : ∀ i, 2 ≤ m i) :
    ∀ i, (∃ l : List (X i), ∀ x, A.Selected i x → x ∈ l) ∧ ∃ x, A.Selected i x := by
  intro i
  have h2 := hm i
  obtain ⟨z,hz⟩ := A.lift_exists i (H i)
  have hm0 : m i ≠ 0 := by omega
  constructor
  · obtain ⟨l, hl⟩ := z.finite
    refine ⟨project i l, fun x hx => ?_⟩
    obtain ⟨v,hv,hx⟩ := hx
    have hh := A.lift_unique hm0 hv hz
    subst v
    exact mem_project (hl ⟨i,x⟩ hx)
  · obtain ⟨a,⟨l,_,_,hl⟩,ha⟩ := A.lift_block hm0 hz
    have h1 : 1 % m i = 1 := Int.emod_eq_of_lt (by decide) (by omega)
    have hv : val (restriction i z) l ≠ 0 := by
      rw [hl]
      intro he
      rw [he, Int.zero_emod, h1] at ha
      exact (by decide : (0 : Int) ≠ 1) ha
    obtain ⟨⟨j,x⟩,_,hx⟩ := nonzero_val (restriction i z) l hv
    by_cases h : j = i
    · subst j
      exact ⟨x,z,hz, by simpa [restriction] using hx⟩
    · exact False.elim (hx (by simp [restriction, h]))


private theorem map_nodup {α : Type u} {β : Type v} (f : α → β)
    (hi : ∀ a b, f a = f b → a = b) (l : List α) (hn : l.Nodup) :
    (l.map f).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  exact (List.nodup_iff_pairwise_ne.mp hn).map f (fun a b h he => h (hi a b he))

private theorem val_const_mod {α : Type u} (f : α → Int) (l : List α) (m c : Int)
    (h : ∀ x, x ∈ l → f x % m = c) : val f l % m = ((l.length : Int) * c) % m := by
  induction l with
  | nil => simp [val]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hc : c % m = c := by rw [← ha, Int.emod_emod]
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [val, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one] at *
    rw [Int.add_emod (f a), ha, ht, Int.add_mul, Int.one_mul, Int.add_comm ((l.length : Int) * c),
      Int.add_emod c, hc]
    rw [Int.add_emod_emod, Int.add_emod_emod]

/-- 若有限块上余数全相同，恰好 m 项之和模 m 为 0，与应为 1 矛盾。 -/
theorem FreeCoordinates.finite_residues_nonconstant (i : I) (z : Vec (Sigma X))
    (hz : A.Lift i z) (l : List (X i)) (hn : l.Nodup) (hall : ∀ x, x ∈ l)
    (hm : m i = l.length) (h2 : 2 ≤ m i) :
    ¬ ∃ c, ∀ x : X i, z.coeff ⟨i,x⟩ % m i = c := by
  have hm0 : m i ≠ 0 := by omega
  obtain ⟨a, ha, hc⟩ := A.lift_block hm0 hz
  let f := fun x : X i => z.coeff ⟨i,x⟩
  let tag := fun x : X i => (⟨i,x⟩ : Sigma X)
  have hi : ∀ x y, tag x = tag y → x = y := by
    intro x y h
    exact eq_of_heq (Sigma.mk.inj h).2
  have hs : BlockSum i z (val f l) := by
    refine ⟨l.map tag, map_nodup tag hi l hn, fun v hv => ?_, ?_⟩
    · obtain ⟨j,x⟩ := v
      by_cases h : j = i
      · subst j
        exact List.mem_map.mpr ⟨x, hall x, rfl⟩
      · exact False.elim (hv (by simp [restriction, h]))
    · simp [val, f, tag, restriction, Function.comp_def]
  rw [← sum_unique hs ha] at hc
  intro h
  obtain ⟨c, hc'⟩ := h
  have hval := val_const_mod f l (m i) c (fun x _ => hc' x)
  rw [← hm, Int.mul_emod_right] at hval
  rw [hval, Int.emod_eq_of_lt (by decide) (by omega)] at hc
  exact (by decide : (0 : Int) ≠ 1) hc


end Blocks
end AbelianChoice
