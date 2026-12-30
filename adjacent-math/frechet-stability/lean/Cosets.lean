import Limits

namespace Frechet
open Lean.Grind Std
variable {R G : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
variable [IntModule G]

theorem count_pos (n : Nat) : 0 < countR (R := R) (n+1) := by
  induction n with
  | zero => simp [countR]; grind
  | succ n ih => change 0 < countR (R := R) (n+1)+1; grind

theorem count_mono {i j : Nat} (h : i≤j) : countR (R := R) i≤countR j := by
  induction j with
  | zero => have hi : i=0 := by omega
            subst i; grind
  | succ j ih =>
    by_cases hj : i≤j
    · have := ih hj
      simp only [countR]; grind
    · have hi : i=j+1 := by omega
      subst i; grind

theorem inv_pos {a : R} (ha : 0<a) : 0<a⁻¹ := by
  by_cases h : 0<a⁻¹
  · exact h
  · have hle : a⁻¹≤0 := by grind
    have hm := OrderedRing.mul_le_mul_of_nonneg_left hle (show 0≤a by grind)
    have he : a*a⁻¹=1 := by grind
    grind

def radius (n : Nat) : R := (countR (n+1))⁻¹

theorem radius_pos (n : Nat) : 0<radius (R := R) n := inv_pos (count_pos n)

theorem radius_lim (ha : Archimedean (R := R)) : converges (radius (R := R)) 0 := by
  intro ε he
  obtain ⟨N,hN⟩ := ha ε⁻¹
  refine ⟨N,?_⟩
  intro n hn
  have hc := count_mono (R := R) (show N≤n+1 by omega)
  have h₁ : ε⁻¹<countR (R := R) (n+1) := by grind
  have h₂ : 0<radius (R := R) n := radius_pos n
  have hm := OrderedRing.mul_lt_mul_of_pos_right h₁ h₂
  have hh : countR (R := R) (n+1)*radius n=1 := by
    unfold radius
    have := count_pos (R := R) n
    grind
  rw [hh] at hm
  have hm' := OrderedRing.mul_lt_mul_of_pos_left hm he
  have hi : ε*(ε⁻¹*radius n)=radius n := by grind
  rw [hi] at hm'
  unfold near
  grind

/-- Dense fibres are expressed by one-sided approximation, which gives
positive increment sequences even when their limit is zero. -/
def DenseFibres (q : R → G) : Prop :=
  ∀ c x ε, 0<ε → ∃ y, q y=c ∧ x<y ∧ y<x+ε

omit [IntModule G] in
theorem fibre_sequence (ha : Archimedean (R := R)) {q : R → G} (hd : DenseFibres q)
    (c : G) (x : R) :
    ∃ u : Nat → R, converges u x ∧ ∀ n,q (u n)=c ∧ x<u n := by
  classical
  let u := fun n => Classical.choose (hd c x (radius n) (radius_pos n))
  have hu : ∀ n,q (u n)=c ∧ x<u n ∧ u n<x+radius n :=
    fun n => Classical.choose_spec (hd c x (radius n) (radius_pos n))
  refine ⟨u,?_,fun n => ⟨(hu n).1,(hu n).2.1⟩⟩
  intro ε he
  obtain ⟨N,hN⟩ := radius_lim ha ε he
  refine ⟨N,?_⟩
  intro n hn
  have h₁ := hu n
  have h₂ := hN n hn
  unfold near at *; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem prefix_diffN (m : Nat) (u v : Nat → R) (h : ∀ j,j≤m → u j=v j) :
    diffN m u 0=diffN m v 0 := by
  induction m generalizing u v with
  | zero => exact h 0 (by omega)
  | succ m ih =>
    apply ih
    intro j hj; unfold diff
    rw [h j (by omega),h (j+1) (by omega)]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem point_map (q : R → G) (hq : ∀ a b,q (a+b)=q a+q b) (x h : R) (j : Nat) :
    q (stepPoint x h j)=q x+j • q h := by
  induction j with
  | zero =>
    change q x=q x+(0:Nat) • q h
    rw [← IntModule.zsmul_natCast_eq_nsmul]
    change q x=q x+(0:Int) • q h
    rw [IntModule.zero_zsmul,AddCommMonoid.add_zero]
  | succ j ih =>
    simp only [stepPoint,hq,ih,← IntModule.zsmul_natCast_eq_nsmul,Int.natCast_add,Int.natCast_one,
      IntModule.add_zsmul,IntModule.one_zsmul]
    grind

def PureBound (I : OpenInterval R) (ω f : R → R) (m : Nat) : Prop :=
  ∀ x h, 0<h → I.contains x → I.contains (stepPoint x h m) →
    -ω h ≤ pureDiff m h f x ∧ pureDiff m h f x ≤ ω h

/-- Given the continuous extensions on dense fibres constructed in the
paper's first step, pass the pure estimate to arbitrary limiting cosets.
The modulus can be any function continuous at the desired increment. -/
theorem limit_fibre_bound (ha : Archimedean (R := R)) (q : R → G)
    (hq : ∀ a b,q (a+b)=q a+q b) (hd : DenseFibres q)
    (I : OpenInterval R) (g : G → R → R) (f ω : R → R) (m : Nat)
    (hf : PureBound I ω f m)
    (hag : ∀ y,I.contains y → g (q y) y=f y)
    (hcont : ∀ c y,I.contains y → continuousAt (g c) y)
    (c d : G) (x h : R) (hh : 0≤h) (hx : I.contains x)
    (he : I.contains (stepPoint x h m)) (hw : continuousAt ω h) :
    -ω h ≤ diffN m (fun j => g (c+j • d) (stepPoint x h j)) 0 ∧
      diffN m (fun j => g (c+j • d) (stepPoint x h j)) 0 ≤ ω h := by
  obtain ⟨u,hu,hqu⟩ := fibre_sequence ha hd c x
  obtain ⟨v,hv,hqv⟩ := fibre_sequence ha hd d h
  let F := fun n j => g (c+j • d) (stepPoint (u n) (v n) j)
  let l := fun j => g (c+j • d) (stepPoint x h j)
  have hl : ∀ j,j≤m → converges (fun n => F n j) (l j) := by
    intro j hj
    exact lim_continuous (lim_stepPoint hu hv j) (hcont _ _ (sample_inside I hh hj hx he))
  have hlim := lim_diffN m F l hl
  have hω := lim_continuous hv hw
  obtain ⟨N,hN⟩ := lim_inside I hu hx
  obtain ⟨M,hM⟩ := lim_inside I (lim_stepPoint hu hv m) he
  apply lim_bound hlim hω
  refine ⟨max N M,?_⟩
  intro n hn
  have hxn := hN n (by omega)
  have hen := hM n (by omega)
  have hvp : 0<v n := by have := (hqv n).2; grind
  have hb := hf (u n) (v n) hvp hxn hen
  have hF : ∀ j,j≤m → F n j=f (stepPoint (u n) (v n) j) := by
    intro j hj
    have hI := sample_inside I (show 0≤v n by grind) hj hxn hen
    have hq' := point_map q hq (u n) (v n) j
    rw [(hqu n).1,(hqv n).1] at hq'
    dsimp [F]
    rw [← hq']
    exact hag _ hI
  rw [prefix_diffN m _ _ hF,pure_sample]
  exact hb

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem point_zero (x : R) (j : Nat) : stepPoint x 0 j=x := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [stepPoint,ih]; grind

/-- The coset-index function has vanishing pure differences at each
interior position. -/
theorem fibre_polynomial (ha : Archimedean (R := R)) (q : R → G)
    (hq : ∀ a b,q (a+b)=q a+q b) (hd : DenseFibres q)
    (I : OpenInterval R) (g : G → R → R) (f ω : R → R) (m : Nat)
    (hf : PureBound I ω f m)
    (hag : ∀ y,I.contains y → g (q y) y=f y)
    (hcont : ∀ c y,I.contains y → continuousAt (g c) y)
    (hω : ω 0=0) (hw : continuousAt ω 0) (y : R) (hy : I.contains y) (c d : G) :
    pureDiff m d (fun z => g z y) c=0 := by
  have he : I.contains (stepPoint y 0 m) := by rw [point_zero]; exact hy
  have h := limit_fibre_bound ha q hq hd I g f ω m hf hag hcont c d y 0
    (IsPreorder.le_refl _) hy he hw
  rw [hω] at h
  have h₁ : (fun j => g (c+j • d) (stepPoint y 0 j))=(fun j => g (c+j • d) y) := by
    funext j; rw [point_zero]
  rw [h₁] at h
  have hh := congrFun (diffN_along m d c (fun z => g z y)) 0
  change diffN m (fun j => g (c+j • d) y) 0 = pureDiff m d (fun z => g z y) (c+(0:Nat) • d) at hh
  rw [hh] at h
  have hz : (0:Nat) • d=(0:G) := by
    rw [← IntModule.zsmul_natCast_eq_nsmul]; exact IntModule.zero_zsmul _
  rw [hz,AddCommMonoid.add_zero] at h
  grind


omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem scaled_map (q : R → G) (hq : ∀ a b,q (a+b)=q a+q b) (n : Nat) :
    ∀ a b, n • q (a+b)=n • q a+n • q b := by
  intro a b
  rw [hq,← IntModule.zsmul_natCast_eq_nsmul,IntModule.zsmul_add,
    IntModule.zsmul_natCast_eq_nsmul,IntModule.zsmul_natCast_eq_nsmul]

/-- The exact coset decomposition step (paper §2). Its only analytic
input is a continuous extension on each fibre. The quotient is any
additive map with dense fibres, and the modulus is arbitrary continuous
on nonnegative increments with value zero at zero. -/
theorem exact_remainder (ha : Archimedean (R := R)) (q : R → G)
    (hq : ∀ a b,q (a+b)=q a+q b) (hd : DenseFibres q)
    (I : OpenInterval R) (g : G → R → R) (f ω : R → R) (m : Nat)
    (hf : PureBound I ω f m)
    (hag : ∀ y,I.contains y → g (q y) y=f y)
    (hcont : ∀ c y,I.contains y → continuousAt (g c) y)
    (hω : ω 0=0) (hw : ∀ h,0≤h → continuousAt ω h) :
    (∀ x h,0<h → I.contains x → I.contains (stepPoint x h m) →
      pureDiff m h f x=pureDiff m h (g 0) x) ∧ PureBound I ω (g 0) m := by
  classical
  let ext := fun c y => if I.contains y then g c y else 0
  have hpoly : ∀ y c d,pureDiff m d (fun z => ext z y) c=0 := by
    intro y c d
    by_cases hy : I.contains y
    · have hh : (fun z => ext z y)=(fun z => g z y) := by
        funext z; simp [ext,hy]
      rw [hh]
      exact fibre_polynomial ha q hq hd I g f ω m hf hag hcont hω (hw 0 (IsPreorder.le_refl _)) y hy c d
    · have hh : (fun z => ext z y)=(fun _ => (0:R)) := by
        funext z; simp [ext,hy]
      rw [hh,pureDiff,mixed_zero]
  have hEq : ∀ x h,0<h → I.contains x → I.contains (stepPoint x h m) →
      pureDiff m h f x=pureDiff m h (g 0) x := by
    intro x h hp hx he
    have hh : 0≤h := by grind
    have hsample : ∀ j,j≤m → I.contains (stepPoint x h j) :=
      fun j hj => sample_inside I hh hj hx he
    have hb : bounded (fun n => mixed (List.replicate m h) (fun y => ext (n • q y) y) x) := by
      refine ⟨ω h,fun n => ?_⟩
      have hlim := limit_fibre_bound ha q hq hd I g f ω m hf hag hcont
        (n • q x) (n • q h) x h hh hx he (hw h hh)
      have hm : ∀ j,j≤m →
          ext (n • q (stepPoint x h j)) (stepPoint x h j)=
          g (n • q x+j • (n • q h)) (stepPoint x h j) := by
        intro j hj
        have hmap := point_map (fun y => n • q y) (scaled_map q hq n) x h j
        change n • q (stepPoint x h j)=n • q x+j • (n • q h) at hmap
        simp only [ext,hsample j hj,ite_true,hmap]
      have heq := prefix_diffN m _ _ hm
      have h₁ := pure_sample m x h (fun y => ext (n • q y) y)
      have heq' := h₁.symm.trans heq
      change -ω h≤pureDiff m h (fun y => ext (n • q y) y) x ∧
        pureDiff m h (fun y => ext (n • q y) y) x≤ω h
      rw [heq']
      exact hlim
    have hc := diagonal_cancel ha q ext hpoly (List.replicate m h) x hb
    have hf' : pureDiff m h (fun y => ext (q y) y) x=pureDiff m h f x := by
      rw [← pure_sample,← pure_sample]
      apply prefix_diffN
      intro j hj
      simp only [ext,hsample j hj,ite_true]
      exact hag _ (hsample j hj)
    have hg' : pureDiff m h (ext 0) x=pureDiff m h (g 0) x := by
      rw [← pure_sample,← pure_sample]
      apply prefix_diffN
      intro j hj
      simp [ext,hsample j hj]
    change pureDiff m h (fun y => ext (q y) y) x=pureDiff m h (ext 0) x at hc
    exact hf'.symm.trans (hc.trans hg')
  exact ⟨hEq,fun x h hp hx he => by rw [← hEq x h hp hx he]; exact hf x h hp hx he⟩

/-- The generalized polynomial piece on the interval has exactly zero
pure differences, with no weakening of the original remainder bound. -/
theorem local_polynomial (ha : Archimedean (R := R)) (q : R → G)
    (hq : ∀ a b,q (a+b)=q a+q b) (hd : DenseFibres q)
    (I : OpenInterval R) (g : G → R → R) (f ω : R → R) (m : Nat)
    (hf : PureBound I ω f m)
    (hag : ∀ y,I.contains y → g (q y) y=f y)
    (hcont : ∀ c y,I.contains y → continuousAt (g c) y)
    (hω : ω 0=0) (hw : ∀ h,0≤h → continuousAt ω h) :
    ∃ P r : R → R, (∀ x,f x=P x+r x) ∧
      (∀ x,I.contains x → continuousAt r x) ∧
      (∀ x h,0<h → I.contains x → I.contains (stepPoint x h m) → pureDiff m h P x=0) ∧
      PureBound I ω r m := by
  obtain ⟨he,hb⟩ := exact_remainder ha q hq hd I g f ω m hf hag hcont hω hw
  refine ⟨fun x => f x-g 0 x,g 0,fun x => by grind,fun x hx => hcont 0 x hx,?_,hb⟩
  intro x h hp hx hz
  change mixed (List.replicate m h) (fun x => f x-g 0 x) x=0
  rw [mixed_sub]
  have hEq := he x h hp hx hz
  change mixed (List.replicate m h) f x=mixed (List.replicate m h) (g 0) x at hEq
  change mixed (List.replicate m h) f x-mixed (List.replicate m h) (g 0) x=0
  rw [hEq]
  grind

#print axioms limit_fibre_bound
#print axioms local_polynomial

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem count_mul_step (δ : R) (n : Nat) :
    countR (R := R) (n+1)*δ=countR n*δ+δ := by
  simp only [countR]; grind

/-- A positive mesh δ crosses any nonnegative target for the first time
within δ of it. This proof uses only Archimedeanness and finite induction. -/
theorem mesh_cross (ha : Archimedean (R := R)) {δ t : R} (hδ : 0<δ) (ht : 0≤t) :
    ∃ n, t<countR n*δ ∧ countR n*δ≤t+δ := by
  obtain ⟨N,hN⟩ := ha (t/δ)
  have hm := OrderedRing.mul_lt_mul_of_pos_right hN hδ
  have he : (t/δ)*δ=t := by grind
  rw [he] at hm
  have aux : ∀ N : Nat,t<countR N*δ → ∃ n,t<countR n*δ ∧ countR n*δ≤t+δ := by
    intro N
    induction N with
    | zero => intro h; simp only [countR] at h; grind
    | succ N ih =>
      intro h
      by_cases hh : t<countR N*δ
      · exact ih hh
      · refine ⟨N+1,h,?_⟩
        rw [count_mul_step]
        grind
  exact aux N hm

theorem qzero (q : R → G) (hq : ∀ a b,q (a+b)=q a+q b) : q 0=0 := by
  have h := hq 0 0
  have he : (0:R)+0=0 := by grind
  rw [he] at h
  grind

theorem killed_multiple (q : R → G) (hq : ∀ a b,q (a+b)=q a+q b)
    {δ : R} (hk : q δ=0) (n : Nat) : q (countR n*δ)=0 := by
  induction n with
  | zero => have h : countR (R := R) 0*δ=0 := by simp [countR]; grind
            rw [h,qzero q hq]
  | succ n ih =>
    rw [count_mul_step,hq,ih,hk]
    grind

theorem killed_neg (q : R → G) (hq : ∀ a b,q (a+b)=q a+q b) {a : R} (h : q a=0) : q (-a)=0 := by
  have hh := hq a (-a)
  have he : a+(-a)=0 := by grind
  rw [he,qzero q hq,h] at hh
  grind

/-- Arbitrarily fine positive mesh elements in the kernel of a surjective
additive map imply that every fibre is dense. -/
theorem dense_from_kernel (ha : Archimedean (R := R)) (q : R → G)
    (hq : ∀ a b,q (a+b)=q a+q b) (hs : ∀ c,∃ z,q z=c)
    (hk : ∀ ε : R,0<ε → ∃ δ,0<δ ∧ δ<ε ∧ q δ=0) :
    DenseFibres q := by
  intro c x ε hε
  obtain ⟨z,hz⟩ := hs c
  obtain ⟨δ,hδ,hδε,hqδ⟩ := hk ε hε
  -- First move z to the left of x by a nonnegative mesh multiple.
  obtain ⟨N,hN⟩ := ha ((z-x)/δ)
  have hn := OrderedRing.mul_lt_mul_of_pos_right hN hδ
  have he : ((z-x)/δ)*δ=z-x := by grind
  rw [he] at hn
  let b := z-countR N*δ
  have hqb : q b=c := by
    have hneg := killed_neg q hq (killed_multiple q hq hqδ N)
    have he' : b=z+(-(countR N*δ)) := by dsimp [b]; grind
    rw [he',hq,hz,hneg]
    grind
  have hbx : b<x := by dsimp [b]; grind
  obtain ⟨n,hn1,hn2⟩ := mesh_cross ha hδ (show 0≤x-b by grind)
  refine ⟨b+countR n*δ,?_,?_,?_⟩
  · rw [hq,hqb,killed_multiple q hq hqδ n]; grind
  · grind
  · grind

theorem two_pow_ge (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem dyadic_kernel_dense (ha : Archimedean (R := R)) (q : R → G)
    (hq : ∀ a b,q (a+b)=q a+q b) (hs : ∀ c,∃ z,q z=c)
    (hk : ∀ n : Nat,q ((countR (2^n))⁻¹)=0) :
    DenseFibres q := by
  apply dense_from_kernel ha q hq hs
  intro ε hε
  obtain ⟨N,hN⟩ := radius_lim ha ε hε
  let k := 2^N-1
  have hpow := two_pow_ge N
  have hkN : N≤k := by dsimp [k]; omega
  have he : k+1=2^N := by dsimp [k]; omega
  have hh := hN k hkN
  have hq' : q (radius k)=0 := by unfold radius; rw [he]; exact hk N
  refine ⟨radius k,radius_pos _,?_,hq'⟩
  unfold near at hh; grind

#print axioms dyadic_kernel_dense

omit [IntModule G] in
theorem fibre_extension_unique (ha : Archimedean (R := R)) (q : R → G)
    (hd : DenseFibres q) (I : OpenInterval R) (f g k : R → R) (c : G)
    (hg : ∀ y,I.contains y → q y=c → g y=f y)
    (hk : ∀ y,I.contains y → q y=c → k y=f y)
    (gc : ∀ y,I.contains y → continuousAt g y)
    (kc : ∀ y,I.contains y → continuousAt k y)
    (x : R) (hx : I.contains x) : g x=k x := by
  obtain ⟨u,hu,hqu⟩ := fibre_sequence ha hd c x
  obtain ⟨N,hN⟩ := lim_inside I hu hx
  have h₁ := lim_continuous hu (gc x hx)
  have h₂ := lim_continuous hu (kc x hx)
  have he : ∃ N,∀ n,N≤n → g (u n)≤k (u n) := by
    refine ⟨N,?_⟩
    intro n hn
    rw [hg _ (hN n hn) (hqu n).1,hk _ (hN n hn) (hqu n).1]
    exact IsPreorder.le_refl _
  have he' : ∃ N,∀ n,N≤n → k (u n)≤g (u n) := by
    refine ⟨N,?_⟩
    intro n hn
    rw [hg _ (hN n hn) (hqu n).1,hk _ (hN n hn) (hqu n).1]
    exact IsPreorder.le_refl _
  have hj := lim_upper h₁ h₂ he
  have hj' := lim_upper h₂ h₁ he'
  grind

/-- Dyadic quotient version of the local decomposition. In contrast to
assuming that fibres are dense, density is derived here from the
surjective additive quotient map killing the dyadic kernel. The sole
remaining construction input is the family of continuous extensions. -/
theorem dyadic_local_polynomial (ha : Archimedean (R := R)) (q : R → G)
    (hq : ∀ a b,q (a+b)=q a+q b) (hs : ∀ c,∃ z,q z=c)
    (hk : ∀ n : Nat,q ((countR (2^n))⁻¹)=0)
    (I : OpenInterval R) (g : G → R → R) (f ω : R → R) (m : Nat)
    (hf : PureBound I ω f m)
    (hag : ∀ y,I.contains y → g (q y) y=f y)
    (hcont : ∀ c y,I.contains y → continuousAt (g c) y)
    (hω : ω 0=0) (hw : ∀ h,0≤h → continuousAt ω h) :
    ∃ P r : R → R, (∀ x,f x=P x+r x) ∧
      (∀ x,I.contains x → continuousAt r x) ∧
      (∀ x h,0<h → I.contains x → I.contains (stepPoint x h m) → pureDiff m h P x=0) ∧
      PureBound I ω r m :=
  local_polynomial ha q hq (dyadic_kernel_dense ha q hq hs hk) I g f ω m hf hag hcont hω hw

#print axioms dyadic_local_polynomial
end Frechet
