import GridUniqueness

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
variable [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)]

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem count_strict {i j : Nat} (h : i<j) : countR (R := R) i<countR j := by
  have hh := count_mono (R := R) (show i+1≤j by omega)
  simp only [countR] at hh
  have h1 : (0:R)<1 := OrderedRing.zero_lt_one
  grind

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem count_inj {i j : Nat} (h : countR (R := R) i=countR j) : i=j := by
  by_cases hij : i<j
  · have := count_strict (R := R) hij; grind
  · by_cases hji : j<i
    · have := count_strict (R := R) hji; grind
    · omega

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem count_smul (n : Nat) : countR (R := R) n=n • (1:R) := by
  induction n with
  | zero =>
    rw [← IntModule.zsmul_natCast_eq_nsmul]
    change (0:R)=(0:Int) • (1:R)
    rw [IntModule.zero_zsmul]
  | succ n ih =>
    simp only [countR,ih,← IntModule.zsmul_natCast_eq_nsmul,Int.natCast_add,Int.natCast_one,
      IntModule.add_zsmul,IntModule.one_zsmul]

def indexNodes (s m : Nat) : List R :=
  List.ofFn fun i : Fin m => countR (s*i.val)

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem nodes_length (s m : Nat) : (indexNodes (R := R) s m).length=m := List.length_ofFn

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem nodes_mem (s m : Nat) {i : Nat} (hi : i<m) :
    countR (R := R) (s*i) ∈ indexNodes s m :=
  List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem nodes_nodup {s : Nat} (hs : 0<s) (m : Nat) :
    (indexNodes (R := R) s m).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  simp only [indexNodes,List.getElem_ofFn] at he
  have hh := count_inj (R := R) he
  exact Nat.eq_of_mul_eq_mul_left hs hh

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem nodes_bounded {s m L : Nat} (h : s*m≤L+s) :
    ∀ a ∈ indexNodes (R := R) s m,0≤a ∧ a≤countR L := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  refine ⟨count_nonneg _,count_mono ?_⟩
  have hi : i.val+1≤m := by omega
  have hh := Nat.mul_le_mul_left s hi
  rw [Nat.mul_add,Nat.mul_one] at hh
  omega

omit [DecidableEq R] in
theorem mag_le {C x : R} (h : within C x) : magnitude x≤C := by
  unfold magnitude within at *; split <;> grind

omit [DecidableEq R] in
theorem within_mul {a b x y : R} (hx : within a x) (hy : within b y) (ha : 0≤a) :
    within (a*b) (x*y) := by
  have h := mul_within hx (v := y)
  have h' := OrderedRing.mul_le_mul_of_nonneg_left (mag_le hy) ha
  unfold within at *
  grind

def powerBound (L : R) : Nat → R
  | 0 => 1
  | n+1 => L*powerBound L n

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem powerBound_nonneg {L : R} (hL : 0≤L) (n : Nat) :
    0≤powerBound L n := by
  induction n with
  | zero => simp [powerBound]; grind
  | succ n ih => exact OrderedRing.mul_nonneg hL ih

omit [DecidableEq R] in
theorem linProduct_bound (ns : List R) (x L : R) (hL : 0≤L) (hx : 0≤x ∧ x≤L)
    (hn : ∀ a∈ns,0≤a ∧ a≤L) :
    within (powerBound L ns.length) (linProduct ns x) := by
  induction ns with
  | nil => simp [powerBound,linProduct,within]; grind
  | cons a ns ih =>
    have ha := hn a (by simp)
    have hxa : within L (x-a) := by unfold within; grind
    have hh := ih (fun b hb => hn b (by simp [hb]))
    exact within_mul hxa hh hL

/-- A coefficient bound independent of the evaluation point on [0,L].
Every product factor is bounded by L; denominators are fixed. -/
def majorant (ns : List R) (L : R) : List R → R
  | [] => 0
  | a::as => magnitude ((linProduct (ns.erase a) a)⁻¹)*powerBound L (ns.erase a).length+
    majorant ns L as

theorem basis_bound (ns : List R) (a x L : R) (hL : 0≤L) (hx : 0≤x ∧ x≤L)
    (hn : ∀ a∈ns,0≤a ∧ a≤L) :
    magnitude (basis ns a x)≤magnitude ((linProduct (ns.erase a) a)⁻¹)*powerBound L (ns.erase a).length := by
  have hu := mag_bounds ((linProduct (ns.erase a) a)⁻¹)
  have hv := linProduct_bound (ns.erase a) x L hL hx (fun b hb => hn b (List.mem_of_mem_erase hb))
  exact mag_le (within_mul hu hv (mag_nonneg _))

theorem basisSum_majorant (ns as : List R) (x L : R) (hL : 0≤L) (hx : 0≤x ∧ x≤L)
    (hn : ∀ a∈ns,0≤a ∧ a≤L) :
    basisSum ns x as≤majorant ns L as := by
  induction as with
  | nil => simp [basisSum,majorant]
  | cons a as ih =>
    have h := basis_bound ns a x L hL hx hn
    simp only [basisSum,majorant]
    grind

theorem majorant_nonneg (ns as : List R) {L : R} (hL : 0≤L) :
    0≤majorant ns L as := by
  induction as with
  | nil => simp [majorant]
  | cons a as ih =>
    have h := OrderedRing.mul_nonneg (mag_nonneg ((linProduct (ns.erase a) a)⁻¹))
       (powerBound_nonneg hL (ns.erase a).length)
    simp only [majorant]; grind

theorem interpolation_uniform (ns : List R) (f : R → R) (C x L : R)
    (hC : 0≤C) (hL : 0≤L) (hx : 0≤x ∧ x≤L)
    (hn : ∀ a ∈ ns, 0≤a ∧ a≤L) (hf : ∀ a∈ns,within C (f a)) :
    within (C*majorant ns L ns) (interpolate ns f x) := by
  have h := interpolation_bound ns ns f C x hf
  have hh := OrderedRing.mul_le_mul_of_nonneg_left (basisSum_majorant ns ns x L hL hx hn) hC
  unfold within interpolate at *
  grind

#print axioms interpolation_uniform

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem poly_seq_zero (u : R → R) (m : Nat) (h : ∀ x,pureDiff m (1:R) u x=0) :
    ∀ n,diffN m (fun j => u (countR j)) n=0 := by
  have he : (fun j => u (countR j))=fun j => u ((0:R)+j • (1:R)) := by
    funext j; rw [count_smul]; grind
  intro n; rw [he,diffN_along]; exact h _

def evenConstant (m L : Nat) : R :=
  amp L m*(1+majorant (indexNodes 2 m) (countR L) (indexNodes 2 m))

theorem evenConstant_nonneg (m L : Nat) : 0≤evenConstant (R := R) m L := by
  unfold evenConstant
  have ha := majorant_nonneg (indexNodes (R := R) 2 m) (indexNodes 2 m) (count_nonneg L)
  exact OrderedRing.mul_nonneg (amp_nonneg L m) (show 0≤1+majorant (indexNodes 2 m) (countR L) (indexNodes 2 m) by grind)

/-- The key coarse/fine finite-array error bound of the interpolation
argument. If the m coarse even-index samples vanish and all consecutive
m-th fine differences are bounded by E on [0,L], every fine sample is
bounded by an explicit uniform constant depending only on m,L. -/
theorem even_array_bound (ha : Archimedean (R := R)) (m L : Nat)
    (hL : 2*m≤L+2) (z : R → R) (E : R) (hE : 0≤E)
    (he : ∀ j,j<m → z (countR (2*j))=0)
    (hd : ∀ j,j+m≤L → within E (diffN m (fun n => z (countR n)) j)) :
    ∀ n,n≤L → within (evenConstant m L*E) (z (countR n)) := by
  let fine := indexNodes (R := R) 1 m
  let coarse := indexNodes (R := R) 2 m
  let p := interpolate fine z
  let q := interpolate coarse p
  let B := amp (R := R) L m*E
  have hB : 0≤B := OrderedRing.mul_nonneg (amp_nonneg _ _) hE
  have hp : ∀ h x,pureDiff m h p x=0 := by
    intro h x
    have hh := interpolation_degree fine z h x
    have hl : fine.length=m := nodes_length 1 m
    rw [hl] at hh
    exact hh
  have hq : ∀ h x,pureDiff m h q x=0 := by
    intro h x
    have hh := interpolation_degree coarse p h x
    have hl : coarse.length=m := nodes_length 2 m
    rw [hl] at hh
    exact hh
  have herror : ∀ n,n≤L → within B (z (countR n)-p (countR n)) := by
    apply zero_initial_bound m L (fun n => z (countR n)-p (countR n)) E hE
    · intro i hi
      have hm : countR (R := R) i∈fine := by
        have hmem := nodes_mem (R := R) 1 m hi
        rwa [Nat.one_mul] at hmem
      have heq := interpolation_exact fine z (nodes_nodup (by decide : 0<1) m) hm
      change p (countR i)=z (countR i) at heq
      grind
    · intro j hj
      have hh := poly_seq_zero p m (hp 1) j
      have hh' := hd j hj
      rw [diffN_sub]
      change within E (diffN m (fun n => z (countR n)) j-diffN m (fun n => p (countR n)) j)
      rw [hh]
      have heq : diffN m (fun n => z (countR n)) j-0=diffN m (fun n => z (countR n)) j := by grind
      rw [heq]; exact hh'
  have hpcoarse : ∀ a∈coarse,within B (p a) := by
    intro a hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    have hi := i.isLt
    have hc : 2*i.val≤L := by omega
    have hh := herror (2*i.val) hc
    have hz := he i.val hi
    unfold within at *
    rw [hz] at hh
    grind
  have heven : ∀ j,j<m → (p (countR (2*j))-q (countR (2*j)))=0 := by
    intro j hj
    have hm : countR (R := R) (2*j)∈coarse := nodes_mem 2 m hj
    have heq := interpolation_exact coarse p (nodes_nodup (by decide : 0<2) m) hm
    change q (countR (2*j))=p (countR (2*j)) at heq
    grind
  have hdiff : ∀ h y,pureDiff m h (fun x => p x-q x) y=0 := by
    intro h y
    change mixed (List.replicate m h) (fun x => p x-q x) y=0
    rw [mixed_sub]
    change pureDiff m h p y-pureDiff m h q y=0
    rw [hp,hq]
    grind
  have hunique := grid_zero_unique ha m (fun x => p x-q x) 0 1 (hdiff 1) (hdiff (1+1))
    (fun j hj => by
      have hh : (0:R)+(2*j) • (1:R)=countR (2*j) := by rw [count_smul]; grind
      rw [hh]; exact heven j hj)
  intro n hn
  have h₁ := herror n hn
  have hpq : p (countR n)=q (countR n) := by
    have hh := hunique n
    have heq : (0:R)+n • (1:R)=countR n := by rw [count_smul]; grind
    change p ((0:R)+n • (1:R))-q ((0:R)+n • (1:R))=0 at hh
    rw [heq] at hh
    grind
  have h₂ := interpolation_uniform coarse p B (countR n) (countR L) hB (count_nonneg L)
    ⟨count_nonneg n,count_mono hn⟩ (nodes_bounded (s := 2) hL) hpcoarse
  change within (B*majorant coarse (countR L) coarse) (q (countR n)) at h₂
  rw [← hpq] at h₂
  have heq : evenConstant m L*E=B+B*majorant coarse (countR L) coarse := by
    unfold evenConstant B coarse; grind
  rw [heq]
  unfold within at *
  grind

#print axioms even_array_bound
end Frechet
