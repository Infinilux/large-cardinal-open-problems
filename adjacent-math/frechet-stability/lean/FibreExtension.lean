import Gluing

namespace Frechet
open Lean.Grind Std
variable {R G : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
variable [IntModule G]
variable [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)]

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem halfMesh_lim (ha : Archimedean (R := R)) {h : R} (hh : 0<h) :
    converges (halfMesh h) 0 := by
  intro ε hε
  obtain ⟨N,hN⟩ := ha (h/ε)
  refine ⟨N,?_⟩
  intro k hk
  have hpow := two_pow_ge k
  have hm := count_mono (R := R) (show N≤2^k by omega)
  have hlt : h/ε<countR (R := R) (2^k) := by grind
  have hmul := OrderedRing.mul_lt_mul_of_pos_right hlt hε
  have he : h/ε*ε=h := by grind
  rw [he] at hmul
  have hfac := halfMesh_factor h k
  have hpos := halfMesh_pos hh k
  have hpowpos : 0<countR (R := R) (2^k) := by
    cases h : 2^k with
    | zero => omega
    | succ n => exact count_pos n
  have hs : halfMesh h k<ε := by
    by_cases hneg : halfMesh h k<ε
    · exact hneg
    · have hle : ε≤halfMesh h k := by grind
      have h' := OrderedRing.mul_le_mul_of_nonneg_left hle (show 0≤countR (R := R) (2^k) by grind)
      grind
  unfold near; grind

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem unitMesh_inv (k : Nat) : halfMesh (1:R) k=(countR (2^k))⁻¹ := by
  have hh := halfMesh_factor (1:R) k
  have hp := two_pow_ge k
  have hpos : 0<countR (R := R) (2^k) := by
    cases he : 2^k with
    | zero => omega
    | succ n => exact count_pos n
  have hn : countR (R := R) (2^k)≠0 := by grind
  have hi := Field.mul_inv_cancel hn
  grind

/-- An actual exact dyadic kernel condition for the abstract quotient map,
so that points in a chosen fibre differ by signed dyadic multiples. -/
def ExactDyadicKernel (q : R → G) : Prop :=
  ∀ y, q y=0 ↔ ∃ (k : Nat) (n : Int), y=n • halfMesh (1:R) k

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem dyadic_density (ha : Archimedean (R := R)) (q : R → G)
    (hq : ∀ a b,q (a+b)=q a+q b) (hs : ∀ c,∃ z,q z=c)
    (hk : ExactDyadicKernel q) : DenseFibres q := by
  apply dyadic_kernel_dense ha q hq hs
  intro n
  rw [← unitMesh_inv]
  apply (hk _).mpr
  exact ⟨n,1,(IntModule.one_zsmul _).symm⟩

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem qneg (q : R → G) (hq : ∀ a b,q (a+b)=q a+q b) (a : R) :
    q (-a)= -q a := by
  have h := hq a (-a)
  have he : a+(-a)=0 := by grind
  rw [he,qzero q hq] at h
  grind

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem fibre_node (q : R → G) (hq : ∀ a b,q (a+b)=q a+q b)
    (hk : ExactDyadicKernel q) {b y : R} (hb : b≤y) (hby : q b=q y) :
    ∃ k n, y=baseAt b (halfMesh (1:R) k) n := by
  have hz : q (y-b)=0 := by
    have he : y-b=y+(-b) := by grind
    rw [he,hq,qneg q hq,hby]; grind
  obtain ⟨k,n,he⟩ := (hk _).mp hz
  cases n with
  | ofNat n =>
    refine ⟨k,n,?_⟩
    change y-b=(n:Int) • halfMesh (1:R) k at he
    rw [IntModule.zsmul_natCast_eq_nsmul,← scalar_count] at he
    unfold baseAt
    grind
  | negSucc n =>
    have hmesh := halfMesh_pos (OrderedRing.zero_lt_one (R := R)) k
    have hcount := count_pos (R := R) n
    have hp := OrderedRing.mul_pos hmesh hcount
    have hh : Int.negSucc n=-((n+1:Nat):Int) := (Int.neg_ofNat_succ n).symm
    rw [hh] at he
    have hneg : (-((n+1:Nat):Int)) • halfMesh (1:R) k = -((n+1) • halfMesh (1:R) k) := by
      rw [IntModule.neg_zsmul,IntModule.zsmul_natCast_eq_nsmul]
    rw [hneg,← scalar_count] at he
    have hcomm : halfMesh (1:R) k*countR (n+1)=countR (n+1)*halfMesh (1:R) k := by grind
    rw [hcomm] at hp
    rw [hcomm] at he
    grind

-- Closed interval, with the endpoints internal to the open domain.
def closedSegment (l r y : R) : Prop := l≤y ∧ y≤r

omit [DecidableEq R] in
theorem eventual_windows (ha : Archimedean (R := R)) (I : OpenInterval R) (m : Nat)
    (l r b : R) (hl : I.contains l) (hr : I.contains r) (hb : b≤l) :
    ∃ N,∀ k,N≤k → ∀ x,closedSegment l r x →
      let a := baseAt b (halfMesh (1:R) k) (cell ha b (halfMesh (1:R) k) x)
      I.contains a ∧ I.contains (a+halfMesh (1:R) (k+1)*countR (2*m-1)) := by
  obtain ⟨εl,hεl,hl'⟩ := I.isOpen l hl
  obtain ⟨εr,hεr,hr'⟩ := I.isOpen r hr
  have hεlh : 0<εl/2 := by
    rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos hεl (inv_pos (by grind))
  have hεrh : 0<εr/2 := by
    rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos hεr (inv_pos (by grind))
  let lo := l-εl/2
  let hi := r+εr/2
  have hlo : I.contains lo := by
    apply hl'
    unfold near lo; grind
  have hhi : I.contains hi := by
    apply hr'
    unfold near hi; grind
  have hmesh := halfMesh_lim ha (OrderedRing.zero_lt_one (R := R))
  have hscaled := lim_const_mul (c := countR (R := R) (2*m-1)) hmesh
  have hzero : countR (R := R) (2*m-1)*0=0 := by grind
  rw [hzero] at hscaled
  obtain ⟨N,hN⟩ := hmesh (εl/2) hεlh
  obtain ⟨M,hM⟩ := hscaled (εr/2) hεrh
  refine ⟨max N M,?_⟩
  intro k hk x hx
  have hk' := hN k (by omega)
  have hm' := hM (k+1) (by omega)
  have hb' : b≤x := by unfold closedSegment at hx; grind
  have hpos := halfMesh_pos (OrderedRing.zero_lt_one (R := R)) k
  let n := cell ha b (halfMesh (1:R) k) x
  let a := baseAt b (halfMesh (1:R) k) n
  have hcell := cell_spec ha hpos hb'
  change a≤x ∧ x<baseAt b (halfMesh (1:R) k) (n+1) at hcell
  rw [base_next] at hcell
  have hsmall : halfMesh (1:R) (k+1)*countR (2*m-1)<εr/2 := by
    unfold near at hm'
    grind
  have hnneg : 0≤halfMesh (1:R) (k+1)*countR (2*m-1) :=
    OrderedRing.mul_nonneg (show 0≤halfMesh (1:R) (k+1) by have := halfMesh_pos (OrderedRing.zero_lt_one (R := R)) (k+1); grind) (count_nonneg _)
  dsimp only
  change I.contains a ∧ I.contains (a+halfMesh (1:R) (k+1)*countR (2*m-1))
  have hlow : lo≤a := by
    unfold near at hk'
    unfold closedSegment at hx
    dsimp [lo]; grind
  have hhigh : a+halfMesh (1:R) (k+1)*countR (2*m-1)≤hi := by
    unfold closedSegment at hx
    dsimp [hi]; grind
  exact ⟨I.convex hlo hhi hlow (by grind),I.convex hlo hhi (by grind) hhigh⟩

/-- A local continuous fibre extension on a closed segment lying within I.
All refinement, window and gluing estimates are proved; the ordinary
real field's completeness and the modulus's grid-geometric bound are the
only analytic structures used. -/
theorem local_fibre_extension
    (ha : Archimedean (R := R)) (hc : SequentialComplete (R := R))
    (q : R → G) (hq : ∀ a b,q (a+b)=q a+q b) (hd : DenseFibres q) (hk : ExactDyadicKernel q)
    (I : OpenInterval R) (m : Nat) (hm : 2≤m) (f ω : R → R) (hf : PureBound I ω f m)
    (E ρ : R) (hE : 0≤E) (hp : 0<ρ) (hl : ρ<1)
    (hω : ∀ k,0≤ω (halfMesh (1:R) (k+1)) ∧ ω (halfMesh (1:R) (k+1))≤E*powerBound ρ k)
    (c : G) (l r : R) (hlo : I.contains l) (hhi : I.contains r) :
    ∃ g : R → R,
      (∀ x,closedSegment l r x → continuousWithin (closedSegment l r) g x) ∧
      (∀ x,closedSegment l r x → q x=c → g x=f x) := by
  obtain ⟨b,hqb,hbl,hbl'⟩ := hd c (l-1) 1 (OrderedRing.zero_lt_one (R := R))
  have hb : b<l := by grind
  obtain ⟨N,hN⟩ := eventual_windows ha I m l r b hlo hhi (by grind)
  have hJ : ∀ x,closedSegment l r x → b≤x := by intro x hx; unfold closedSegment at hx; grind
  obtain ⟨g,hconv,hbound⟩ := grid_uniform_limit ha hc I f ω m hm hf b 1
    (OrderedRing.zero_lt_one) (closedSegment l r) hJ N E ρ hE hp hl (fun k _ => hω k) hN
  refine ⟨g,?_,?_⟩
  · apply uniform_continuous _ _ _ _ N
    · exact geomTail_lim ha (uniformRefinementConstant m*E) hp hl
    · intro k hk x hx ε he
      have hbx : b<x := by unfold closedSegment at hx; grind
      obtain ⟨δ,hδ,hh⟩ := gridInterp_continuous ha f m hm b (halfMesh 1 k) x
        (halfMesh_pos (OrderedRing.zero_lt_one (R := R)) k) hbx ε he
      exact ⟨δ,hδ,fun y _ hy => hh y hy⟩
    · exact hbound
  · intro x hx hq'
    obtain ⟨k,n,hx'⟩ := fibre_node q hq hk (hJ x hx) (hqb.trans hq'.symm)
    exact grid_limit_agrees ha f m (by omega) b 1 (OrderedRing.zero_lt_one) k n x (g x) hx' (hconv x hx)

#print axioms local_fibre_extension

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem lim_segment {u : Nat → R} {x l r : R} (hu : converges u x) (hl : l<x) (hr : x<r) :
    ∃ N,∀ n,N≤n → closedSegment l r (u n) := by
  obtain ⟨N,hN⟩ := hu (x-l) (by grind)
  obtain ⟨M,hM⟩ := hu (r-x) (by grind)
  refine ⟨max N M,?_⟩
  intro n hn
  have h₁ := hN n (by omega)
  have h₂ := hM n (by omega)
  unfold near at *; unfold closedSegment; grind

omit [LE R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem lim_contWithin {J : R → Prop} {f : R → R} {u : Nat → R} {x : R}
    (hf : continuousWithin J f x) (hu : converges u x)
    (hJ : ∃ N,∀ n,N≤n → J (u n)) : converges (fun n => f (u n)) (f x) := by
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := hf ε hε
  obtain ⟨N,hN⟩ := hu δ hδ
  obtain ⟨M,hM⟩ := hJ
  exact ⟨max N M,fun n hn => hc _ (hM n (by omega)) (hN n (by omega))⟩

/-- A local extension on a segment with the marked position strictly
inside; all function data come from the actual interpolation limit. -/
structure FibrePatch (q : R → G) (I : OpenInterval R) (f : R → R) (c : G) (x : R) where
  left : R
  right : R
  left_lt : left<x
  right_lt : x<right
  left_in : I.contains left
  right_in : I.contains right
  fn : R → R
  continuous : ∀ y,closedSegment left right y → continuousWithin (closedSegment left right) fn y
  agrees : ∀ y,closedSegment left right y → q y=c → fn y=f y

theorem patch_exists
    (ha : Archimedean (R := R)) (hc : SequentialComplete (R := R))
    (q : R → G) (hq : ∀ a b,q (a+b)=q a+q b) (hd : DenseFibres q) (hk : ExactDyadicKernel q)
    (I : OpenInterval R) (m : Nat) (hm : 2≤m) (f ω : R → R) (hf : PureBound I ω f m)
    (E ρ : R) (hE : 0≤E) (hp : 0<ρ) (hl : ρ<1)
    (hω : ∀ k,0≤ω (halfMesh (1:R) (k+1)) ∧ ω (halfMesh (1:R) (k+1))≤E*powerBound ρ k)
    (c : G) (x : R) (hx : I.contains x) : Nonempty (FibrePatch q I f c x) := by
  obtain ⟨ε,hε,hopen⟩ := I.isOpen x hx
  have hhalf : 0<ε/2 := by rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos hε (inv_pos (by grind))
  let l := x-ε/2
  let r := x+ε/2
  have hl' : l<x := by dsimp [l]; grind
  have hr' : x<r := by dsimp [r]; grind
  have hli : I.contains l := by apply hopen; unfold near l; grind
  have hri : I.contains r := by apply hopen; unfold near r; grind
  obtain ⟨g,hg,hagree⟩ := local_fibre_extension ha hc q hq hd hk I m hm f ω hf E ρ hE hp hl hω c l r hli hri
  exact ⟨⟨l,r,hl',hr',hli,hri,g,hg,hagree⟩⟩

omit [IntModule G] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem patch_agreement (ha : Archimedean (R := R)) {q : R → G} (hd : DenseFibres q)
    {I : OpenInterval R} {f : R → R} {c : G} {x y z : R}
    (p : FibrePatch q I f c x) (r : FibrePatch q I f c y)
    (hp : p.left<z ∧ z<p.right) (hr : r.left<z ∧ z<r.right) :
    p.fn z=r.fn z := by
  obtain ⟨u,hu,hqu⟩ := fibre_sequence ha hd c z
  obtain ⟨N,hN⟩ := lim_segment hu hp.1 hp.2
  obtain ⟨M,hM⟩ := lim_segment hu hr.1 hr.2
  have h₁ := lim_contWithin (p.continuous z ⟨by grind [hp.1],by grind [hp.2]⟩) hu ⟨N,hN⟩
  have h₂ := lim_contWithin (r.continuous z ⟨by grind [hr.1],by grind [hr.2]⟩) hu ⟨M,hM⟩
  have he : ∃ N,∀ n,N≤n → p.fn (u n)≤r.fn (u n) := by
    refine ⟨max N M,?_⟩
    intro n hn
    rw [p.agrees _ (hN n (by omega)) (hqu n).1,r.agrees _ (hM n (by omega)) (hqu n).1]
    exact IsPreorder.le_refl _
  have he' : ∃ N,∀ n,N≤n → r.fn (u n)≤p.fn (u n) := by
    refine ⟨max N M,?_⟩
    intro n hn
    rw [p.agrees _ (hN n (by omega)) (hqu n).1,r.agrees _ (hM n (by omega)) (hqu n).1]
    exact IsPreorder.le_refl _
  have hpq := lim_upper h₁ h₂ he
  have hqp := lim_upper h₂ h₁ he'
  grind

/-- Assemble the local grid limits on all dense cosets into one family
of continuous extensions, with no measurability or boundedness of f. -/
theorem fibre_extensions
    (ha : Archimedean (R := R)) (hc : SequentialComplete (R := R))
    (q : R → G) (hq : ∀ a b,q (a+b)=q a+q b) (hd : DenseFibres q) (hk : ExactDyadicKernel q)
    (I : OpenInterval R) (m : Nat) (hm : 2≤m) (f ω : R → R) (hf : PureBound I ω f m)
    (E ρ : R) (hE : 0≤E) (hp : 0<ρ) (hl : ρ<1)
    (hω : ∀ k,0≤ω (halfMesh (1:R) (k+1)) ∧ ω (halfMesh (1:R) (k+1))≤E*powerBound ρ k) :
    ∃ g : G → R → R, (∀ x,I.contains x → g (q x) x=f x) ∧
      (∀ c x,I.contains x → continuousAt (g c) x) := by
  classical
  let patch := fun c x (hx : I.contains x) => Classical.choice
    (patch_exists ha hc q hq hd hk I m hm f ω hf E ρ hE hp hl hω c x hx)
  let g := fun c x => if hx : I.contains x then (patch c x hx).fn x else 0
  have hval : ∀ c x (hx : I.contains x),g c x=(patch c x hx).fn x := by
    intro c x hx; dsimp [g]; rw [dite_eq_left hx]
  refine ⟨g,?_,?_⟩
  · intro x hx
    let p := patch (q x) x hx
    rw [hval (q x) x hx]
    exact p.agrees x ⟨by have := p.left_lt; grind,by have := p.right_lt; grind⟩ rfl
  · intro c x hx ε hε
    let p := patch c x hx
    have hpx : p.left<x ∧ x<p.right := ⟨p.left_lt,p.right_lt⟩
    obtain ⟨δ,hδ,hc'⟩ := p.continuous x ⟨by grind [hpx.1],by grind [hpx.2]⟩ ε hε
    let d := minR δ (minR (x-p.left) (p.right-x))
    have hdpos : 0<d := minR_pos hδ (minR_pos (by grind [hpx.1]) (by grind [hpx.2]))
    refine ⟨d,hdpos,?_⟩
    intro y hy
    have hδ' := minR_left δ (minR (x-p.left) (p.right-x))
    have hleft := IsPreorder.le_trans _ _ _ (minR_right δ _) (minR_left (x-p.left) (p.right-x))
    have hright := IsPreorder.le_trans _ _ _ (minR_right δ _) (minR_right (x-p.left) (p.right-x))
    have hy' : p.left<y ∧ y<p.right := by
      have hh₁ := near_mono hy hleft
      have hh₂ := near_mono hy hright
      unfold near at *
      grind
    have hIy : I.contains y := I.convex p.left_in p.right_in (by grind [hy'.1]) (by grind [hy'.2])
    let r := patch c y hIy
    have hEq := patch_agreement ha hd p r hy' ⟨r.left_lt,r.right_lt⟩
    rw [hval c y hIy,hval c x hx]
    change near (r.fn y) (p.fn x) ε
    rw [← hEq]
    exact hc' y ⟨by grind [hy'.1],by grind [hy'.2]⟩ (near_mono hy hδ')

/-- Combining actual continuous fibre extensions with the exact coset
argument gives the local polynomial decomposition without assuming
continuous extensions. The only real-analysis properties are ordered
field completeness and the power-modulus continuity and decay. -/
theorem full_local_decomposition
    (ha : Archimedean (R := R)) (hc : SequentialComplete (R := R))
    (q : R → G) (hq : ∀ a b,q (a+b)=q a+q b) (hs : ∀ c,∃ x,q x=c)
    (hk : ExactDyadicKernel q) (I : OpenInterval R) (m : Nat) (hm : 2≤m)
    (f ω : R → R) (hf : PureBound I ω f m)
    (E ρ : R) (hE : 0≤E) (hp : 0<ρ) (hl : ρ<1)
    (hω : ∀ k,0≤ω (halfMesh (1:R) (k+1)) ∧ ω (halfMesh (1:R) (k+1))≤E*powerBound ρ k)
    (h0 : ω 0=0) (hw : ∀ h,0≤h → continuousAt ω h) :
    ∃ P r : R → R, (∀ x,f x=P x+r x) ∧ (∀ x,I.contains x → continuousAt r x) ∧
      (∀ x h,0<h → I.contains x → I.contains (stepPoint x h m) → pureDiff m h P x=0) ∧
      PureBound I ω r m := by
  have hd := dyadic_density ha q hq hs hk
  obtain ⟨g,hg,hcont⟩ := fibre_extensions ha hc q hq hd hk I m hm f ω hf E ρ hE hp hl hω
  exact local_polynomial ha q hq hd I g f ω m hf hg hcont h0 hw

#print axioms fibre_extensions
#print axioms full_local_decomposition
end Frechet
