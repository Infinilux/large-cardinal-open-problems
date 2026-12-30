import FibreExtension

namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
variable [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)]

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem reverse_pure (m : Nat) (h x : R) (f : R → R) :
    pureDiff m (-h) f (x+countR m*h)=powerBound (-1:R) m*pureDiff m h f x := by
  induction m generalizing x with
  | zero => simp [pureDiff,mixed,countR,powerBound]; grind
  | succ m ih =>
    rw [pure_succ,pure_succ]
    unfold delta
    have h₁ : x+countR (m+1)*h+(-h)=x+countR m*h := by rw [count_mul_step]; grind
    have h₂ : x+countR (m+1)*h=(x+h)+countR m*h := by rw [count_mul_step]; grind
    rw [h₁,h₂,ih x,ih (x+h)]
    simp only [powerBound]
    grind

def LocalPureZero (I : OpenInterval R) (m : Nat) (P : R → R) : Prop :=
  ∀ x h,0<h → I.contains x → I.contains (stepPoint x h m) → pureDiff m h P x=0

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem stepPoint_count (x h : R) (n : Nat) :
    stepPoint x h n=x+countR n*h := by rw [stepPoint_eq,← scalar_count]; congr 1; grind

omit [DecidableRel (α := R) (· ≤ ·)] in
theorem local_zero_signed {I : OpenInterval R} {m : Nat} {P : R → R} (hP : LocalPureZero I m P)
    (hm : 0<m) (x h : R) (hx : I.contains x) (he : I.contains (stepPoint x h m)) :
    pureDiff m h P x=0 := by
  by_cases hp : 0<h
  · exact hP x h hp hx he
  · by_cases hz : h=0
    · subst h
      cases m with
      | zero => omega
      | succ m =>
        rw [pure_succ]
        unfold delta; grind
    · have hneg : 0 < -h := by grind
      let a := stepPoint x h m
      have ha : stepPoint a (-h) m=x := by
        rw [stepPoint_count]
        dsimp [a]; rw [stepPoint_count]; grind
      have hzero := hP a (-h) hneg he (ha.symm ▸ hx)
      have hr := reverse_pure m (-h) a P
      have hx' : a+countR m*(-h)=x := by dsimp [a]; rw [stepPoint_count]; grind
      rw [hx',show -(-h)=h by grind,hzero] at hr
      grind

def lineValue (x0 z : R) (P : R → R) (t : R) : R := P (x0+t*(z-x0))

def lineNode (k : Nat) (j : Nat) : R := halfMesh (1:R) k*countR j

def lineNodes (k m : Nat) : List R :=
  (indexNodes (R := R) 1 m).map fun t => halfMesh (1:R) k*t

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem lineNodes_length (k m : Nat) : (lineNodes (R := R) k m).length=m := by
  simp [lineNodes,nodes_length]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem lineNodes_mem (k m : Nat) {j : Nat} (hj : j<m) :
    lineNode (R := R) k j∈lineNodes k m := by
  apply List.mem_map.mpr
  refine ⟨countR j,?_,rfl⟩
  have h := nodes_mem (R := R) 1 m hj
  rwa [Nat.one_mul] at h

omit [DecidableEq R] [DecidableRel (α := R) (· ≤ ·)] in
theorem lineNodes_nodup (k m : Nat) : (lineNodes (R := R) k m).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  simp only [lineNodes,List.getElem_map,indexNodes,List.getElem_ofFn,Nat.one_mul] at he
  have hp := halfMesh_pos (OrderedRing.zero_lt_one (R := R)) k
  have h' : countR (R := R) i=countR j := by
    have hz : halfMesh (1:R) k*(countR i-countR j)=0 := by grind
    grind
  exact count_inj h'

def linePoly (x0 z : R) (P : R → R) (k m : Nat) : R → R :=
  interpolate (lineNodes k m) (lineValue x0 z P)

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableRel (α := R) (· ≤ ·)] in
theorem linePoly_degree (x0 z : R) (P : R → R) (k m : Nat) (h x : R) :
    pureDiff m h (linePoly x0 z P k m) x=0 := by
  have he := interpolation_degree (lineNodes k m) (lineValue x0 z P) h x
  rw [lineNodes_length] at he
  exact he

omit [DecidableRel (α := R) (· ≤ ·)] in
theorem linePoly_exact (x0 z : R) (P : R → R) (k m : Nat) {j : Nat} (hj : j<m) :
    linePoly x0 z P k m (lineNode k j)=lineValue x0 z P (lineNode k j) :=
  interpolation_exact _ _ (lineNodes_nodup k m) (lineNodes_mem k m hj)

def LineWindow (I : OpenInterval R) (x0 z : R) (k L : Nat) : Prop :=
  ∀ j,j≤L → I.contains (x0+lineNode k j*(z-x0))

omit [DecidableEq R] in
theorem line_window_exists (ha : Archimedean (R := R)) (I : OpenInterval R)
    (x0 z : R) (hx0 : I.contains x0) (L : Nat) :
    ∃ N,∀ k,N≤k → LineWindow I x0 z k L := by
  obtain ⟨ε,hε,hI⟩ := I.isOpen x0 hx0
  let C := countR L*magnitude (z-x0)
  have hC : 0≤C := OrderedRing.mul_nonneg (count_nonneg _) (mag_nonneg _)
  have hlim := lim_const_mul (c := C) (halfMesh_lim ha (OrderedRing.zero_lt_one (R := R)))
  have hz : C*0=0 := by grind
  rw [hz] at hlim
  obtain ⟨N,hN⟩ := hlim ε hε
  refine ⟨N,?_⟩
  intro k hk j hj
  apply hI
  have ht := hN k hk
  have hp := halfMesh_pos (OrderedRing.zero_lt_one (R := R)) k
  have hcount := count_mono (R := R) hj
  have hn := OrderedRing.mul_nonneg (show 0≤halfMesh (1:R) k by grind) (count_nonneg (R := R) j)
  have hu := OrderedRing.mul_le_mul_of_nonneg_left hcount (show 0≤halfMesh (1:R) k by grind)
  have hmag := mag_bounds (z-x0)
  have hmul := within_mul (a := halfMesh (1:R) k*countR L) (x := halfMesh (1:R) k*countR j)
    (by unfold within; grind) hmag (OrderedRing.mul_nonneg (show 0≤halfMesh (1:R) k by grind) (count_nonneg L))
  -- Replace width |z-x0| by the normal-form bound.
  have hh : halfMesh (1:R) k*countR L*magnitude (z-x0)=C*halfMesh (1:R) k := by dsimp [C]; grind
  rw [hh] at hmul
  unfold near within at *
  unfold lineNode
  grind

omit [DecidableRel (α := R) (· ≤ ·)] in
theorem linePoly_window (I : OpenInterval R) (m : Nat) (hm : 0<m) (P : R → R)
    (hP : LocalPureZero I m P) (x0 z : R) (k L : Nat)
    (hw : LineWindow I x0 z k L) :
    ∀ n,n≤L → linePoly x0 z P k m (lineNode k n)=lineValue x0 z P (lineNode k n) := by
  let e := fun j => lineValue x0 z P (lineNode k j)-linePoly x0 z P k m (lineNode k j)
  have hinit : ∀ j,j<m → e j=0 := by
    intro j hj
    dsimp [e]; rw [linePoly_exact _ _ _ _ _ hj]; grind
  have hd : ∀ j,j+m≤L → within (0:R) (diffN m e j) := by
    intro j hj
    have hfun : e=(fun n => lineValue x0 z P (lineNode k n)-linePoly x0 z P k m (lineNode k n)) := rfl
    rw [hfun,diffN_sub]
    have hp : diffN m (fun n => linePoly x0 z P k m (lineNode k n)) j=0 := by
      have he : (fun n => linePoly x0 z P k m (lineNode k n))=
        fun n => linePoly x0 z P k m ((0:R)+n • halfMesh 1 k) := by
        funext n; unfold lineNode
        rw [scalar_count]; grind
      rw [he,diffN_along]
      exact linePoly_degree _ _ _ _ _ _ _
    have hf : diffN m (fun n => lineValue x0 z P (lineNode k n)) j=0 := by
      let d := halfMesh (1:R) k*(z-x0)
      have hfun : (fun n => lineValue x0 z P (lineNode k n))=fun n => P (x0+d*countR n) := by
        funext n; unfold lineValue lineNode d; congr 1; grind
      rw [hfun,affine_samples]
      apply local_zero_signed hP hm
      · have hh := hw j (by omega)
        change I.contains (x0+halfMesh (1:R) k*countR j*(z-x0)) at hh
        have he : x0+d*countR j=x0+halfMesh (1:R) k*countR j*(z-x0) := by unfold d; grind
        rwa [he]
      · have hh := hw (j+m) hj
        change I.contains (x0+halfMesh (1:R) k*countR (j+m)*(z-x0)) at hh
        rw [stepPoint_count]
        have he : x0+d*countR j+countR m*d=x0+halfMesh (1:R) k*countR (j+m)*(z-x0) := by
          unfold d; rw [count_add]; grind
        rwa [he]
    change within 0 (diffN m (fun n => lineValue x0 z P (lineNode k n)) j - diffN m (fun n => linePoly x0 z P k m (lineNode k n)) j)
    rw [hf,hp]
    unfold within; grind
  intro n hn
  have h := zero_initial_bound m L e 0 (IsPreorder.le_refl _) hinit hd n hn
  unfold within e at h
  grind

/-- Two successive radial interpolants agree at every nonnegative real
parameter once the fine window includes the initial coarse nodes. -/
theorem linePoly_stabilizes (ha : Archimedean (R := R)) (I : OpenInterval R)
    (m : Nat) (hm : 0<m) (P : R → R) (hP : LocalPureZero I m P)
    (x0 z : R) (k : Nat) (hw : LineWindow I x0 z (k+1) (2*m)) :
    ∀ t,0≤t → linePoly x0 z P k m t=linePoly x0 z P (k+1) m t := by
  let u := fun t => linePoly x0 z P k m t-linePoly x0 z P (k+1) m t
  have hz : ∀ d y,pureDiff m d u y=0 := by
    intro d y
    change mixed (List.replicate m d) (fun t => linePoly x0 z P k m t-linePoly x0 z P (k+1) m t) y=0
    rw [mixed_sub]
    change pureDiff m d (linePoly x0 z P k m) y-pureDiff m d (linePoly x0 z P (k+1) m) y=0
    rw [linePoly_degree,linePoly_degree]; grind
  have hi : ∀ j : Nat,j<m → u (0+j • halfMesh (1:R) k)=0 := by
    intro j hj
    have he : (0:R)+j • halfMesh (1:R) k=lineNode k j := by
      unfold lineNode; rw [← scalar_count]; grind
    rw [he]
    change linePoly x0 z P k m (lineNode k j)-linePoly x0 z P (k+1) m (lineNode k j)=0
    rw [linePoly_exact _ _ _ _ _ hj]
    have heq : lineNode (R := R) k j=lineNode (k+1) (2*j) := by
      unfold lineNode
      have h : 2*j=j+j := by omega
      rw [h,count_add,← halfMesh_double (1:R) k]; grind
    rw [heq,linePoly_window I m hm P hP x0 z (k+1) (2*m) hw (2*j) (by omega)]
    grind
  have hc : ∀ x,0≤x → continuousAt u x := by
    intro x hx
    apply sequential_continuity ha
    intro s hs
    exact lim_sub (interpolation_lim _ _ hs) (interpolation_lim _ _ hs)
  intro t ht
  have hh := ray_zero ha m u 0 (halfMesh (1:R) k) (halfMesh_pos (OrderedRing.zero_lt_one) k) hz hi hc t ht
  change linePoly x0 z P k m t-linePoly x0 z P (k+1) m t=0 at hh
  grind

#print axioms linePoly_stabilizes

noncomputable def lineScale (ha : Archimedean (R := R)) (I : OpenInterval R)
    (x0 z : R) (hx0 : I.contains x0) (m : Nat) : Nat :=
  Classical.choose (line_window_exists ha I x0 z hx0 (2*m))

omit [DecidableEq R] in
theorem lineScale_spec (ha : Archimedean (R := R)) (I : OpenInterval R)
    (x0 z : R) (hx0 : I.contains x0) (m k : Nat)
    (hk : lineScale ha I x0 z hx0 m≤k) :
    LineWindow I x0 z k (2*m) :=
  Classical.choose_spec (line_window_exists ha I x0 z hx0 (2*m)) k hk

theorem linePoly_stable (ha : Archimedean (R := R)) (I : OpenInterval R)
    (m : Nat) (hm : 0<m) (P : R → R) (hP : LocalPureZero I m P)
    (x0 z : R) (hx0 : I.contains x0) (k : Nat)
    (hk : lineScale ha I x0 z hx0 m≤k) (t : R) (ht : 0≤t) :
    linePoly x0 z P (lineScale ha I x0 z hx0 m) m t=linePoly x0 z P k m t := by
  induction k with
  | zero =>
    have h : lineScale ha I x0 z hx0 m=0 := by omega
    rw [h]
  | succ k ih =>
    by_cases h : lineScale ha I x0 z hx0 m≤k
    · exact (ih h).trans (linePoly_stabilizes ha I m hm P hP x0 z k
        (lineScale_spec ha I x0 z hx0 m (k+1) hk) t ht)
    · have he : lineScale ha I x0 z hx0 m=k+1 := by omega
      rw [he]

noncomputable def extendPolynomial (ha : Archimedean (R := R)) (I : OpenInterval R)
    (m : Nat) (P : R → R) (x0 : R) (hx0 : I.contains x0) (z : R) : R :=
  linePoly x0 z P (lineScale ha I x0 z hx0 m) m 1

theorem extend_at_scale (ha : Archimedean (R := R)) (I : OpenInterval R)
    (m : Nat) (hm : 0<m) (P : R → R) (hP : LocalPureZero I m P)
    (x0 z : R) (hx0 : I.contains x0) (k : Nat)
    (hk : lineScale ha I x0 z hx0 m≤k) :
    extendPolynomial ha I m P x0 hx0 z=linePoly x0 z P k m 1 :=
  linePoly_stable ha I m hm P hP x0 z hx0 k hk 1 (by grind)

omit [DecidableEq R] in
theorem segment_window (I : OpenInterval R) (x0 z : R) (hx0 : I.contains x0) (hz : I.contains z)
    (k : Nat) : LineWindow I x0 z k (2^k) := by
  intro j hj
  have hpos := halfMesh_pos (OrderedRing.zero_lt_one (R := R)) k
  have hlow := OrderedRing.mul_nonneg (show 0≤halfMesh (1:R) k by grind) (count_nonneg j)
  have hhigh := OrderedRing.mul_le_mul_of_nonneg_left (count_mono (R := R) hj) (show 0≤halfMesh (1:R) k by grind)
  have he : halfMesh (1:R) k*countR (2^k)=1 := by
    have hh := halfMesh_factor (1:R) k
    grind
  rw [he] at hhigh
  let t := lineNode (R := R) k j
  have ht : 0≤t ∧ t≤1 := ⟨hlow,hhigh⟩
  change I.contains (x0+t*(z-x0))
  by_cases h : x0≤z
  · have hp := OrderedRing.mul_nonneg ht.1 (show 0≤z-x0 by grind)
    have hh := OrderedRing.mul_le_mul_of_nonneg_right ht.2 (show 0≤z-x0 by grind)
    exact I.convex hx0 hz (by grind) (by grind)
  · have hp := OrderedRing.mul_nonneg ht.1 (show 0≤x0-z by grind)
    have hh := OrderedRing.mul_le_mul_of_nonneg_right ht.2 (show 0≤x0-z by grind)
    have heq : t*(z-x0)=-(t*(x0-z)) := by grind
    rw [heq]
    exact I.convex hz hx0 (by grind) (by grind)

theorem extension_agrees (ha : Archimedean (R := R)) (I : OpenInterval R)
    (m : Nat) (hm : 0<m) (P : R → R) (hP : LocalPureZero I m P)
    (x0 z : R) (hx0 : I.contains x0) (hz : I.contains z) :
    extendPolynomial ha I m P x0 hx0 z=P z := by
  let k := lineScale ha I x0 z hx0 m
  rw [extend_at_scale ha I m hm P hP x0 z hx0 k (Nat.le_refl _)]
  have h := linePoly_window I m hm P hP x0 z k (2^k) (segment_window I x0 z hx0 hz k) (2^k) (Nat.le_refl _)
  have he : lineNode (R := R) k (2^k)=1 := by
    unfold lineNode; have := halfMesh_factor (1:R) k; grind
  rw [he] at h
  unfold lineValue at h
  have heq : x0+1*(z-x0)=z := by grind
  rwa [heq] at h

theorem uniform_nat_bound (m : Nat) (s : Nat → Nat) : ∃ k,∀ j,j≤m → s j≤k := by
  induction m with
  | zero => exact ⟨s 0,fun j hj => by have : j=0 := by omega
                                      subst j; omega⟩
  | succ m ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨max k (s (m+1)),?_⟩
    intro j hj
    by_cases h : j≤m
    · exact Nat.le_trans (hk j h) (Nat.le_max_left _ _)
    · have he : j=m+1 := by omega
      subst j; exact Nat.le_max_right _ _

/-- The globally extended polynomial satisfies the pure equation for
every real increment, including negative increments. The proof uses one
common sufficiently fine dyadic scale for the m+1 radial polynomials,
then the actual finite differences in the radial parameter. -/
theorem extension_global_zero (ha : Archimedean (R := R)) (I : OpenInterval R)
    (m : Nat) (hm : 0<m) (P : R → R) (hP : LocalPureZero I m P)
    (x0 : R) (hx0 : I.contains x0) (z h : R) :
    pureDiff m h (extendPolynomial ha I m P x0 hx0) z=0 := by
  let scale := fun j : Nat => lineScale ha I x0 (stepPoint z h j) hx0 m
  obtain ⟨k,hk⟩ := uniform_nat_bound m scale
  let g := fun j : Nat => linePoly x0 (stepPoint z h j) P k m
  let F := fun t => diffN m (fun j => g j t) 0
  have hz : ∀ d y,pureDiff m d F y=0 := by
    intro d y
    change mixed (List.replicate m d) (fun t => diffN m (fun j => g j t) 0) y=0
    rw [← diffN_mixed]
    have he : (fun j => mixed (List.replicate m d) (g j) y)=(fun _ => (0:R)) := by
      funext j
      exact linePoly_degree x0 (stepPoint z h j) P k m d y
    rw [he,diffN_zero]
  have hcont : ∀ y,0≤y → continuousAt F y := by
    intro y _
    apply sequential_continuity ha
    intro u hu
    exact lim_diffN m (fun n j => g j (u n)) (fun j => g j y)
      (fun j _ => interpolation_lim _ _ hu)
  have hi : ∀ i : Nat,i<m → F (0+i • halfMesh (1:R) k)=0 := by
    intro i hi
    have ht : (0:R)+i • halfMesh (1:R) k=lineNode k i := by
      unfold lineNode; rw [scalar_count]; grind
    rw [ht]
    let t := lineNode (R := R) k i
    have he : ∀ j,j≤m → g j t=P (x0+t*(stepPoint z h j-x0)) := by
      intro j hj
      exact linePoly_exact _ _ _ _ _ hi
    have hF : F t=diffN m (fun j => P (x0+t*(stepPoint z h j-x0))) 0 := by
      exact prefix_diffN m _ _ he
    let b := x0+t*(z-x0)
    let d := t*h
    have hfun : (fun j => P (x0+t*(stepPoint z h j-x0)))=(fun j => P (stepPoint b d j)) := by
      funext j; rw [stepPoint_count,stepPoint_count]; congr 1; dsimp [b,d]; grind
    rw [hF,hfun,pure_sample]
    have hw0 := lineScale_spec ha I x0 (stepPoint z h 0) hx0 m k (hk 0 (by omega)) i (by omega)
    have hwm := lineScale_spec ha I x0 (stepPoint z h m) hx0 m k (hk m (by omega)) i (by omega)
    have hb : I.contains b := hw0
    have heq : stepPoint b d m=x0+t*(stepPoint z h m-x0) := by
      rw [stepPoint_count,stepPoint_count]; dsimp [b,d]; grind
    rw [← heq] at hwm
    exact local_zero_signed hP hm b d hb hwm
  have hF : F 1=0 := ray_zero ha m F 0 (halfMesh 1 k)
    (halfMesh_pos (OrderedRing.zero_lt_one (R := R)) k) hz hi hcont 1 (by grind)
  rw [← pure_sample]
  have heq : diffN m (fun j => extendPolynomial ha I m P x0 hx0 (stepPoint z h j)) 0=F 1 := by
    apply prefix_diffN
    intro j hj
    exact extend_at_scale ha I m hm P hP x0 _ hx0 k (hk j hj)
  exact heq.trans hF

theorem global_extension (ha : Archimedean (R := R)) (I : OpenInterval R)
    (m : Nat) (hm : 0<m) (P : R → R) (hP : LocalPureZero I m P)
    (x0 : R) (hx0 : I.contains x0) :
    ∃ Q : R → R,(∀ z,I.contains z → Q z=P z) ∧ ∀ z h,pureDiff m h Q z=0 :=
  ⟨extendPolynomial ha I m P x0 hx0,
    fun z hz => extension_agrees ha I m hm P hP x0 z hx0 hz,
    extension_global_zero ha I m hm P hP x0 hx0⟩

#print axioms global_extension
end Frechet
