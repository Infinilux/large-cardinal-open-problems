import Semigroup

namespace TangentCone.Generators
variable {e : Nat} (S : Generators e)

def nonMin (w : Word e) : Word e := w.filter fun i => decide (i≠0)

theorem nonMin_nozero (w : Word e) : ∀ i∈nonMin w,i≠0 := by
  intro i hi
  simpa only [nonMin,List.mem_filter,decide_eq_true_eq] using (List.mem_filter.mp hi).2

theorem nonMin_deficit (w : Word e) : S.deficit (nonMin w)=S.deficit w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp [nonMin] at ih
    by_cases h : i=0
    · subst i; simp [nonMin,deficit,m,ih]
    · simp [nonMin,h,deficit,ih]

theorem weight_mod_deficit (w : Word e) : S.weight w%S.m=S.deficit w%S.m := by
  rw [S.weight_eq,Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]

theorem nonMin_residue (w : Word e) : S.weight (nonMin w)%S.m=S.weight w%S.m := by
  rw [S.weight_mod_deficit,S.nonMin_deficit,S.weight_mod_deficit]

theorem nonzero_deficit_pos (w : Word e) (hn : w≠[]) (h : ∀ i∈w,i≠0) :
    0<S.deficit w := by
  cases w with
  | nil => contradiction
  | cons i w =>
    have hi := S.strict i (h i (by simp))
    change S.m<S.g i at hi
    simp only [deficit]
    omega

theorem min_nat_exists (P : Nat → Prop) (h : ∃ n,P n) :
    ∃ n,P n ∧ ∀ k,P k → n≤k := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ k,k<n ∧ P k
    · obtain ⟨k,hk,hp⟩ := h
      exact ih k hk hp
    · exact ⟨n,hn,fun k hk => by
        by_cases hh : k<n
        · exact False.elim (h ⟨k,hh,hk⟩)
        · omega⟩

/-- The minimum deficit exists in each represented residue class. -/
theorem min_residue (r : Nat) (hr : ∃ w : Word e,S.weight w%S.m=r) :
    ∃ w : Word e,S.weight w%S.m=r ∧ (∀ i∈w,i≠0) ∧
      ∀ v : Word e,S.weight v%S.m=r → S.deficit w≤S.deficit v := by
  let P := fun d : Nat => ∃ w : Word e,S.weight w%S.m=r ∧ S.deficit w=d
  obtain ⟨u,hu⟩ := hr
  obtain ⟨d,⟨w,hw,he⟩,hd⟩ := min_nat_exists P ⟨S.deficit u,u,hu,rfl⟩
  refine ⟨nonMin w,by rw [S.nonMin_residue]; exact hw,nonMin_nozero w,?_⟩
  intro v hv
  rw [S.nonMin_deficit,he]
  exact hd _ ⟨v,hv,rfl⟩

theorem numeric_residue (h : S.Numerical) (r : Nat) (hr : r<S.m) :
    ∃ w : Word e,S.weight w%S.m=r := by
  obtain ⟨N,hN⟩ := h
  have hN' : N≤N*S.m+r := by
    have hp := Nat.mul_le_mul_left N S.min_pos
    change N*1≤N*S.m at hp
    omega
  obtain ⟨w,hw⟩ := hN _ hN'
  exact ⟨w,by rw [hw,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hr]⟩

/-- If two prefix residues repeat, delete the nonempty intervening block.
This preserves the total residue and strictly decreases the deficit. -/
theorem delete_cycle (w : Word e) (h0 : ∀ i∈w,i≠0) {i j : Nat}
    (hij : i<j) (hj : j≤w.length)
    (he : S.weight (w.take i)%S.m=S.weight (w.take j)%S.m) :
    ∃ v : Word e, S.weight v%S.m=S.weight w%S.m ∧ S.deficit v<S.deficit w := by
  let A := w.take i
  let B := (w.drop i).take (j-i)
  let C := w.drop j
  have ht : w.take j=A++B := by
    have hh : i+(j-i)=j := by omega
    dsimp [A,B]
    rw [← List.take_add,hh]
  have hsplit : w=A++B++C := by
    rw [← ht]; exact (List.take_append_drop j w).symm
  have hlen : B.length=j-i := by
    simp [B,List.length_take,List.length_drop]
    omega
  have hBn : B≠[] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hpos := S.nonzero_deficit_pos B hBn
    (fun a ha => h0 a (List.mem_of_mem_drop (List.mem_of_mem_take ha)))
  refine ⟨A++C,?_,?_⟩
  · change S.weight (A++C)%S.m=S.weight w%S.m
    rw [hsplit,S.weight_append,S.weight_append,Nat.add_mod,Nat.add_mod (S.weight (A++B))]
    rw [← ht,← he]
  · rw [hsplit,S.deficit_append,S.deficit_append,S.deficit_append]
    omega

/-- Prefix residues of a minimum-deficit word cannot repeat, so the
word has length at most m−1 by a finite pigeonhole argument. -/
theorem minimal_length {w : Word e} (h0 : ∀ i∈w,i≠0)
    (hmin : ∀ v : Word e,S.weight v%S.m=S.weight w%S.m → S.deficit w≤S.deficit v) :
    w.length+1≤S.m := by
  let f : Fin (w.length+1) → Fin S.m := fun i =>
    ⟨S.weight (w.take i.val)%S.m,Nat.mod_lt _ S.min_pos⟩
  let ys := List.ofFn f
  have hn : ys.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj hh
    simp only [ys,List.getElem_ofFn] at hh
    have he := congrArg Fin.val hh
    change S.weight (w.take i)%S.m=S.weight (w.take j)%S.m at he
    have hi' : i≤w.length := by simpa [ys] using (Nat.le_of_lt_succ (by simpa [ys] using hi : i<w.length+1))
    have hj' : j≤w.length := by simpa [ys] using (Nat.le_of_lt_succ (by simpa [ys] using hj : j<w.length+1))
    by_cases h : i=j
    · exact h
    · exfalso
      by_cases hij : i<j
      · obtain ⟨v,hv,hh⟩ := S.delete_cycle w h0 hij hj' he
        have := hmin v hv
        omega
      · have hji : j<i := by omega
        obtain ⟨v,hv,hh⟩ := S.delete_cycle w h0 hji hi' he.symm
        have := hmin v hv
        omega
  have hsub : ys ⊆ List.finRange S.m := fun a _ => List.mem_finRange a
  have := hn.length_le_of_subset hsub
  simpa [ys] using this

theorem min_residue_short (h : S.Numerical) (r : Nat) (hr : r<S.m) :
    ∃ w : Word e,S.weight w%S.m=r ∧ w.length+1≤S.m ∧
      S.weight w≤(S.m-1)*S.maxGen ∧
      ∀ v : Word e,S.weight v%S.m=r → S.deficit w≤S.deficit v := by
  obtain ⟨w,hw,h0,hmin⟩ := S.min_residue r (S.numeric_residue h r hr)
  have hl := S.minimal_length h0 (fun v hv => hmin v (hv.trans hw))
  refine ⟨w,hw,hl,?_,hmin⟩
  have hm := Nat.mul_le_mul_right S.maxGen (show w.length≤S.m-1 by omega)
  have hu := S.weight_upper w
  rw [Nat.mul_comm S.maxGen w.length] at hu
  exact Nat.le_trans hu hm

theorem same_residue_extend {a b : Nat} (h : a%S.m=b%S.m) (hle : a≤b) :
    ∃ k,b=a+S.m*k := by
  have ha := Nat.mod_add_div a S.m
  have hb := Nat.mod_add_div b S.m
  have hd := Nat.div_le_div_right (c := S.m) hle
  refine ⟨b/S.m-a/S.m,?_⟩
  rw [Nat.mul_sub]
  omega

/-- If a minimum-deficit representative is short enough to fit, adding
copies of m is optimal, not merely a lower bound on the order. -/
theorem deficit_zeros (k : Nat) : S.deficit (List.replicate k (0:Fin (e+1)))=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,deficit,m,ih]

theorem exact_order_of_min {s : Nat} {w : Word e}
    (hw : S.weight w≤s) (hr : S.weight w%S.m=s%S.m)
    (hmin : ∀ v : Word e,S.weight v%S.m=s%S.m → S.deficit w≤S.deficit v) :
    S.Representable s ∧ s=S.m*S.ord s+S.deficit w := by
  obtain ⟨k,hk⟩ := S.same_residue_extend hr hw
  let u := w++List.replicate k (0:Fin (e+1))
  have hu : S.weight u=s := by
    dsimp [u]; rw [S.weight_append,S.weight_zeros,← hk]
  have hs : S.Representable s := ⟨u,hu⟩
  have hd : S.deficit u=S.deficit w := by
    dsimp [u]; rw [S.deficit_append]
    rw [S.deficit_zeros,Nat.add_zero]
  have h₁ := S.ord_upper u hu
  obtain ⟨v,hv,hvo⟩ := S.ord_witness hs
  have h₂ := hmin v (by rw [hv])
  have h₃ := S.weight_eq u
  have h₄ := S.weight_eq v
  rw [hu,hd] at h₃
  rw [hv,hvo] at h₄
  have hm := Nat.mul_le_mul_left S.m h₁
  refine ⟨hs,?_⟩
  omega

/-- The actual eventual order increment, starting at (m−1)g_max. -/
theorem order_stable (h : S.Numerical) {s : Nat}
    (hs : (S.m-1)*S.maxGen≤s) :
    S.Representable s ∧ S.Representable (s+S.m) ∧ S.ord (s+S.m)=S.ord s+1 := by
  obtain ⟨w,hw,_,hshort,hmin⟩ := S.min_residue_short h (s%S.m) (Nat.mod_lt _ S.min_pos)
  obtain ⟨hs',he⟩ := S.exact_order_of_min (Nat.le_trans hshort hs) hw hmin
  have hr : (s+S.m)%S.m=s%S.m := by simp
  obtain ⟨ht,ht'⟩ := S.exact_order_of_min (show S.weight w≤s+S.m by omega)
    (hw.trans hr.symm) (fun v hv => hmin v (hv.trans hr))
  refine ⟨hs',ht,?_⟩
  apply Nat.eq_of_mul_eq_mul_left S.min_pos
  change S.m*S.ord (s+S.m)=S.m*(S.ord s+1)
  rw [Nat.mul_succ]
  omega

#print axioms order_stable
end TangentCone.Generators
