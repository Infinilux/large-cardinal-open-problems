import LinearBounds

/-! The source construction H_{4,r}, and the sharp excess for every s ≥ 8. -/
namespace SingleVertexJoin

namespace Large

def v {r : Nat} (i : Fin r) (c : Fin 3) : Fin (3*r) :=
  ⟨3*i.val+c.val, by omega⟩

def row {r : Nat} (x : Fin (3*r)) : Fin r := ⟨x.val/3, by omega⟩
def col {r : Nat} (x : Fin (3*r)) : Fin 3 := ⟨x.val%3, by omega⟩

@[simp] theorem row_v {r : Nat} (i : Fin r) (c : Fin 3) : row (v i c) = i := by
  apply Fin.ext
  change (3*i.val+c.val)/3 = i.val
  omega

@[simp] theorem col_v {r : Nat} (i : Fin r) (c : Fin 3) : col (v i c) = c := by
  apply Fin.ext
  change (3*i.val+c.val)%3 = c.val
  omega

@[simp] theorem v_row_col {r : Nat} (x : Fin (3*r)) : v (row x) (col x) = x := by
  apply Fin.ext
  change 3*(x.val/3)+x.val%3 = x.val
  omega

@[simp] theorem v_eq {r : Nat} (i j : Fin r) (a b : Fin 3) :
    v i a = v j b ↔ i = j ∧ a = b := by
  constructor
  · intro he
    exact ⟨by simpa using congrArg row he, by simpa using congrArg col he⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def G (r : Nat) : Graph (3*r) where
  adj x y := decide (row x ≠ row y ∧ (col x ≠ col y ∨ col x = 0))
  symm x y := by
    by_cases h : col x = col y
    · simp [h, ne_comm]
    · simp [h, Ne.symm h, ne_comm]
  loopless x := by simp

@[simp] theorem adj_v {r : Nat} (i j : Fin r) (a b : Fin 3) :
    (G r).adj (v i a) (v j b) = decide (i ≠ j ∧ (a ≠ b ∨ a = 0)) := by simp [G]

def S (r : Nat) : Fin (3*r) → Bool := fun x => decide (col x ≠ 0)

@[simp] theorem basis_v {r : Nat} (i : Fin r) (c : Fin 3) : S r (v i c) = decide (c ≠ 0) := by
  simp [S]

private theorem dist_v {r : Nat} (i j : Fin r) (a b : Fin 3) :
    dist (G r) (v i a) (v j b) =
      if i = j ∧ a = b then 0 else if i ≠ j ∧ (a ≠ b ∨ a = 0) then 1 else 2 := by
  simp [dist]

private theorem hits_list {r : Nat} (x y : Fin (3*r)) (L : List (Fin (3*r)))
    (hd : L.Nodup) (hl : 4 ≤ L.length)
    (h : ∀ z ∈ L, S r z = true ∧ sep (G r) x y z = true) :
    4 ≤ hits (G r) (S r) x y := by
  have hc := size_contains L hd
  have hm : size (fun z => L.contains z) ≤ hits (G r) (S r) x y := by
    apply size_mono
    intro z hz
    exact Bool.and_eq_true_iff.mpr (h z (by simpa using hz))
  omega

private theorem four_rows {r : Nat} (hr : 4 ≤ r) :
    ∃ a b c d : Fin r, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ?_⟩
  simp [Fin.mk.injEq]

private theorem outside_two {r : Nat} (hr : 4 ≤ r) (i j : Fin r) :
    ∃ k l : Fin r, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by
  let a := if i.val ≠ 0 ∧ j.val ≠ 0 then 0 else
    if i.val ≠ 1 ∧ j.val ≠ 1 then 1 else 2
  have ha : a < 3 ∧ a ≠ i.val ∧ a ≠ j.val := by
    dsimp [a]
    split <;> rename_i h
    · omega
    · split <;> omega
  let b := if i.val ≠ 0 ∧ j.val ≠ 0 ∧ a ≠ 0 then 0 else
    if i.val ≠ 1 ∧ j.val ≠ 1 ∧ a ≠ 1 then 1 else
    if i.val ≠ 2 ∧ j.val ≠ 2 ∧ a ≠ 2 then 2 else 3
  have hb : b < 4 ∧ b ≠ i.val ∧ b ≠ j.val ∧ b ≠ a := by
    dsimp [b]
    split
    · omega
    · split
      · omega
      · split <;> omega
  refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ?_⟩
  refine ⟨fun h => ha.2.1 (congrArg Fin.val h), fun h => ha.2.2 (congrArg Fin.val h),
    fun h => hb.2.1 (congrArg Fin.val h), fun h => hb.2.2.1 (congrArg Fin.val h),
    fun h => hb.2.2.2 (congrArg Fin.val h.symm)⟩

private theorem other_color (a : Fin 3) : ∃ b : Fin 3, b ≠ 0 ∧ b ≠ a := by
  by_cases ha : a = 1
  · exact ⟨2, by decide, by rw [ha]; decide⟩
  · exact ⟨1, by decide, Ne.symm ha⟩

-- Swapping the endpoints does not alter the witnesses.
private theorem hits_symm {r : Nat} (x y : Fin (3*r)) :
    hits (G r) (S r) x y = hits (G r) (S r) y x := by
  unfold hits
  congr 1
  funext z
  simp [sep, ne_comm]

private theorem hits_same_row {r : Nat} (hr : 4 ≤ r) (i : Fin r) (a b : Fin 3)
    (hab : a ≠ b) (ha : a ≠ 0) : 4 ≤ hits (G r) (S r) (v i a) (v i b) := by
  obtain ⟨p,q,u,w,hpq,hpu,hpw,hqu,hqw,huw⟩ := four_rows hr
  apply hits_list _ _ [v p a,v q a,v u a,v w a]
  · simp [hpq,hpu,hpw,hqu,hqw,huw]
  · simp
  · intro z hz
    have hrow (k : Fin r) : S r (v k a) = true ∧ sep (G r) (v i a) (v i b) (v k a) = true := by
      by_cases hk : i = k <;> simp [basis_v, ha, sep, dist_v, hk, Ne.symm hab]
    simp at hz
    rcases hz with h | h | h | h <;> subst z <;> exact hrow _

private theorem hits_same_col {r : Nat} (i j : Fin r) (hij : i ≠ j) (a : Fin 3) :
    4 ≤ hits (G r) (S r) (v i a) (v j a) := by
  by_cases ha : a = 0
  · subst a
    apply hits_list _ _ [v i 1,v i 2,v j 1,v j 2]
    · simp [hij]
    · simp
    · intro z hz
      simp at hz
      rcases hz with h | h | h | h <;> subst z <;>
        simp [sep, dist_v, hij, Ne.symm hij]
  · obtain ⟨b,hb,hba⟩ := other_color a
    apply hits_list _ _ [v i a,v j a,v i b,v j b]
    · simp [hij, Ne.symm hij, Ne.symm hba]
    · simp
    · intro z hz
      simp at hz
      rcases hz with h | h | h | h <;> subst z <;>
        simp [ha, hb, sep, dist_v, hij, Ne.symm hij, Ne.symm hba]

private theorem hits_diff_positive {r : Nat} (hr : 4 ≤ r) (i j : Fin r) (hij : i ≠ j)
    (a b : Fin 3) (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) :
    4 ≤ hits (G r) (S r) (v i a) (v j b) := by
  obtain ⟨k,_,hki,hkj,_,_,_⟩ := outside_two hr i j
  apply hits_list _ _ [v i a,v j b,v k a,v k b]
  · simp [hij, Ne.symm hki, Ne.symm hkj, hab]
  · simp
  · intro z hz
    simp at hz
    rcases hz with h | h | h | h <;> subst z <;>
      simp [ha,hb,sep,dist_v,hij,Ne.symm hij,Ne.symm hki,Ne.symm hkj,hab,Ne.symm hab]

private theorem hits_zero_positive {r : Nat} (hr : 4 ≤ r) (i j : Fin r) (hij : i ≠ j)
    (b : Fin 3) (hb : b ≠ 0) : 4 ≤ hits (G r) (S r) (v i 0) (v j b) := by
  obtain ⟨c,hc,hcb⟩ := other_color b
  obtain ⟨k,l,hki,hkj,hli,hlj,hkl⟩ := outside_two hr i j
  apply hits_list _ _ [v i c,v j b,v k b,v l b]
  · simp [hij,hkl,Ne.symm hki,Ne.symm hkj,Ne.symm hli,Ne.symm hlj]
  · simp
  · intro z hz
    simp at hz
    rcases hz with h | h | h | h <;> subst z <;>
      simp [hb,hc,Ne.symm hc,Ne.symm hcb,sep,dist_v,hij,Ne.symm hij,Ne.symm hki,Ne.symm hkj,Ne.symm hli,Ne.symm hlj]

private theorem hits_all {r : Nat} (hr : 4 ≤ r) (i j : Fin r) (a b : Fin 3)
    (hxy : v i a ≠ v j b) : 4 ≤ hits (G r) (S r) (v i a) (v j b) := by
  by_cases hij : i = j
  · subst j
    have hab : a ≠ b := by simpa using hxy
    by_cases h0 : a = 0
    · subst a
      rw [hits_symm]
      exact hits_same_row hr i b 0 (Ne.symm hab) (Ne.symm hab)
    · exact hits_same_row hr i a b hab h0
  · by_cases hab : a = b
    · subst b; exact hits_same_col i j hij a
    · by_cases h0 : a = 0
      · subst a; exact hits_zero_positive hr i j hij b (Ne.symm hab)
      · by_cases h1 : b = 0
        · subst b
          rw [hits_symm]
          exact hits_zero_positive hr j i (Ne.symm hij) a h0
        · exact hits_diff_positive hr i j hij a b hab h0 h1

theorem basis_generator {r : Nat} (hr : 4 ≤ r) : Generator (G r) 4 (S r) := by
  intro x y hxy
  have h' : v (row x) (col x) ≠ v (row y) (col y) := by simpa only [v_row_col] using hxy
  simpa only [v_row_col] using hits_all hr (row x) (row y) (col x) (col y) h'

private theorem basis_list_nodup {r : Nat} (l : List (Fin r)) (hd : l.Nodup) :
    (l.flatMap fun i => [v i 1,v i 2]).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := List.nodup_cons.mp hd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨by simp, ih h.2, ?_⟩
    intro x hx y hy he
    obtain ⟨j,hj,hy⟩ := List.mem_flatMap.mp hy
    simp at hx hy
    rcases hx with e | e <;> rcases hy with e' | e' <;> rw [e,e'] at he <;>
      simp at he <;> exact h.1 (he.symm ▸ hj)

private theorem basis_list_length {r : Nat} (l : List (Fin r)) :
    (l.flatMap fun i => [v i 1,v i 2]).length = 2*l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]; omega

theorem basis_size (r : Nat) : size (S r) = 2*r := by
  let L := (List.finRange r).flatMap fun i => [v i 1,v i 2]
  have he : S r = (fun z => L.contains z) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    rw [S, decide_eq_true_eq, List.contains_iff_mem, List.mem_flatMap]
    constructor
    · intro h
      have hc : col z = 1 ∨ col z = 2 := by
        have hv := (col z).isLt
        have h0 : (col z).val ≠ 0 := fun h' => h (Fin.ext h')
        by_cases h1 : (col z).val = 1
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Fin.ext (by omega))
      refine ⟨row z, List.mem_finRange _, ?_⟩
      rcases hc with h | h
      · apply List.mem_cons.mpr; left; rw [← h]; exact (v_row_col z).symm
      · apply List.mem_cons.mpr; right; apply List.mem_cons.mpr; left; rw [← h]; exact (v_row_col z).symm
    · rintro ⟨i,_,hz⟩
      simp at hz
      rcases hz with h | h <;> subst z <;> simp
  rw [he, size_contains L (basis_list_nodup _ (List.nodup_finRange r))]
  exact (basis_list_length _).trans (by simp)

private theorem row_B {r : Nat} (i : Fin r) (z : Fin (3*r)) :
    B (G r) (v i 0) z = decide (row z = i) := by
  have h := adj_v i (row z) 0 (col z)
  rw [v_row_col] at h
  rw [B, h]
  simp [eq_comm]

private theorem row_B_size {r : Nat} (i : Fin r) : size (B (G r) (v i 0)) = 3 := by
  let L : List (Fin (3*r)) := [v i 0,v i 1,v i 2]
  have hd : L.Nodup := by simp [L]
  have he : B (G r) (v i 0) = (fun z => L.contains z) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    rw [row_B, decide_eq_true_eq, List.contains_iff_mem]
    constructor
    · intro h
      have hc := (col z).isLt
      have hc' : col z = 0 ∨ col z = 1 ∨ col z = 2 := by
        by_cases h0 : (col z).val = 0
        · exact Or.inl (Fin.ext h0)
        · by_cases h1 : (col z).val = 1
          · exact Or.inr (Or.inl (Fin.ext h1))
          · exact Or.inr (Or.inr (Fin.ext (by omega)))
      rcases hc' with h' | h' | h'
      · apply List.mem_cons.mpr; left; rw [← h, ← h']; exact (v_row_col z).symm
      · apply List.mem_cons.mpr; right; apply List.mem_cons.mpr; left; rw [← h, ← h']; exact (v_row_col z).symm
      · apply List.mem_cons.mpr; right; apply List.mem_cons.mpr; right; apply List.mem_cons.mpr; left;
        rw [← h, ← h']; exact (v_row_col z).symm
    · intro hz
      simp [L] at hz
      rcases hz with hz | hz | hz <;> rw [hz] <;> simp
  simpa [L, he] using size_contains L hd

private theorem B_ge_three {r : Nat} (hr : 4 ≤ r) (x : Fin (3*r)) :
    3 ≤ size (B (G r) x) := by
  by_cases h : col x = 0
  · rw [← v_row_col x, h, row_B_size]
    exact Nat.le_refl _
  · obtain ⟨a,b,c,_,hab,hac,_,hbc,_,_⟩ := four_rows hr
    let L := [v a (col x),v b (col x),v c (col x)]
    have hd : L.Nodup := by simp [L,hab,hac,hbc]
    have he : size (fun z => L.contains z) = 3 := size_contains L hd
    have hsub : size (fun z => L.contains z) ≤ size (B (G r) x) := by
      apply size_mono
      intro z hz
      have hz' : z ∈ L := by simpa using hz
      have hp : ∀ (i : Fin r), B (G r) x (v i (col x)) = true := by
        intro i
        have hh := adj_v (row x) i (col x) (col x)
        rw [v_row_col] at hh
        simp [B, hh, h]
      simp [L] at hz'
      rcases hz' with hz' | hz' | hz' <;> subst z <;> exact hp _
    omega

private theorem all_lift {n : Nat} :
    liftSet (fun _ : Fin n => true) = (fun _ => true) := by
  funext x
  exact Fin.lastCases (by simp) (fun i => by simp) x

private theorem join_gen {r : Nat} (hr : 4 ≤ r) :
    Generator (G r).joinVertex 4 (fun _ => true) := by
  rw [← all_lift]
  apply join_of_repair (generator_mono (basis_generator hr) (fun _ _ => rfl))
  intro x
  change 4 ≤ size (B (G r) x) + 1
  have := B_ge_three hr x
  omega

private theorem row_sep_count {r : Nat} (i : Fin r) :
    size (sep (G r).joinVertex (Fin.last (3*r)) (v i 0).castSucc) = 4 := by
  have h := hits_join_last (G r) (fun _ => true) (v i 0)
  rw [all_lift] at h
  change size (sep (G r).joinVertex (Fin.last (3*r)) (v i 0).castSucc) =
    size (B (G r) (v i 0)) + 1 at h
  rw [row_B_size] at h
  exact h

private theorem row_sep_old {r : Nat} (i : Fin r) (c : Fin 3) :
    sep (G r).joinVertex (Fin.last (3*r)) (v i 0).castSucc (v i c).castSucc = true := by
  rw [sep_join_last, row_B]
  simp

private theorem row_sep_last {r : Nat} (i : Fin r) :
    sep (G r).joinVertex (Fin.last (3*r)) (v i 0).castSucc (Fin.last (3*r)) = true := by
  have h : (v i 0).castSucc ≠ Fin.last (3*r) := by
    intro e
    have he := congrArg Fin.val e
    simp at he
    omega
  simp [sep, dist, Graph.joinVertex, h, (v i 0).isLt]

private theorem join_all_mandatory {r : Nat} (hr : 4 ≤ r) (C : Fin (3*r+1) → Bool)
    (hg : Generator (G r).joinVertex 4 C) (z : Fin (3*r+1)) : C z = true := by
  have hlast (i : Fin r) : Fin.last (3*r) ≠ (v i 0).castSucc := by
    intro e
    have he := congrArg Fin.val e
    simp at he
    have := (v i 0).isLt
    omega
  refine Fin.lastCases ?_ (fun x => ?_) z
  · let i : Fin r := ⟨0, by omega⟩
    exact mandatory hg (hlast i) (row_sep_count i) (row_sep_last i)
  · rw [← v_row_col x]
    exact mandatory hg (hlast (row x)) (row_sep_count (row x)) (row_sep_old (row x) (col x))

theorem join_dimension {r : Nat} (hr : 4 ≤ r) : IsDimension (G r).joinVertex 4 (3*r+1) := by
  refine ⟨⟨fun _ => true, join_gen hr, by simp [size]⟩, ?_⟩
  intro C hc
  have he := (List.countP_eq_length (l := List.finRange (3*r+1)) (p := C)).mpr
    (fun z _ => join_all_mandatory hr C hc z)
  simpa [size] using Nat.le_of_eq he.symm

end Large

/-- Existence of the minimum dimension whenever there is a generator. -/
theorem exists_dimension {n k : Nat} {G : Graph n} (h : ∃ S, Generator G k S) :
    ∃ d, IsDimension G k d := by
  classical
  obtain ⟨S,hS⟩ := h
  generalize hm : size S = m
  induction m using Nat.strongRecOn generalizing S with
  | ind m ih =>
    by_cases he : ∃ R, Generator G k R ∧ size R < m
    · obtain ⟨R,hR,hlt⟩ := he
      exact ih (size R) hlt R hR rfl
    · refine ⟨m, ⟨⟨S,hS,hm⟩, ?_⟩⟩
      intro R hR
      by_cases h : m ≤ size R
      · exact h
      · exact False.elim (he ⟨R,hR,by omega⟩)

namespace Large

theorem original_dimension {r : Nat} (hr : 4 ≤ r) : IsDimension (G r) 4 (2*r) := by
  obtain ⟨d,hd⟩ := exists_dimension ⟨S r,basis_generator hr⟩
  have hle := hd.2 (S r) (basis_generator hr)
  rw [basis_size] at hle
  have hbound := dimension_four hd (join_dimension hr)
  have he : d = 2*r := by omega
  simpa [he] using hd

end Large

/-- E₄(s) as an attained maximum, expressed without analytic suprema. -/
def ExactExcess (s E : Nat) : Prop :=
  (∀ (n d e : Nat) (G : Graph n), 0 < n → IsDimension G 4 d →
    IsDimension G.joinVertex 4 e → d ≤ s → e ≤ d+E) ∧
  ∃ (n d e : Nat) (G : Graph n), 0 < n ∧ IsDimension G 4 d ∧
    IsDimension G.joinVertex 4 e ∧ d ≤ s ∧ e = d+E

theorem exact_excess_large (s : Nat) (hs : 8 ≤ s) :
    ExactExcess s (1+s/2) := by
  constructor
  · intro n d e G _ hG hJ hd
    have h := dimension_four hG hJ
    omega
  · let r := s/2
    have hr : 4 ≤ r := by dsimp [r]; omega
    exact ⟨3*r,2*r,3*r+1,Large.G r,by omega,Large.original_dimension hr,
      Large.join_dimension hr,by dsimp [r]; omega,by dsimp [r]; omega⟩

theorem no_small_basis (s : Nat) (hs : s < 5) :
    ¬ ∃ (n d e : Nat) (G : Graph n), 0 < n ∧ IsDimension G 4 d ∧
      IsDimension G.joinVertex 4 e ∧ d ≤ s := by
  intro h
  obtain ⟨n,d,e,G,hn,hG,hJ,hd⟩ := h
  obtain ⟨S,hS,hsize⟩ := hG.1
  obtain ⟨C,hC,_⟩ := hJ.1
  let x : Fin n := ⟨0, hn⟩
  have hB := B_large ⟨C,hC⟩ x
  have hsizeB := size_le_order (B G x)
  have hbase := generator_size_ge (by omega) hS
  have hsN := size_le_order S
  have hstrict := generator_size_strict (by omega) (by decide) hS
  omega

#print axioms Large.original_dimension
#print axioms Large.join_dimension
#print axioms exact_excess_large
#print axioms no_small_basis

end SingleVertexJoin
