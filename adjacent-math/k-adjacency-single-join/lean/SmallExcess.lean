import ExactLarge

/-! Small-excess lower certificates and the analytic exact case E₄(5). -/
namespace SingleVertexJoin
namespace Small

def maskAdj {n : Nat} (rows : Fin n → Nat) (x y : Fin n) : Bool :=
  !(rows x).testBit y.val

def row5 (x : Fin 5) : Nat := ([25,22,14,13,19] : List Nat)[x.val]!
def row6 (x : Fin 7) : Nat := ([39,23,15,76,82,97,120] : List Nat)[x.val]!
def row7 (x : Fin 9) : Nat := ([433,170,284,398,149,291,448,219,365] : List Nat)[x.val]!

def H5 : Graph 5 := ⟨maskAdj row5, by decide, by decide⟩
def H6 : Graph 7 := ⟨maskAdj row6, by decide, by decide⟩
def H7 : Graph 9 := ⟨maskAdj row7, by decide, by decide⟩

def initial {n : Nat} (m : Nat) : Fin n → Bool := fun x => decide (x.val < m)

private theorem basis5 : Generator H5 4 (initial 5) := by unfold Generator; decide
private theorem basis6 : Generator H6 4 (initial 6) := by unfold Generator; decide
private theorem basis7 : Generator H7 4 (initial 7) := by unfold Generator; decide

private theorem full_of_tight_cover {n k : Nat} {G : Graph n}
    (hg : Generator G k (fun _ => true))
    (ht : ∀ z, ∃ x y, x ≠ y ∧ size (sep G x y) = k ∧ sep G x y z = true) :
    IsDimension G k n := by
  refine ⟨⟨fun _ => true,hg,by simp [size]⟩, ?_⟩
  intro C hc
  have hm : ∀ z, C z = true := by
    intro z
    obtain ⟨x,y,hxy,hs,hz⟩ := ht z
    exact mandatory hc hxy hs hz
  have he := (List.countP_eq_length (l := List.finRange n) (p := C)).mpr (fun z _ => hm z)
  simpa [size] using Nat.le_of_eq he.symm

private theorem join5 : IsDimension H5.joinVertex 4 6 := by
  apply full_of_tight_cover
  · unfold Generator; decide
  · intro z
    have h : sep H5.joinVertex 0 1 z = true ∨ sep H5.joinVertex 5 0 z = true := by
      have ha : ∀ z : Fin 6, sep H5.joinVertex 0 1 z = true ∨ sep H5.joinVertex 5 0 z = true := by decide
      exact ha z
    rcases h with h | h
    · exact ⟨0,1,by decide,by decide,h⟩
    · exact ⟨5,0,by decide,by decide,h⟩

private theorem join6 : IsDimension H6.joinVertex 4 8 := by
  apply full_of_tight_cover
  · unfold Generator; decide
  · intro z
    have h : ∀ z : Fin 8, sep H6.joinVertex 0 1 z = true ∨
        sep H6.joinVertex 1 2 z = true ∨ sep H6.joinVertex 7 3 z = true := by decide
    rcases h z with h | h | h
    · exact ⟨0,1,by decide,by decide,h⟩
    · exact ⟨1,2,by decide,by decide,h⟩
    · exact ⟨7,3,by decide,by decide,h⟩

private theorem join7 : IsDimension H7.joinVertex 4 10 := by
  apply full_of_tight_cover
  · unfold Generator; decide
  · intro z
    have h : ∀ z : Fin 10, sep H7.joinVertex 0 6 z = true ∨
        sep H7.joinVertex 3 6 z = true ∨ sep H7.joinVertex 9 6 z = true := by decide
    rcases h z with h | h | h
    · exact ⟨0,6,by decide,by decide,h⟩
    · exact ⟨3,6,by decide,by decide,h⟩
    · exact ⟨9,6,by decide,by decide,h⟩

private theorem basis_forced {n k d : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G k S) (hs : size S = d)
    (ht : ∀ z, S z = true → ∃ x y, x ≠ y ∧ size (sep G x y) = k ∧ sep G x y z = true) :
    IsDimension G k d := by
  refine ⟨⟨S,hg,hs⟩, ?_⟩
  intro C hC
  rw [← hs]
  apply size_mono
  intro z hz
  obtain ⟨x,y,hxy,he,hz'⟩ := ht z hz
  exact mandatory hC hxy he hz'

theorem dimension5 : IsDimension H5 4 5 := by
  apply basis_forced basis5 (by decide)
  intro z _
  have h : ∀ z : Fin 5, sep H5 0 1 z = true ∨ sep H5 0 2 z = true := by decide
  rcases h z with h | h
  · exact ⟨0,1,by decide,by decide,h⟩
  · exact ⟨0,2,by decide,by decide,h⟩

theorem dimension6 : IsDimension H6 4 6 := by
  apply basis_forced basis6 (by decide)
  intro z hz
  have h : ∀ z : Fin 7, initial 6 z = true → sep H6 0 1 z = true ∨ sep H6 1 2 z = true := by decide
  rcases h z hz with h | h
  · exact ⟨0,1,by decide,by decide,h⟩
  · exact ⟨1,2,by decide,by decide,h⟩

theorem dimension7 : IsDimension H7 4 7 := by
  apply basis_forced basis7 (by decide)
  intro z hz
  have h : ∀ z : Fin 9, initial 7 z = true → sep H7 0 6 z = true ∨ sep H7 3 6 z = true := by decide
  rcases h z hz with h | h
  · exact ⟨0,6,by decide,by decide,h⟩
  · exact ⟨3,6,by decide,by decide,h⟩

/-- Exact lower witnesses by mandatory landmarks, without subset enumeration. -/
theorem lower_five : IsDimension H5 4 5 ∧ IsDimension H5.joinVertex 4 6 := ⟨dimension5,join5⟩
theorem lower_six : IsDimension H6 4 6 ∧ IsDimension H6.joinVertex 4 8 := ⟨dimension6,join6⟩
theorem lower_seven : IsDimension H7 4 7 ∧ IsDimension H7.joinVertex 4 10 := ⟨dimension7,join7⟩

private def pairs6 : List (Fin 6 × Fin 6) :=
  (List.finRange 6).flatMap fun i => ((List.finRange 6).filter fun j => decide (i < j)).map fun j => (i,j)

private def vec6 (a b c d e f : Fin 3) (i : Fin 6) : Fin 3 :=
  ([a,b,c,d,e,f] : List (Fin 3))[i.val]!

-- A single landmark has at most one zero distance among six distinct vertices;
-- for every such ternary distance profile, it distinguishes at most eleven pairs.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem finite_profile :
    ∀ a b c d e f : Fin 3,
      (∀ i j : Fin 6, vec6 a b c d e f i = 0 → vec6 a b c d e f j = 0 → i = j) →
      pairs6.countP (fun p => decide (vec6 a b c d e f p.1 ≠ vec6 a b c d e f p.2)) ≤ 11 := by
  decide

private theorem vec6_eta (f : Fin 6 → Fin 3) (i : Fin 6) :
    vec6 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) i = f i := by
  have hv := i.isLt
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 by omega) with h|h|h|h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))
  rcases he with h|h|h|h|h|h <;> subst i <;> rfl

private theorem profile_bound (f : Fin 6 → Fin 3)
    (h : ∀ i j, f i = 0 → f j = 0 → i = j) :
    pairs6.countP (fun p => decide (f p.1 ≠ f p.2)) ≤ 11 := by
  have hvec := finite_profile (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
    (fun i j => by rw [vec6_eta, vec6_eta]; exact h i j)
  simpa only [vec6_eta] using hvec

private theorem sum_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

private theorem sum_indicator {β : Type} (m : List β) (p : β → Bool) :
    (m.map (fun b => if p b = true then 1 else 0)).sum = m.countP p := by
  induction m with
  | nil => simp
  | cons b m ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    rw [ih]
    omega

private theorem sum_count_swap {α β : Type} (l : List α) (m : List β) (p : α → β → Bool) :
    (l.map (fun a => m.countP (p a))).sum =
      (m.map (fun b => l.countP (fun a => p a b))).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.countP_nil]
    induction m with
    | nil => simp
    | cons a m ih => simp [← ih]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    rw [sum_add, ← ih, sum_indicator]
    omega

private theorem sum_lower {α : Type} (l : List α) (f : α → Nat) (k : Nat)
    (h : ∀ a ∈ l, k ≤ f a) : k*l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp only [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons]
    omega

private theorem sum_upper {α : Type} (l : List α) (f : α → Nat) (k : Nat)
    (h : ∀ a ∈ l, f a ≤ k) : (l.map f).sum ≤ k*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp only [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons]
    omega

/-- New counting shortcut for the five-landmark order bound: among six
vertices there are 15 pairs needing four witnesses each, while each
landmark can distinguish at most eleven of them. -/
theorem order_le_five {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 4 S) (hS : size S ≤ 5) : n ≤ 5 := by
  by_cases hn : n ≤ 5
  · exact hn
  have h6 : 6 ≤ n := by omega
  let e : Fin 6 → Fin n := fun i => ⟨i.val, by omega⟩
  let L := (List.finRange n).filter S
  let p := fun (a : Fin 6 × Fin 6) (z : Fin n) => sep G (e a.1) (e a.2) z
  have hl : L.length ≤ 5 := by simpa [L, size, List.countP_eq_length_filter] using hS
  have hlo : 4*pairs6.length ≤ (pairs6.map (fun a => L.countP (p a))).sum := by
    apply sum_lower
    intro a ha
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hi
    have hi' := (List.mem_filter.mp hj).2
    have hij : i < j := by simpa using hi'
    have hab : e a.1 ≠ e a.2 := by
      rw [← he]
      intro h
      have heq : i = j := Fin.ext (congrArg (fun x : Fin n => x.val) h)
      omega
    have h := hg (e a.1) (e a.2) hab
    have hcount : L.countP (p a) = hits G S (e a.1) (e a.2) := by
      simp [L,p,hits,size,List.countP_filter,Bool.and_comm]
    rw [hcount]
    exact h
  have hhi : (L.map (fun z => pairs6.countP (fun a => p a z))).sum ≤ 11*L.length := by
    apply sum_upper
    intro z _
    let f : Fin 6 → Fin 3 := fun i => ⟨dist G (e i) z, Nat.lt_succ_of_le (dist_le_two G (e i) z)⟩
    have hzero (i j : Fin 6) (hi : f i = 0) (hj : f j = 0) : i = j := by
      have hi' : dist G (e i) z = 0 := congrArg Fin.val hi
      have hj' : dist G (e j) z = 0 := congrArg Fin.val hj
      have aux (x : Fin n) (hh : dist G x z = 0) : x = z := by
        by_cases he : x = z
        · exact he
        · cases ha : G.adj x z <;> simp [dist,he,ha] at hh
      exact Fin.ext (congrArg (fun x : Fin n => x.val) ((aux _ hi').trans (aux _ hj').symm))
    have hp : (fun a => p a z) = (fun a => decide (f a.1 ≠ f a.2)) := by
      funext a
      apply Bool.eq_iff_iff.mpr
      simp [p,sep,f,Fin.mk.injEq]
    rw [hp]
    exact profile_bound f hzero
  have hswap := sum_count_swap pairs6 L p
  have hlen : pairs6.length = 15 := by decide
  omega

theorem exact_excess_five : ExactExcess 5 1 := by
  constructor
  · intro n d e G hn hG hJ hd
    obtain ⟨S,hS,hs⟩ := hG.1
    have hn5 := order_le_five hS (by omega)
    have hbase : 5 ≤ d := by
      by_cases hh : d < 5
      · exact False.elim (no_small_basis d hh ⟨n,d,e,G,hn,hG,hJ,Nat.le_refl _⟩)
      · omega
    obtain ⟨C,_,hc⟩ := hJ.1
    have he := size_le_order C
    omega
  · exact ⟨5,5,6,H5,by decide,lower_five.1,lower_five.2,by decide,by decide⟩

#print axioms lower_five
#print axioms lower_six
#print axioms lower_seven
#print axioms exact_excess_five

end Small
end SingleVertexJoin
