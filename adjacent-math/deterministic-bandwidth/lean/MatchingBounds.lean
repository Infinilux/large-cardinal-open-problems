import Std

namespace DeterministicBandwidth

/-- A path of exactly n directed edges, oriented from its specified start. -/
inductive Reach {V : Type u} (E : V → V → Prop) (p : V) : Nat → V → Prop where
  | zero : Reach E p 0 p
  | succ {n x y} : Reach E p n x → E x y → Reach E p (n+1) y

variable {V : Type u} {E : V → V → Prop}

theorem Reach.append {p q r : V} {i j : Nat} (h : Reach E p i q) (g : Reach E q j r) :
    Reach E p (i+j) r := by
  induction g with
  | zero => simpa using h
  | succ _ hE ih =>
    rw [Nat.add_succ]
    exact .succ ih hE

theorem reach_one {p q : V} : Reach E p 1 q ↔ E p q := by
  constructor
  · intro h
    cases h with
    | succ h hE =>
      cases h
      exact hE
  · exact Reach.succ .zero

/-- The reachable directed graph underlying a trim partial DFA for a finite
    language of positive maximum accepted-word length D. The theorem only
    needs the displayed graph properties; it does not assume determinism. -/
structure DepthGraph (V : Type u) where
  vertices : List V
  nodup : vertices.Nodup
  complete : ∀ q, q ∈ vertices
  adj : V → V → Prop
  start : V
  D : Nat
  positive : 0 < D
  attainable : ∃ q, Reach adj start D q
  reachable : ∀ q, ∃ i, Reach adj start i q
  bounded : ∀ {i q}, Reach adj start i q → i ≤ D

variable (G : DepthGraph V)

noncomputable def layer (p : V) (i : Nat) : List V := by
  classical
  exact G.vertices.filter (fun q => decide (Reach G.adj p i q))

theorem mem_layer {p q : V} {i : Nat} :
    q ∈ layer G p i ↔ Reach G.adj p i q := by
  classical
  simp [layer,List.mem_filter,G.complete]

theorem layer_nodup (p : V) (i : Nat) : (layer G p i).Nodup := by
  classical
  unfold layer
  exact G.nodup.sublist List.filter_sublist

noncomputable def r (p : V) (i : Nat) : Nat := (layer G p i).length
noncomputable def h (i : Nat) : Nat := r G G.start i

def listMax : List Nat → Nat
  | [] => 0
  | x::l => max x (listMax l)

theorem le_listMax_of_mem {n : Nat} {l : List Nat} (hn : n ∈ l) : n ≤ listMax l := by
  induction l with
  | nil => cases hn
  | cons a t ih =>
    rcases List.mem_cons.mp hn with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem listMax_le {s : List Nat} {n : Nat} (h : ∀ a ∈ s, a ≤ n) : listMax s ≤ n := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons a r ih => exact Nat.max_le.mpr ⟨h a (by simp),ih (fun x hx => h x (by simp [hx]))⟩

noncomputable def U : Nat :=
  listMax ((List.range G.D).map (fun j => h G j + h G (j+1) - 1))

noncomputable def d : Nat := listMax (G.vertices.map (fun p => r G p 1))

theorem h_pair_le {j : Nat} (hj : j < G.D) : h G j + h G (j+1) ≤ U G + 1 := by
  have H : h G j + h G (j+1) - 1 ≤ U G := le_listMax_of_mem
    (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  omega

theorem out_le_d (p : V) : r G p 1 ≤ d G :=
  le_listMax_of_mem (List.mem_map.mpr ⟨p,G.complete p,rfl⟩)

theorem shift_layer {i j : Nat} {p : V} (hp : Reach G.adj G.start i p) :
    r G p j ≤ h G (i+j) :=
  (layer_nodup G p j).length_le_of_subset (fun _ hq =>
    (mem_layer G).mpr (hp.append ((mem_layer G).mp hq)))

theorem beyond_D {i j : Nat} {p : V} (hp : Reach G.adj G.start i p) (hd : G.D < i+j) :
    r G p j = 0 := by
  have he : layer G p j = [] := by
    cases hl : layer G p j with
    | nil => rfl
    | cons q qs =>
      have hq : q ∈ layer G p j := by simp [hl]
      exact False.elim (Nat.not_le_of_lt hd (G.bounded (hp.append ((mem_layer G).mp hq))))
  exact congrArg List.length he

theorem local_pair {i : Nat} {p : V} (hp : Reach G.adj G.start i p) (j : Nat) :
    r G p j + r G p (j+1) ≤ U G+1 := by
  by_cases h₁ : i+j < G.D
  · have h₂ := shift_layer G (j := j) hp
    have h₃ := shift_layer G (j := j+1) hp
    have h₄ := h_pair_le G h₁
    rw [Nat.add_succ] at h₃
    change r G p (j+1) ≤ h G (i+j+1) at h₃
    omega
  · have h₂ := beyond_D G (j := j+1) hp (by omega)
    by_cases h₃ : i+j = G.D
    · have h₄ := shift_layer G (j := j) hp
      rw [h₃] at h₄
      have h₅ := h_pair_le G (j := G.D-1) (by have := G.positive; omega)
      rw [show G.D-1+1 = G.D by have := G.positive; omega] at h₅
      omega
    · have h₄ := beyond_D G (j := j) hp (by omega)
      omega

theorem d_le_U : d G ≤ U G := by
  apply listMax_le
  intro n hn
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hn
  obtain ⟨i,hi⟩ := G.reachable p
  by_cases hdepth : i < G.D
  · have h1 := shift_layer G (j := 1) hi
    have h2 := h_pair_le G hdepth
    have h3 : 0 < h G i := List.length_pos_of_mem ((mem_layer G).mpr hi)
    omega
  · rw [beyond_D G (j := 1) hi (by omega)]
    exact Nat.zero_le _

theorem d_pos : 0 < d G := by
  have aux {j : Nat} {q : V} (hq : Reach G.adj G.start j q) (hj : 0 < j) : 0 < d G := by
    cases hq with
    | zero => omega
    | succ hp he =>
      exact Nat.lt_of_lt_of_le (List.length_pos_of_mem ((mem_layer G).mpr
        (reach_one.mpr he))) (out_le_d G _)
  obtain ⟨q,hq⟩ := G.attainable
  exact aux hq G.positive

theorem no_loop (p : V) : ¬ G.adj p p := by
  intro he
  obtain ⟨i,hi⟩ := G.reachable p
  have hs (j : Nat) : Reach G.adj p j p := by
    induction j with
    | zero => exact .zero
    | succ j ih => exact .succ ih he
  have h' := G.bounded (hi.append (hs (G.D+1)))
  omega

/-- Count the actual directed ball, omitting its centre. This is precisely
    the numerator `|B_l(p)| - 1`. -/
noncomputable def ballMinus (p : V) (l : Nat) : List V := by
  classical
  exact G.vertices.filter (fun q => decide
    (q ≠ p ∧ ∃ j, 0 < j ∧ j ≤ l ∧ Reach G.adj p j q))

theorem ballMinus_mem {p q : V} {l : Nat} :
    q ∈ ballMinus G p l ↔ q ≠ p ∧ ∃ j, 0 < j ∧ j ≤ l ∧ Reach G.adj p j q := by
  classical
  simp [ballMinus,List.mem_filter,G.complete]

noncomputable def ballMass (p : V) (l : Nat) : Nat := (ballMinus G p l).length

private noncomputable def atomLayers (p : V) : Nat → List V
  | 0 => []
  | l+1 => atomLayers p l ++ layer G p (l+1)

private noncomputable def layerTotal (p : V) : Nat → Nat
  | 0 => 0
  | l+1 => layerTotal p l + r G p (l+1)

private theorem atom_layers_length (p : V) (l : Nat) :
    (atomLayers G p l).length = layerTotal G p l := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [atomLayers,layerTotal,List.length_append,ih,r]

private theorem atom_layer_mem {p q : V} {l j : Nat} (hj : 0 < j) (hl : j ≤ l)
    (hp : Reach G.adj p j q) : q ∈ atomLayers G p l := by
  induction l with
  | zero => omega
  | succ l ih =>
    apply List.mem_append.mpr
    by_cases h : j = l+1
    · right
      exact (mem_layer G).mpr (h ▸ hp)
    · left
      exact ih (by omega)

theorem ball_mass_le_total (p : V) (l : Nat) : ballMass G p l ≤ layerTotal G p l := by
  rw [← atom_layers_length G p l]
  apply List.Nodup.length_le_of_subset
  · classical
    unfold ballMinus
    exact G.nodup.sublist List.filter_sublist
  · intro q hq
    obtain ⟨_,j,hj,hl,hp⟩ := (ballMinus_mem G).mp hq
    exact atom_layer_mem G hj hl hp

/-- An integer b bounds all residual-ball quotients after taking ceilings
    iff the actual ball numerators are bounded by l*b for each l>0. -/
def BallBound (b : Nat) : Prop :=
  ∀ p l, 0 < l → ballMass G p l ≤ l*b

noncomputable def W : Nat := max (d G) ((U G+2)/2)

private theorem total_bound (p : V) (l : Nat) :
    layerTotal G p l ≤ l * W G := by
  obtain ⟨i,hi⟩ := G.reachable p
  have hW1 : d G ≤ W G := Nat.le_max_left _ _
  have hW2 : U G+1 ≤ 2*W G := by
    have h : (U G+2)/2 ≤ W G := Nat.le_max_right (d G) ((U G+2)/2)
    omega
  induction l using Nat.strongRecOn with
  | ind l ih =>
    cases l with
    | zero => simp [layerTotal]
    | succ l =>
      cases l with
      | zero =>
        have h := out_le_d G p
        change 0 + r G p 1 ≤ 1 * W G
        omega
      | succ l =>
        have h1 := ih l (by omega)
        have h2 := local_pair G hi (l+1)
        change r G p (l+1) + r G p (l+2) ≤ U G+1 at h2
        change layerTotal G p l + r G p (l+1) + r G p (l+2) ≤
          ((l+1)+1)*W G
        simp only [Nat.add_mul,Nat.one_mul]
        omega

theorem W_ball_bound : BallBound G (W G) := by
  intro p l _
  exact Nat.le_trans (ball_mass_le_total G p l) (total_bound G p l)

theorem d_le_ball_bound {b : Nat} (hb : BallBound G b) : d G ≤ b := by
  apply listMax_le
  intro n hn
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hn
  have h1 : r G p 1 ≤ ballMass G p 1 := by
    apply (layer_nodup G p 1).length_le_of_subset
    intro q hq
    have hh := (mem_layer G).mp hq
    have he := reach_one.mp hh
    have hneq : q ≠ p := fun h => no_loop G p (h ▸ he)
    exact (ballMinus_mem G).mpr ⟨hneq,1,by decide,by decide,hh⟩
  exact Nat.le_trans h1 (by simpa using hb p 1 (by decide))

private theorem least_nat {P : Nat → Prop} (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → a ≤ b := by
  classical
  obtain ⟨a,ha⟩ := h
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h' : ∃ b, P b ∧ b < a
    · obtain ⟨b,hb,hL⟩ := h'
      exact ih b hL hb
    · exact ⟨a,ha,fun b hb => by
        apply Classical.byContradiction
        intro hn
        exact h' ⟨b,hb,by omega⟩⟩

theorem ball_minimum : ∃ a, BallBound G a ∧ ∀ b, BallBound G b → a ≤ b :=
  least_nat ⟨W G,W_ball_bound G⟩

noncomputable def B : Nat := Classical.choose (ball_minimum G)

theorem B_bound : BallBound G (B G) := (Classical.choose_spec (ball_minimum G)).1
theorem B_minimal {b : Nat} (h : BallBound G b) : B G ≤ b :=
  (Classical.choose_spec (ball_minimum G)).2 b h

theorem d_le_B : d G ≤ B G := d_le_ball_bound G (B_bound G)
theorem B_le_W : B G ≤ W G := B_minimal G (W_ball_bound G)
theorem W_le_U : W G ≤ U G := by
  have h1 := Nat.lt_of_lt_of_le (d_pos G) (d_le_U G)
  exact Nat.max_le.mpr ⟨d_le_U G,by omega⟩
theorem B_le_U : B G ≤ U G := Nat.le_trans (B_le_W G) (W_le_U G)

private theorem length_le_one_of_eq {l : List V} (h : ∀ x ∈ l, ∀ y ∈ l, x = y)
    (hn : l.Nodup) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons x r =>
    cases r with
    | nil => simp
    | cons y r =>
      have he := h x (by simp) y (by simp)
      exact False.elim ((List.nodup_cons.mp hn).1 (by simp [he]))

private theorem eq_of_length_le_one {l : List V} (hl : l.length ≤ 1)
    {x y : V} (hx : x ∈ l) (hy : y ∈ l) : x = y := by
  cases l with
  | nil => cases hx
  | cons a r =>
    have hr : r.length = 0 := by simp only [List.length_cons] at hl; omega
    have he := List.length_eq_zero_iff.mp hr
    subst r
    simp at hx hy
    exact hx.trans hy.symm

private theorem shallow_if_d_le_one (hd : d G ≤ 1) (n : Nat) : h G n ≤ 1 := by
  have hu (n : Nat) :
      ∀ x y, Reach G.adj G.start n x → Reach G.adj G.start n y → x = y := by
    induction n with
    | zero =>
      intro x y hx hy
      cases hx
      cases hy
      rfl
    | succ n ih =>
      intro x y hx hy
      cases hx with
      | succ hx' hxE =>
        cases hy with
        | succ hy' hyE =>
          have he := ih _ _ hx' hy'
          rw [← he] at hyE
          have h1 : x ∈ layer G _ 1 := (mem_layer G).mpr (reach_one.mpr hxE)
          have h2 : y ∈ layer G _ 1 := (mem_layer G).mpr (reach_one.mpr hyE)
          exact eq_of_length_le_one (Nat.le_trans (out_le_d G _) hd) h1 h2
  exact length_le_one_of_eq
    (fun a ha b hb => hu n a b ((mem_layer G).mp ha) ((mem_layer G).mp hb))
    (layer_nodup G _ _)

theorem U_le_one_if_d_le_one (hd : d G ≤ 1) : U G ≤ 1 := by
  apply listMax_le
  intro v hv
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  have h1 := shallow_if_d_le_one G hd j
  have h2 := shallow_if_d_le_one G hd (j+1)
  omega

/-- Exact matching criterion for the true depth and directed-ball bounds. -/
theorem matching_iff : U G = B G ↔ U G = d G := by
  have h0 := d_pos G
  have hd := d_le_U G
  have hW := B_le_W G
  constructor
  · intro h
    by_cases hu : 3 ≤ U G
    · unfold W at hW
      rw [← h] at hW
      have hw : (U G+2)/2 < U G := by omega
      by_cases hc : d G ≤ (U G+2)/2
      · rw [Nat.max_eq_right hc] at hW
        omega
      · rw [Nat.max_eq_left (by omega)] at hW
        omega
    · by_cases h1 : U G = 1
      · omega
      · by_cases h2 : 2 ≤ d G
        · omega
        · have h3 := U_le_one_if_d_le_one G (by omega)
          omega
  · intro h
    have hl := d_le_B G
    have hh := B_le_U G
    omega

noncomputable def ballCeiling (p : V) (l : Nat) : Nat := (ballMass G p l+l-1)/l

theorem ball_ceiling_le_iff (p : V) {l b : Nat} (hpos : 0 < l) :
    ballCeiling G p l ≤ b ↔ ballMass G p l ≤ l*b := by
  unfold ballCeiling
  rw [Nat.div_le_iff_le_mul hpos,Nat.mul_comm b l]
  omega

theorem B_largest (p : V) {l : Nat} (hl : 0 < l) :
    ballCeiling G p l ≤ B G :=
  (ball_ceiling_le_iff G p hl).mpr (B_bound G p l hl)

theorem B_attained : ∃ p l, 0 < l ∧ ballCeiling G p l = B G := by
  classical
  apply Classical.byContradiction
  intro h
  have hb : BallBound G (B G-1) := by
    intro p l hl
    apply (ball_ceiling_le_iff G p hl).mp
    have hb := B_largest G p hl
    have hn : ballCeiling G p l ≠ B G := fun hh => h ⟨p,l,hl,hh⟩
    omega
  have hm := B_minimal G hb
  have hpos := Nat.lt_of_lt_of_le (d_pos G) (d_le_B G)
  omega

#print axioms matching_iff
#print axioms B_attained

end DeterministicBandwidth
