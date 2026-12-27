import ConnectedUpper

namespace LiminalBurning

def PathAdj {n : Nat} (u v : Fin n) : Prop :=
  u.val+1 = v.val ∨ v.val+1 = u.val

def path (n : Nat) : Graph (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange n,List.mem_finRange,PathAdj⟩

private theorem reach_trans {G : Graph V} {p q r : V} (hp : Reach G p q) (hr : Reach G q r) :
    Reach G p r := by
  induction hr with
  | refl => exact hp
  | step _ he ih => exact .step ih he

private theorem path_ascending {n : Nat} (u v : Fin n) (h : u.val ≤ v.val) : Reach (path n) u v := by
  generalize he : v.val-u.val = a
  induction a generalizing v with
  | zero =>
    have h' : u = v := Fin.ext (by omega)
    subst v
    exact .refl
  | succ a ih =>
    have hv := v.isLt
    let x : Fin n := ⟨v.val-1,by omega⟩
    have hX : x.val = v.val-1 := rfl
    have hR := ih x (by omega) (by omega)
    have hA : PathAdj x v := Or.inl (by omega)
    exact .step hR hA

private theorem path_reach_rev {n : Nat} {u v : Fin n} (h : Reach (path n) u v) :
    Reach (path n) v u := by
  induction h with
  | refl => exact .refl
  | @step a b _ he ih =>
    have hE : PathAdj a b := he
    have hA : PathAdj b a := hE.elim Or.inr Or.inl
    exact reach_trans (.step .refl hA) ih

theorem path_connected (n : Nat) : Connected (path n) := by
  intro u v
  by_cases h : u.val ≤ v.val
  · exact path_ascending u v h
  · exact path_reach_rev (path_ascending v u (by omega))

/-- The combined burned-or-revealed territory is exactly an initial
    prefix of the path. Burned and revealed sets individually may have gaps. -/
def PathPrefix {n : Nat} (s : Board (Fin n)) (p : Nat) : Prop :=
  p ≤ n ∧ ∀ x, Known s x ↔ x.val < p

theorem propagate_prefix {n p : Nat} {s : Board (Fin n)} (hp : PathPrefix s p) :
    ∃ q, PathPrefix (propagate (path n) s) q ∧ q ≤ p+1 := by
  classical
  have hU (x : Fin n) : Known (propagate (path n) s) x → x.val < p+1 := by
    rintro ((hb|⟨y,hy,he⟩)|hr)
    · have H := (hp.2 x).mp (Or.inl hb)
      omega
    · have H := (hp.2 y).mp (Or.inl hy)
      have hE : PathAdj y x := he
      unfold PathAdj at hE
      omega
    · have H := (hp.2 x).mp (Or.inr hr)
      omega
  by_cases hh : ∃ x, Known (propagate (path n) s) x ∧ p ≤ x.val
  · obtain ⟨x,hx,hxp⟩ := hh
    have hx' := hU x hx
    have hN := x.isLt
    refine ⟨p+1,⟨by omega,?_⟩,by omega⟩
    intro y
    refine ⟨hU y,?_⟩
    intro hy
    by_cases h : y.val < p
    · exact know_propagate _ _ _ ((hp.2 y).mpr h)
    · have he : y = x := Fin.ext (by omega)
      rw [he]
      exact hx
  · refine ⟨p,⟨hp.1,?_⟩,by omega⟩
    intro x
    refine ⟨fun h => by
      apply Classical.byContradiction
      intro hn
      exact hh ⟨x,h,by omega⟩, fun h => know_propagate _ _ _ ((hp.2 x).mpr h)⟩

def interval {n : Nat} (p c : Nat) (h : p+c ≤ n) : List (Fin n) :=
  List.ofFn (fun i : Fin c => ⟨p+i.val,by have := i.isLt; omega⟩)

theorem interval_length {n p c : Nat} (h : p+c ≤ n) :
    (interval p c h).length = c := List.length_ofFn

theorem interval_mem {n p c : Nat} (h : p+c ≤ n) (x : Fin n) :
    x ∈ interval p c h ↔ p ≤ x.val ∧ x.val < p+c := by
  unfold interval
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i,hi⟩
    have hv : p+i.val = x.val := congrArg Fin.val hi
    have hi' := i.isLt
    omega
  · rintro ⟨hl,hu⟩
    refine ⟨⟨x.val-p,by omega⟩,Fin.ext ?_⟩
    change p+(x.val-p) = x.val
    omega

theorem interval_nodup {n p c : Nat} (h : p+c ≤ n) : (interval p c h).Nodup := by
  unfold interval
  rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
  intro i j _ _ hij he
  simp only [List.getElem_ofFn] at he
  have hv : p+i = p+j := congrArg Fin.val he
  omega

private theorem prefix_fresh_count {n p : Nat} {s : Board (Fin n)} (h : PathPrefix s p) :
    freshCount (path n) s = n-p := by
  let l := interval p (n-p) (show p+(n-p) ≤ n by have := h.1; omega)
  have hE (x : Fin n) : x ∈ freshList (path n) s ↔ x ∈ l := by
    rw [fresh_mem,h.2]
    change (¬ x.val < p) ↔ x ∈ interval _ _ _
    rw [interval_mem]
    have hN := x.isLt
    have hp := h.1
    omega
  have hN : l.Nodup := interval_nodup _
  have hL : l.length = n-p := interval_length _
  have h1 := (fresh_nodup (path n) s).length_le_of_subset (fun x hx => (hE x).mp hx)
  have h2 := hN.length_le_of_subset (fun x hx => (hE x).mpr hx)
  exact (Nat.le_antisymm h1 h2).trans hL

/-- The Saboteur's actual leftmost-available menu strategy. -/
theorem leftmost_menu {n p k : Nat} {s : Board (Fin n)} (h : PathPrefix s p) :
    ∃ m, LegalMenu (path n) k s m ∧ PathPrefix (reveal s m) (p+min k (n-p)) := by
  let c := min k (n-p)
  have hc : c ≤ n-p := Nat.min_le_right _ _
  have hp := h.1
  have hN : p+c ≤ n := by omega
  let m := interval p c hN
  refine ⟨m,⟨interval_nodup _,?_,?_⟩,⟨hN,?_⟩⟩
  · intro x hx
    have H := (interval_mem hN x).mp hx
    rw [h.2]
    omega
  · rw [prefix_fresh_count h]
    exact interval_length _
  · intro x
    rw [know_reveal,h.2,interval_mem]
    omega

private theorem prefix_no_win {n p k t : Nat} {s : Board (Fin n)} (h : PathPrefix s p)
    (hN : p+(k+1)*t < n) :
    ¬ Achieve (path n) k Full t s := by
  induction t generalizing p s with
  | zero =>
    intro hAll
    have hL : p < n := by omega
    let x : Fin n := ⟨p,hL⟩
    have hK := (h.2 x).mp (Or.inl (hAll x))
    exact Nat.lt_irrefl _ hK
  | succ t ih =>
    intro hw
    obtain ⟨q,hQ,hU⟩ := propagate_prefix h
    obtain ⟨m,hm,hP⟩ := leftmost_menu hQ
    obtain ⟨a,ha,hA⟩ := hw m hm
    have hP' : PathPrefix (next (path n) s m a) (q+min k (n-q)) :=
      ⟨hP.1,fun x => (know_ignite _ _ ha x).trans (hP.2 x)⟩
    have hB : q+min k (n-q)+(k+1)*t < n := by
      have hmK := Nat.min_le_left k (n-q)
      rw [Nat.mul_succ] at hN
      omega
    exact ih hP' hB hA

/-- Sharp first-order lower bound, including the first round's missing
    propagation term. The adversary only chooses legal full menus. -/
theorem path_lower {n k t : Nat} (hn : 0 < n) (h : Win (path n) k t) :
    n+1 ≤ (k+1)*t := by
  cases t with
  | zero =>
    have h' : Full (initial : Board (Fin n)) := h
    exact False.elim (h' ⟨0,hn⟩)
  | succ t =>
    apply Classical.byContradiction
    intro ht
    have hP : PathPrefix (propagate (path n) initial) 0 :=
      ⟨Nat.zero_le _,fun x => by simp [Known,propagate,initial,Spread]⟩
    obtain ⟨m,hm,hP'⟩ := leftmost_menu (k := k) hP
    obtain ⟨a,ha,hA⟩ := h m hm
    have hP'' : PathPrefix (next (path n) initial m a) (0+min k (n-0)) :=
      ⟨hP'.1,fun x => (know_ignite _ _ ha x).trans (hP'.2 x)⟩
    have hB : 0+min k (n-0)+(k+1)*t < n := by
      have hmK := Nat.min_le_left k n
      rw [Nat.mul_succ] at ht
      omega
    exact prefix_no_win hP'' hB hA

#print axioms path_lower

end LiminalBurning
