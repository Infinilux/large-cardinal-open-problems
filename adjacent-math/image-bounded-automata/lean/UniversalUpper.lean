import Std

namespace FiniteNFAMortality

/-- Finite NFA with an exhaustive duplicate-free state enumeration.
    No restriction on the alphabet or decidability of the transition
    relation is needed for the length bound. -/
structure NFA (State : Type u) (Letter : Type v) where
  step : Letter → State → State → Prop
  states : List State
  nodup : states.Nodup
  complete : ∀ q, q ∈ states

variable {State : Type u} {Letter : Type v}
variable (A : NFA State Letter)

def size : Nat := A.states.length
def Single (q : State) : State → Prop := fun r => r = q
def Img (l : Letter) (s : State → Prop) : State → Prop :=
  fun r => ∃ q, s q ∧ A.step l q r

def Run : List Letter → (State → Prop) → State → Prop
  | [], s => s
  | a::w, s => Run w (Img A a s)

def Empty (s : State → Prop) : Prop := ∀ q, ¬ s q
def Kills (w : List Letter) (s : State → Prop) : Prop := Empty (Run A w s)
def Mortal (w : List Letter) : Prop := Kills A w (fun _ => True)

def AtMost (k : Nat) (s : State → Prop) : Prop :=
  ∃ l : List State, l.length ≤ k ∧ ∀ q, s q ↔ q ∈ l

def ImageBound (k : Nat) : Prop :=
  ∀ w q, AtMost k (Run A w (Single q))

theorem run_append (w v : List Letter) (s : State → Prop) :
    Run A (w++v) s = Run A v (Run A w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih _

theorem run_mono {s t : State → Prop} (h : ∀ q, s q → t q) (w : List Letter) :
    ∀ q, Run A w s q → Run A w t q := by
  induction w generalizing s t with
  | nil => exact h
  | cons b w ih =>
    apply ih
    rintro r ⟨q,hq,hr⟩
    exact ⟨q,h q hq,hr⟩

theorem empty_run (w : List Letter) {s : State → Prop} (h : Empty s) :
    Empty (Run A w s) := by
  induction w generalizing s with
  | nil => exact h
  | cons a w ih =>
    exact ih (fun q ⟨r,hr,_⟩ => h r hr)

theorem kills_append {w : List Letter} {s : State → Prop} (h : Kills A w s) (v : List Letter) :
    Kills A (w++v) s := by
  unfold Kills
  rw [run_append]
  exact empty_run A v h

theorem mortal_kills {w : List Letter} (h : Mortal A w) (s : State → Prop) :
    Kills A w s := by
  intro q hq
  exact h q (run_mono A (fun _ _ => True.intro) w q hq)

/-- A shortest witness exists, by well-founded induction on any witness's
    length; no finiteness or decidability of the alphabet is assumed. -/
private theorem shortest {φ : List Letter → Prop} (h : ∃ w, φ w) :
    ∃ w, φ w ∧ ∀ v, φ v → w.length ≤ v.length := by
  classical
  obtain ⟨w,hw⟩ := h
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    by_cases ht : ∃ v, φ v ∧ v.length < n
    · obtain ⟨v,hv,hL⟩ := ht
      exact ih v.length hL v hv rfl
    · exact ⟨w,hw,fun v hv => by
        apply Classical.byContradiction
        intro hn
        exact ht ⟨v,hv,by omega⟩⟩

private noncomputable def canonical (s : State → Prop) : List State := by
  classical
  exact A.states.filter (fun x => decide (s x))

private theorem mem_canonical (s : State → Prop) (q : State) :
    q ∈ canonical A s ↔ s q := by
  classical
  simp [canonical,List.mem_filter,A.complete]

private theorem canonical_nodup (s : State → Prop) :
    (canonical A s).Nodup := by
  classical
  unfold canonical
  exact A.nodup.sublist List.filter_sublist

private theorem canonical_length {s : State → Prop} {k : Nat} (h : AtMost k s) :
    (canonical A s).length ≤ k := by
  obtain ⟨l,hL,h⟩ := h
  exact Nat.le_trans ((canonical_nodup A s).length_le_of_subset (fun x hq =>
    (h x).mp ((mem_canonical A s x).mp hq))) hL

/-- Padding a nonempty subset with repetitions of one of its own elements
    encodes it as a length-k tuple over the original alphabet of states,
    without adding a dummy symbol. Tuple equality implies subset equality. -/
private noncomputable def padded (k : Nat) (s : State → Prop) (h : ∃ q, s q) : List State :=
  List.replicate (k-(canonical A s).length) (Classical.choose h) ++ canonical A s

private theorem padded_mem {k : Nat} {s : State → Prop} (h : ∃ q, s q) (q : State) :
    q ∈ padded A k s h ↔ s q := by
  unfold padded
  rw [List.mem_append]
  constructor
  · intro H
    cases H with
    | inl H =>
      have e := (List.mem_replicate.mp H).2
      rw [e]; exact Classical.choose_spec h
    | inr H => exact (mem_canonical A s q).mp H
  · intro H
    exact Or.inr ((mem_canonical A s q).mpr H)

private theorem padded_length {k : Nat} {s : State → Prop} (h : ∃ q, s q)
    (hb : AtMost k s) : (padded A k s h).length = k := by
  unfold padded
  rw [List.length_append,List.length_replicate]
  exact Nat.sub_add_cancel (canonical_length A hb)

/-- The list of all ordered tuples of length k from the enumerated state set. -/
def tuples (states : List State) : Nat → List (List State)
  | 0 => [[]]
  | k+1 => states.flatMap (fun q => (tuples states k).map (q::·))

private theorem sum_constant (l : List State) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length*c := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_mul,Nat.one_mul]
    omega

private theorem tuples_length (states : List State) (k : Nat) :
    (tuples states k).length = states.length^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tuples,List.length_flatMap,Nat.pow_succ]
    simp only [List.length_map]
    rw [sum_constant,ih,Nat.mul_comm]

private theorem tuple_in_enum (states : List State) {k : Nat} {w : List State}
    (hL : w.length = k) (hm : ∀ q ∈ w, q ∈ states) : w ∈ tuples states k := by
  induction k generalizing w with
  | zero =>
    rw [List.length_eq_zero_iff.mp hL]
    simp [tuples]
  | succ k ih =>
    cases w with
    | nil => simp at hL
    | cons q r =>
      have hq := hm q (by simp)
      have hr : r ∈ tuples states k := ih (by simpa using hL)
        (fun v hv => hm v (by simp [hv]))
      exact List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨r,hr,rfl⟩⟩

/-- Counting prefixes of a shortest killing continuation: each proper
    prefix is nonempty, and no two proper-prefix subset images coincide
    (otherwise the intervening subword can be removed). -/
private theorem shortest_count {s : State → Prop} {k : Nat} {w : List Letter}
    (_hw : Kills A w s) (hm : ∀ v, Kills A v s → w.length ≤ v.length)
    (hb : ∀ v, AtMost k (Run A v s)) : w.length ≤ (size A)^k := by
  classical
  let res (i : Fin w.length) := Run A (w.take i.val) s
  have hn (i : Fin w.length) : ∃ q, res i q := by
    apply Classical.byContradiction
    intro h
    have hdead : Kills A (w.take i.val) s := fun q hq => h ⟨q,hq⟩
    have hl := hm _ hdead
    have hmin := List.length_take (l := w) (i := i.val)
    have hi := i.isLt
    omega
  let enc (i : Fin w.length) := padded A k (res i) (hn i)
  let prefixCodes := List.ofFn enc
  have hL : prefixCodes.length = w.length := List.length_ofFn
  have hN : prefixCodes.Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj hij he
    have hi' : i < w.length := by simpa only [hL] using hi
    have hj' : j < w.length := by simpa only [hL] using hj
    have he' : enc ⟨i,hi'⟩ = enc ⟨j,hj'⟩ := by
      simpa only [prefixCodes,List.getElem_ofFn] using he
    have heq : Run A (w.take i) s = Run A (w.take j) s := by
      funext q
      apply propext
      change res ⟨i,hi'⟩ q ↔ res ⟨j,hj'⟩ q
      rw [← padded_mem A (hn ⟨i,hi'⟩) q, ← padded_mem A (hn ⟨j,hj'⟩) q]
      change q ∈ enc ⟨i,hi'⟩ ↔ q ∈ enc ⟨j,hj'⟩
      rw [he']
    have hd : Kills A (w.take i ++ w.drop j) s := by
      unfold Kills
      rw [run_append,heq,← run_append,List.take_append_drop]
      exact _hw
    have hn' := hm _ hd
    rw [List.length_append,List.length_take,List.length_drop] at hn'
    omega
  have hSub : prefixCodes ⊆ tuples A.states k := by
    intro l hl
    obtain ⟨i,he⟩ := List.mem_ofFn.mp hl
    rw [← he]
    exact tuple_in_enum _ (padded_length A (hn i) (hb _)) (fun q _ => A.complete q)
  have H := hN.length_le_of_subset hSub
  rw [hL,tuples_length] at H
  exact H

/-- Any image of a singleton in a mortal k-image-bounded NFA can be
    killed by a continuation of length at most N^k. -/
theorem short_continuation {k : Nat} (hb : ImageBound A k)
    (h : ∃ w, Mortal A w) (q : State) (u : List Letter) :
    ∃ v, Kills A v (Run A u (Single q)) ∧ v.length ≤ (size A)^k := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨v,hv,hm⟩ := shortest (φ := fun a => Kills A a (Run A u (Single q)))
    ⟨w,mortal_kills A hw (Run A u (Single q))⟩
  refine ⟨v,hv,shortest_count A hv hm ?_⟩
  intro a
  rw [← run_append]
  exact hb _ q

private theorem state_list_kill {k : Nat} (hb : ImageBound A k) (hm : ∃ w, Mortal A w)
    (l : List State) :
    ∃ w, (∀ q ∈ l, Kills A w (Single q)) ∧ w.length ≤ l.length*(size A)^k := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons q r ih =>
    obtain ⟨u,hU,hLu⟩ := ih
    obtain ⟨v,hV,hLv⟩ := short_continuation A hb hm q u
    refine ⟨u++v,?_ ,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · unfold Kills
        rw [run_append]
        exact hV
      · exact kills_append A (hU p hp) v
    · simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

private theorem run_exists_source (w : List Letter) (s : State → Prop) (q : State) :
    Run A w s q ↔ ∃ p, s p ∧ Run A w (Single p) q := by
  induction w generalizing s q with
  | nil =>
    exact ⟨fun h => ⟨q,h,rfl⟩,fun ⟨p,h,e⟩ => (show q = p from e).symm ▸ h⟩
  | cons a w ih =>
    change Run A w (Img A a s) q ↔ ∃ p, s p ∧ Run A w (Img A a (Single p)) q
    constructor
    · intro h
      obtain ⟨r,⟨p,hp,hr⟩,hq⟩ := (ih (Img A a s) q).mp h
      refine ⟨p,hp,(ih _ q).mpr ⟨r,⟨p,rfl,hr⟩,hq⟩⟩
    · rintro ⟨p,hp,hq⟩
      exact run_mono A (fun r ⟨x,he,hr⟩ => ⟨x,(show x = p from he).symm ▸ hp,hr⟩) w q hq

/-- Universal bound as stated in the source: N^(k+1) moves suffice.
    It applies to every finite mortal k-image-bounded NFA. -/
theorem universal_upper {k : Nat} (hb : ImageBound A k)
    (hm : ∃ w, Mortal A w) :
    ∃ w, Mortal A w ∧ w.length ≤ (size A)^(k+1) := by
  obtain ⟨w,hW,hL⟩ := state_list_kill A hb hm A.states
  refine ⟨w,?_,?_⟩
  · intro q hq
    obtain ⟨p,_,hp⟩ := (run_exists_source A w (fun _ => True) q).mp hq
    exact hW p (A.complete p) q hp
  · rw [Nat.pow_succ,Nat.mul_comm]
    exact hL

theorem shortest_universal_upper {k : Nat} (hb : ImageBound A k)
    (hm : ∃ w, Mortal A w) :
    ∃ w, Mortal A w ∧ w.length ≤ (size A)^(k+1) ∧
      ∀ v, Mortal A v → w.length ≤ v.length := by
  obtain ⟨w,hw,hW⟩ := shortest hm
  obtain ⟨v,hv,hL⟩ := universal_upper A hb hm
  exact ⟨w,hw,Nat.le_trans (hW v hv) hL,hW⟩

#print axioms short_continuation
#print axioms universal_upper
#print axioms shortest_universal_upper

end FiniteNFAMortality
