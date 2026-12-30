import SelectiveHierarchy
import Mathlib.Data.Nat.ModEq

/-! Question 3.21 (Fernández-Bretón–Navarro-Castillo–Soria-Rojas).
All operations are actual ultrafilter pushforwards and Fubini sums.
The proof jointly establishes the rank formula and right cancellation
by well-founded ordinal induction, so no exactness of rank under
addition or cancellation is postulated. -/
open Set Filter Ordinal
namespace SelectiveRank

def treeMap (f : ℕ → ℕ) : Tree → Tree
  | .leaf n => .leaf (f n)
  | .node t => .node (fun n => treeMap f (t n))

theorem height_treeMap (f : ℕ → ℕ) (t : Tree) : height (treeMap f t)=height t := by
  induction t with
  | leaf n => rfl
  | node t ih =>
    simp only [treeMap,height]
    congr 1
    funext n
    rw [ih n]

theorem map_limit (p : UF) (u : ℕ → UF) (f : ℕ → ℕ) :
    (p.bind u).map f = p.bind (fun n => (u n).map f) := by
  apply Ultrafilter.ext
  intro A
  simp only [Ultrafilter.mem_map,mem_limit]

theorem eval_treeMap (p : UF) (f : ℕ → ℕ) (t : Tree) :
    eval p (treeMap f t) = (eval p t).map f := by
  induction t with
  | leaf n => simp [treeMap,eval]
  | node t ih => simp only [treeMap,eval,map_limit,ih]

theorem generated_map {p u : UF} (hu : Generated p u) (f : ℕ → ℕ) :
    Generated p (u.map f) := by
  obtain ⟨t,ht⟩ := hu
  exact ⟨treeMap f t,(eval_treeMap p f t).trans (ht ▸ rfl)⟩

theorem rank_map_le {p u : UF} (hu : Generated p u) (f : ℕ → ℕ) :
    rank p (u.map f) ≤ rank p u := by
  obtain ⟨t,he,ht⟩ := min_tree hu
  have h : rank p (u.map f) ≤ height (treeMap f t) :=
    rank_le_height ((eval_treeMap p f t).trans (he ▸ rfl))
  simpa [height_treeMap,ht] using h

/-- Exact Čech–Stone sum convention in the source. -/
def ufAdd (u v : UF) : UF := u.bind (fun n => v.map (fun m => n+m))

theorem mem_add (u v : UF) (A : Set ℕ) :
    A∈ufAdd u v ↔ {n | {m | n+m∈A}∈v}∈u := by
  rw [ufAdd,mem_limit]
  rfl

theorem add_limit_left (p : UF) (u : ℕ → UF) (v : UF) :
    ufAdd (p.bind u) v = p.bind (fun n => ufAdd (u n) v) := by
  apply Ultrafilter.ext
  intro A
  simp only [mem_add,mem_limit]

theorem pure_add (n : ℕ) (u : UF) : ufAdd (pure n) u = u.map (fun m => n+m) := by
  apply Ultrafilter.ext
  intro A
  rw [mem_add,Ultrafilter.mem_pure,Ultrafilter.mem_map]
  rfl

theorem generated_add {p u v : UF} (hu : Generated p u) (hv : Generated p v) :
    Generated p (ufAdd u v) := by
  obtain ⟨t,rfl⟩ := hu
  induction t with
  | leaf n =>
    rw [eval,pure_add]
    exact generated_map hv _
  | node t ih =>
    rw [eval,add_limit_left]
    exact generated_limit ih

theorem rank_pure_add {p v : UF} (hv : Generated p v) (n : ℕ) :
    rank p (ufAdd (pure n) v)=rank p v := by
  rw [pure_add]
  refine le_antisymm (rank_map_le hv _) ?_
  have g : (v.map (fun m => n+m)).map (fun k => k-n) = v := by
    rw [Ultrafilter.map_map]
    exact (by congr 1; funext x; simp : v.map ((fun k => k-n) ∘ (fun m => n+m)) = v.map id).trans (Ultrafilter.map_id v)
  have h := rank_map_le (generated_map hv (fun m => n+m)) (fun k => k-n)
  rwa [g] at h

/-- No two distinct translations of the same ultrafilter coincide.
The finite residue calculation needs neither selectivity nor rank. -/
theorem pure_add_right_injective (v : UF) {n m : ℕ}
    (eq : ufAdd (pure n) v = ufAdd (pure m) v) : n=m := by
  let N := max n m+1
  have nN : n<N := (le_max_left _ _).trans_lt (Nat.lt_succ_self _)
  have mN : m<N := (le_max_right _ _).trans_lt (Nat.lt_succ_self _)
  have Npos : 0<N := Nat.zero_lt_succ _
  have hR : Set.Iio N ∈ v.map (fun k => k%N) := Ultrafilter.mem_map.mpr
    (Filter.mem_of_superset Filter.univ_mem fun k _ => Nat.mod_lt k Npos)
  obtain ⟨i,_,hi⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_Iio N) hR
  have hV : {k | k%N=i}∈v := by
    have h : ({i}:Set ℕ) ∈ v.map (fun k => k%N) := by rw [hi]; simp
    exact Ultrafilter.mem_map.mp h
  have hres (r : ℕ) : {k | k%N=(r+i)%N} ∈ ufAdd (pure r) v := by
    rw [pure_add,Ultrafilter.mem_map]
    refine Filter.mem_of_superset hV ?_
    intro k hk
    change (r+k)%N = (r+i)%N
    change k%N=i at hk
    rw [Nat.add_mod r k N,hk,Nat.add_mod r i N]
    have hi' : i%N=i := by rw [←hk,Nat.mod_mod]
    rw [hi']
  have hs := Filter.inter_mem (hres n) (eq.symm ▸ hres m)
  obtain ⟨x,hx⟩ := Filter.nonempty_of_mem hs
  have e : n+i ≡ m+i [MOD N] := hx.1.symm.trans hx.2
  have e' : n ≡ m [MOD N] := Nat.ModEq.add_right_cancel' i e
  change n%N = m%N at e'
  rwa [Nat.mod_eq_of_lt nN,Nat.mod_eq_of_lt mN] at e'

theorem lower_generator_injective {p u : UF} (hp : Selective p) {f : ℕ → UF}
    (he : p.bind f=u) (hr : ∀ n, rank p (f n)<rank p u) :
    LargeInj p f := by
  rcases dichotomy hp f with h|⟨w,hw⟩
  · exact h
  · have hew := (limit_congr hw).trans (constant_limit p w)
    obtain ⟨n,hn⟩ := Filter.nonempty_of_mem hw
    have h := hr n
    change f n=w at hn
    rw [hn,←hew,he] at h
    exact (lt_irrefl _ h).elim

/-- Joint induction proves both Q3.21 and all required right
cancellation, avoiding any circular use of source Corollary 3.17. -/
theorem rank_add_and_cancel {p : UF} (hp : Selective p) (α : Ordinal.{0}) :
    (∀ u v, Generated p u → Generated p v → rank p u≤α →
      rank p (ufAdd u v)=rank p v+rank p u) ∧
    (∀ u v w, Generated p u → Generated p v → Generated p w →
      rank p u≤α → rank p v≤α → ufAdd u w=ufAdd v w → u=v) := by
  induction α using (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop)).induction with
  | h α ih =>
    have genData (u w : UF) (hu : Generated p u) (hw : Generated p w)
        (hpos : 0<rank p u) (hα : rank p u≤α) :
        ∃ f : ℕ → UF, (∀ n, Generated p (f n)) ∧ p.bind f=u ∧
          (∀ n, rank p (f n)<rank p u) ∧
          LargeInj p (fun n => ufAdd (f n) w) := by
      obtain ⟨f,hf,he,hr⟩ := min_children hu hpos
      obtain ⟨X,hX,hI⟩ := lower_generator_injective hp he hr
      refine ⟨f,hf,he,hr,⟨X,hX,?_⟩⟩
      intro i hi j hj e
      have bound : max (rank p (f i)) (rank p (f j)) < α :=
        max_lt ((hr i).trans_le hα) ((hr j).trans_le hα)
      exact hI hi hj ((ih _ bound).2 (f i) (f j) w (hf i) (hf j) hw
        (le_max_left _ _) (le_max_right _ _) e)
    have addition (u v : UF) (hu : Generated p u) (hv : Generated p v)
        (hα : rank p u≤α) : rank p (ufAdd u v)=rank p v+rank p u := by
      by_cases hpos : 0<rank p u
      · obtain ⟨f,hf,he,hr,hI⟩ := genData u v hu hv hpos hα
        obtain ⟨X,hX,hR⟩ := limit_rank_injective hp (fun n => generated_add (hf n) hv) hI
        have add_eq := add_limit_left p f v
        rw [he] at add_eq
        rw [←add_eq] at hR
        have hsum := large_sup_eq hf he hr hX
        have hsmall n : rank p (ufAdd (f n) v)=rank p v+rank p (f n) :=
          (ih (rank p (f n)) ((hr n).trans_le hα)).1 (f n) v (hf n) hv le_rfl
        have hne : Nonempty X := (Filter.nonempty_of_mem hX).to_subtype
        let _ : Nonempty X := hne
        rw [hR,←hsum,Ordinal.add_iSup]
        congr 1
        funext n
        rw [hsmall,add_assoc]
      · have hz : rank p u=0 := le_antisymm (le_of_not_gt hpos) zero_le
        obtain ⟨n,rfl⟩ := (rank_zero_iff hu).mp hz
        rw [rank_pure_add hv,rank_pure,add_zero]
    refine ⟨addition,?_⟩
    intro u v w hu hv hw hαu hαv eq
    have rankeq : rank p u=rank p v := by
      have e := (addition u w hu hw hαu).symm.trans (eq ▸ addition v w hv hw hαv)
      exact add_left_cancel e
    by_cases hpos : 0<rank p u
    · obtain ⟨f,hf,he,hr,hI⟩ := genData u w hu hw hpos hαu
      obtain ⟨g,hg,he',hr',hI'⟩ := genData v w hv hw (rankeq ▸ hpos) hαv
      have ef := add_limit_left p f w
      have eg := add_limit_left p g w
      rw [he] at ef
      rw [he'] at eg
      have large := (selective_limit_unique hp hI hI').mp (ef.symm.trans (eq.trans eg))
      have hcong : {n | f n=g n}∈p := Filter.mem_of_superset large (fun n hn => by
        change ufAdd (f n) w=ufAdd (g n) w at hn
        have bound : max (rank p (f n)) (rank p (g n))<α :=
          max_lt ((hr n).trans_le hαu) ((hr' n).trans_le hαv)
        exact (ih _ bound).2 (f n) (g n) w (hf n) (hg n) hw (le_max_left _ _) (le_max_right _ _) hn)
      exact he.symm.trans ((limit_congr hcong).trans he')
    · have hz : rank p u=0 := le_antisymm (le_of_not_gt hpos) zero_le
      obtain ⟨n,rfl⟩ := (rank_zero_iff hu).mp hz
      obtain ⟨m,rfl⟩ := (rank_zero_iff hv).mp (rankeq ▸ hz)
      exact congrArg pure (pure_add_right_injective w eq)

/-- The exact formula requested in the published Q3.21. -/
theorem question3_21 {p u v : UF} (hp : Selective p)
    (hu : Generated p u) (hv : Generated p v) :
    rank p (ufAdd u v)=rank p v+rank p u :=
  (rank_add_and_cancel hp (rank p u)).1 u v hu hv le_rfl

#print axioms question3_21
end SelectiveRank
