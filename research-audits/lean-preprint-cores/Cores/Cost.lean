import Cores.DAG
namespace Modal
open Form Classical

theorem exp_sum {a b i j : Nat} (h : a ≤ 2^i) (g : b ≤ 2^j) :
    a+b ≤ 2^(i+j+1) := by
  have e := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_right i j)
  have f := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left j i)
  rw [Nat.pow_succ]
  omega

theorem exp_mul {a b i j : Nat} (h : a ≤ 2^i) (g : b ≤ 2^j) :
    a*b ≤ 2^(i+j) := by rw [Nat.pow_add]; exact Nat.mul_le_mul h g

theorem exp_raise {a i j : Nat} (h : a ≤ 2^i) (e : i ≤ j) :
    a ≤ 2^j := Nat.le_trans h (Nat.pow_le_pow_right (by decide) e)

variable {r : Prop} {A : Input} {pool : List Form}

def Ready (pool : List Form) (A : Input) (r : Prop) (n : Nat) :=
  ∀ t : Ty A r, ∀ z, z ∈ parts (stage n t) → z ∈ pool

def localCost (m k t : Nat) := (2 + m*3) + (2 + k*(6+t*3+1)) + 1
def stepCost (m k t : Nat) :=
  localCost m k t + (3 + t*(localCost m k t + 2) + 1) + 1

theorem loc_cost {n} (h : Ready pool A r n) (s : Ty A r) :
    Adds pool (loc s (stage n)) (localCost A.keep.length A.B.length (types A r).length) := by
  have color (p : Nat) : Adds pool (lit s p) 2 := by
    have l := Adds.leaf (pool := pool) (a := atom p) rfl
    unfold lit
    split
    · exact l.weaken (by decide)
    · exact l.neg'
  have req (a) : Adds pool (request s (stage n) a) (6+(types A r).length*3) := by
    unfold request
    split
    · have test (t : Ty A r) : Adds pool (if witness s t a then stage n t else bot) 1 := by
        split
        · exact (Adds.free (h t)).weaken (Nat.zero_le _)
        · exact Adds.leaf rfl
      exact (Adds.some' (l := types A r) (fun t _ => test t)).dia'.weaken (by omega)
    · exact (Adds.leaf (a := bot) rfl).neg'.weaken (by omega)
  exact (Adds.all' (l := A.keep) (fun i _ => color i)).join
    (Adds.all' (l := A.B) (fun i _ => req i))

theorem stage_cost {n} (h : Ready pool A r n) (s : Ty A r) :
    Adds pool (stage (n+1) s) (stepCost A.keep.length A.B.length (types A r).length) := by
  have alt (t : Ty A r) : Adds pool (alternative s (stage n) t)
      (localCost A.keep.length A.B.length (types A r).length) := by
    unfold alternative
    split
    · split
      · exact (Adds.free (h t)).weaken (Nat.zero_le _)
      · exact loc_cost h t
    · exact (Adds.leaf rfl).weaken (by unfold localCost; omega)
  exact (loc_cost h s).join (Adds.some' (l := types A r) (fun t _ => alt t)).box'

theorem charge {α : Type} (l : List α) (f : α → Form) {k : Nat}
    (h : ∀ i, i ∈ l → Adds pool (f i) k) :
    ∃ q : List Form, q.length ≤ pool.length + l.length*k ∧
      ∀ i, i ∈ l → ∀ z, z ∈ parts (f i) → z ∈ q := by
  have aux (l : List α) (h : ∀ i, i ∈ l → Adds pool (f i) k) :
      ∃ q : List Form, q.length ≤ l.length*k ∧
        ∀ i, i ∈ l → ∀ z, z ∈ parts (f i) → z ∈ pool ∨ z ∈ q := by
    induction l with
    | nil => exact ⟨[],Nat.zero_le _,by simp⟩
    | cons i l ih =>
      obtain ⟨a,ha,h₁⟩ := h i (List.mem_cons_self ..)
      obtain ⟨b,hb,h₂⟩ := ih (fun j e => h j (List.mem_cons_of_mem i e))
      refine ⟨a++b,by rw [List.length_append,List.length_cons,Nat.succ_mul]; omega,?_⟩
      intro j hj z hz
      rw [List.mem_append]
      rcases List.mem_cons.mp hj with rfl|he
      · exact (h₁ z hz).imp_right Or.inl
      · exact (h₂ j he z hz).imp_right Or.inr
  obtain ⟨q,hq,he⟩ := aux l h
  exact ⟨pool++q,by rw [List.length_append]; omega,fun i hi z hz =>
    List.mem_append.mpr (he i hi z hz)⟩

theorem shared (A : Input) (r : Prop) (n) :
    let t := (types A r).length
    ∃ pool, Ready pool A r n ∧ pool.length ≤
      1+n*(t*stepCost A.keep.length A.B.length t) := by
  dsimp only
  induction n with
  | zero => exact ⟨[bot],fun _ _ h => h,by simp⟩
  | succ n ih =>
    obtain ⟨p,hp,e⟩ := ih
    obtain ⟨q,hq,he⟩ := charge (types A r) (stage (n+1)) (fun i _ => stage_cost hp i)
    exact ⟨q,fun i => he i (types_full _ _ _),by rw [Nat.succ_mul]; omega⟩

def raw (m k t) := 1+(k*2+1)*(t*stepCost m k t) + ((2+m*9)+(3+t*3)+1)

theorem project_cost (A : Input) (r : Prop) :
    dag (project A r) ≤ raw A.keep.length A.B.length (types A r).length := by
  obtain ⟨p,hp,le⟩ := shared A r (A.B.length*2+1)
  have pad : Adds p (padding A) (2+A.keep.length*9) := by
    have each (i : Nat) : Adds p (disj (atom i) (neg (atom i))) 8 := by
      have h := Adds.leaf (pool := p) (a := atom i) rfl
      exact (h.neg'.join h.neg'.neg').neg'.weaken (by decide)
    exact Adds.all' (l := A.keep) (fun i _ => each i)
  let test := fun t : Ty A r => if t.val.t A.goal then stage (A.B.length*2+1) t else bot
  have out (t) : Adds p (test t) 1 := by
    unfold test
    split
    · exact (Adds.free (hp t)).weaken (Nat.zero_le _)
    · exact Adds.leaf rfl
  obtain ⟨q,hq,he⟩ := pad.join (Adds.some' (l := types A r) (fun i _ => out i))
  have bound : dag (project A r) ≤ (p++q).length :=
    (nodup_unique _).length_le_of_subset (fun z hz => List.mem_append.mpr (he _ (mem_unique.mp hz)))
  rw [List.length_append] at bound
  unfold raw
  omega
end Modal

namespace Modal

/-- Explicit linear exponent. Constants are not optimized. -/
theorem exponential (A : Input) (r : Prop) :
    dag (project A r) ≤ 2 ^ (20*A.S.length+60) := by
  have hM : A.S.length ≤ 2 ^ A.S.length := Nat.le_of_lt Nat.lt_two_pow_self
  have hm := Nat.le_trans A.sizeK hM
  have hk := Nat.le_trans A.sizeB hM
  have ht := exp_raise (types_bound A r) (show A.S.length+A.B.length ≤ 2*A.S.length by
    have := A.sizeB; omega)
  have h1 : 1 ≤ 2^0 := by decide
  have h2 : 2 ≤ 2^1 := by decide
  have h3 : 3 ≤ 2^2 := by decide
  have h6 : 6 ≤ 2^3 := by decide
  have h9 : 9 ≤ 2^4 := by decide
  have hl := exp_sum (exp_sum (exp_sum h2 (exp_mul hm h3))
    (exp_sum h2 (exp_mul hk (exp_sum (exp_sum h6 (exp_mul ht h3)) h1)))) h1
  have step := exp_sum (exp_sum hl
    (exp_sum (exp_sum h3 (exp_mul ht (exp_sum hl h2))) h1)) h1
  have pool := exp_sum h1 (exp_mul (exp_sum (exp_mul hk h2) h1) (exp_mul ht step))
  have output := exp_sum (exp_sum (exp_sum h2 (exp_mul hm h9)) (exp_sum h3 (exp_mul ht h3))) h1
  exact Nat.le_trans (project_cost _ _) (exp_raise (exp_sum pool output) (by omega))

/-- Every input and every retained signature, on each of the two frame
classes, has an ordinary modal interpolant of single-exponential DAG size. -/
theorem upper (r : Prop) (φ : Form) (K : List Nat) (h : ∀ p, p ∈ K → Sig φ p) :
    ∃ I, Uniform r φ K I ∧ dag I ≤ 2 ^ (20 * dag φ + 60) := by
  let A := input φ K h
  obtain ⟨hs,hf,hc⟩ := uniform A r
  exact ⟨_,⟨fun p => (hs p).trans mem_unique,hf,fun ψ scope =>
    hc ψ (fun i hi e => mem_unique.mpr (scope i hi e))⟩,exponential A r⟩

end Modal
