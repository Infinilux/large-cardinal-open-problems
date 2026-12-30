import Cores.Cost
/-! # Linear inputs forcing a missing color -/
namespace Modal
open Form Classical

abbrev Color := Nat → Prop
def paint (n : Nat) (b : Prop) (c : Color) : Color := fun i => if i = n then b else c i

def palette : Nat → List Color
  | 0 => [fun _ => False]
  | n+1 => (palette n).map (paint n False) ++ (palette n).map (paint n True)

theorem palette_length (n) : (palette n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [palette,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]
    omega

theorem outside {n c} (h : c ∈ palette n) (i) (hi : n ≤ i) : ¬ c i := by
  induction n generalizing c with
  | zero =>
    rw [palette,List.mem_singleton] at h
    rw [h]
    exact id
  | succ n ih =>
    rw [palette,List.mem_append,List.mem_map,List.mem_map] at h
    rcases h with ⟨c,hc,rfl⟩|⟨c,hc,rfl⟩ <;>
      simp only [paint,ite_eq_right (by omega : i ≠ n)] <;> exact ih hc (by omega)

theorem match_color (n) (c : Color) : ∃ d, d ∈ palette n ∧ ∀ i, i < n → (d i ↔ c i) := by
  induction n with
  | zero => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | succ n ih =>
    obtain ⟨d,hd,he⟩ := ih
    refine ⟨paint n (c n) d,?_,fun i hi => ?_⟩
    · rw [palette,List.mem_append,List.mem_map,List.mem_map]
      by_cases h : c n
      · exact .inr ⟨_,hd,by rw [show c n = True from propext (iff_true_intro h)]⟩
      · exact .inl ⟨_,hd,by rw [show c n = False from propext (iff_false_intro h)]⟩
    · unfold paint; split
      · subst i; exact Iff.rfl
      · exact he i (by omega)

theorem map_nodup {α β : Type} {l : List α} (h : l.Nodup) {f : α → β}
    (inj : ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro bad
      obtain ⟨b,hb,e⟩ := List.mem_map.mp bad
      have eq := inj b a (List.mem_cons_of_mem _ hb) (List.mem_cons_self ..) e
      exact h.1 (eq ▸ hb)
    · exact ih h.2 (fun x y hx hy => inj x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))

theorem palette_nodup (n) : (palette n).Nodup := by
  induction n with
  | zero => simp [palette]
  | succ n ih =>
    have same (b) (x y) (hx : x ∈ palette n) (hy : y ∈ palette n)
        (e : paint n b x = paint n b y) : x = y := by
      funext i
      by_cases h : i = n
      · exact propext (iff_of_false (outside hx i (by omega)) (outside hy i (by omega)))
      · simpa only [paint,ite_eq_right h] using congrFun e i
    rw [palette,List.nodup_append]
    refine ⟨map_nodup ih (same _),map_nodup ih (same _),?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    have := congrFun eq n
    simp [paint] at this

def p (i : Nat) := 2*i
def q (i : Nat) := 2*i+1
def retained (n : Nat) := (List.range n).map p
def diff (i) := disj (conj (atom (p i)) (neg (atom (q i))))
  (conj (neg (atom (p i))) (atom (q i)))
def mismatch (n) := someF (List.range n) diff
def frozen (i) :=
  conj (disj (neg (atom (q i))) (box (atom (q i))))
    (disj (atom (q i)) (box (neg (atom (q i)))))
def linear (n) :=
  conj (conj (mismatch n) (box (mismatch n))) (allF (List.range n) frozen)

theorem occurrence {α : Type} (l : List α) (f : α → Form) (k)
    (h : ∀ i, (parts (f i)).length ≤ k) :
    (parts (allF l f)).length ≤ 2 + l.length*(k+1) := by
  induction l with
  | nil => simp [allF,top,parts]
  | cons i l ih =>
    change (parts (conj (f i) (allF l f))).length ≤ _
    rw [parts,List.length_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := h i
    omega

theorem linear_size (n) : dag (linear n) ≤ 60*n+12 := by
  have h₁ := occurrence (List.range n) (fun i => neg (diff i)) 16 (fun _ => by simp [diff,disj,parts])
  have h₂ := occurrence (List.range n) frozen 20 (fun _ => by simp [frozen,disj,parts])
  have sub : dag (linear n) ≤ (parts (linear n)).length :=
    (nodup_unique _).length_le_of_subset (fun _ h => mem_unique.mp h)
  apply Nat.le_trans sub
  unfold linear mismatch someF
  rw [parts,List.length_cons,List.length_append,parts,List.length_cons,List.length_append,parts,
    List.length_cons,parts,List.length_cons,parts,List.length_cons]
  rw [List.length_range] at h₁ h₂
  omega

theorem retained_present (n) : ∀ i, i ∈ retained n → Sig (linear n) i := by
  intro i hi
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
  rw [linear,sig_conj,sig_conj,mismatch,sig_some]
  exact .inl (.inl ⟨k,hk,by simp [diff,disj,Sig,parts]⟩)

variable {r : Prop} (M : Model r)
def cone (x y : M.W) := x = y ∨ M.R x y
def HasColor (x : M.W) (n) (c : Color) := ∀ i, i < n → (M.val x (p i) ↔ c i)
def Missing (x : M.W) (n) :=
  ∃ c, c ∈ palette n ∧ ∀ y, cone M x y → ¬ HasColor M y n c

noncomputable def pattern (n) (c : Color) := allF (List.range n) (fun i =>
  if c i then atom (p i) else neg (atom (p i)))
noncomputable def missingF (n) := someF (palette n) fun c =>
  conj (neg (pattern n c)) (box (neg (pattern n c)))

theorem pattern_iff (n) (c) (x) : holds M (pattern n c) x ↔ HasColor M x n c := by
  rw [pattern,all_iff]
  simp only [HasColor,List.mem_range]
  apply forall_congr'
  intro i
  split <;> simp only [holds] <;> grind

theorem missing_iff (n) (x) : holds M (missingF n) x ↔ Missing M x n := by
  simp only [missingF,some_iff,holds,pattern_iff,Missing,cone]
  grind

theorem missing_sig (n i) (h : Sig (missingF n) i) : i ∈ retained n := by
  rw [missingF,sig_some] at h
  obtain ⟨c,_,h⟩ := h
  simp only [sig_conj,sig_neg,sig_box,or_self,pattern,sig_all] at h
  obtain ⟨j,hj,h⟩ := h
  split at h <;> simp [Sig,parts] at h <;> exact List.mem_map.mpr ⟨j,hj,h.symm⟩
end Modal

namespace Modal
open Form Classical
variable {r : Prop} (M : Model r)

theorem mismatch_iff (n x) : holds M (mismatch n) x ↔
    ∃ i, i < n ∧ ¬ (M.val x (p i) ↔ M.val x (q i)) := by
  rw [mismatch,some_iff]
  simp only [List.mem_range,diff,disj_iff,holds]
  grind

theorem frozen_iff (i x) : holds M (frozen i) x ↔
    ∀ y, M.R x y → (M.val y (q i) ↔ M.val x (q i)) := by
  simp only [frozen,disj_iff,holds]
  grind

theorem linear_iff (n x) : holds M (linear n) x ↔
    (∀ y, cone M x y → holds M (mismatch n) y) ∧
    (∀ i, i < n → ∀ y, cone M x y → (M.val y (q i) ↔ M.val x (q i))) := by
  simp only [linear,holds,all_iff,List.mem_range,frozen_iff,cone]
  grind

theorem forces_missing (r n) : Entails r (linear n) (missingF n) := by
  intro M x h
  obtain ⟨differs,same⟩ := (linear_iff ..).mp h
  obtain ⟨c,hc,e⟩ := match_color n (fun i => M.val x (q i))
  apply (missing_iff ..).mpr
  refine ⟨c,hc,fun y hy color => ?_⟩
  obtain ⟨i,hi,hne⟩ := (mismatch_iff ..).mp (differs _ hy)
  exact hne (((color i hi).trans (e i hi)).trans (same _ hi y hy).symm)

/-- Set the forgotten odd variables to one constant vector. -/
def repaint (c : Color) : Model r := { M with
  val := fun x a => if a % 2 = 0 then M.val x a else c (a / 2) }

theorem preserve (c : Color) (a : Form) (h : ∀ i, Sig a i → i % 2 = 0) (x : M.W) :
    holds (repaint M c) a x ↔ holds M a x := by
  induction a generalizing x with
  | bot => exact Iff.rfl
  | atom i =>
    change (if i % 2 = 0 then M.val x i else c (i/2)) ↔ M.val x i
    rw [ite_eq_left (h i (self_part _))]
  | neg a ih =>
    exact not_congr (ih (fun i hi => h i ((sig_neg ..).mpr hi)) x)
  | conj a b ih ig =>
    exact and_congr (ih (fun i hi => h i ((sig_conj ..).mpr (.inl hi))) x)
      (ig (fun i hi => h i ((sig_conj ..).mpr (.inr hi))) x)
  | box a ih =>
    have hh := ih (fun i hi => h i ((sig_box ..).mpr hi))
    exact ⟨fun a y e => (hh y).mp (a y e),fun a y e => (hh y).mpr (a y e)⟩

theorem equivalent {I : Form} {n} (h : Uniform r (linear n) (retained n) I)
    (x : M.W) : holds M I x ↔ Missing M x n := by
  constructor
  · intro hi
    exact (missing_iff ..).mp (h.2.2 _ (fun i hs _ => missing_sig n i hs)
      (forces_missing _ _) M x hi)
  · rintro ⟨c,_,absent⟩
    have qval (y : M.W) (i) : (repaint M c).val y (q i) = c i := by
      change (if q i % 2 = 0 then M.val y (q i) else c (q i / 2)) = _
      rw [ite_eq_right (by unfold q; omega : q i % 2 ≠ 0),show q i / 2 = i by unfold q; omega]
    have φ : holds (repaint M c) (linear n) x := by
      apply (linear_iff ..).mpr
      constructor
      · intro y hy
        apply (mismatch_iff ..).mpr
        apply Classical.byContradiction
        intro none
        apply absent y hy
        intro i hi
        apply Classical.byContradiction
        intro he
        apply none
        refine ⟨i,hi,?_⟩
        rw [qval y i]
        change ¬ ((if p i % 2 = 0 then M.val y (p i) else c (p i / 2)) ↔ c i)
        rwa [ite_eq_left (by unfold p; omega : p i % 2 = 0)]
      · intro i _ y _
        rw [qval y i,qval x i]
    have evens (i) (hi : Sig I i) : i % 2 = 0 := by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ((h.1 i).mp hi)
      unfold p; omega
    exact (preserve M c I evens x).mp (h.2.1 (repaint M c) x φ)
end Modal
