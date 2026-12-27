import AscentUpperCoding
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SimultaneousPatterns

open scoped BigOperators

def gapPositions : List Nat → List Nat
  | [] => []
  | a::as => a :: (gapPositions as).map (a+1+·)

theorem gapPositions_length (l : List Nat) : (gapPositions l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [gapPositions,ih]

theorem gapPositions_sorted (l : List Nat) : (gapPositions l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [gapPositions]
  | cons a as ih =>
    apply List.pairwise_cons.mpr
    constructor
    · intro x hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
      omega
    · apply List.pairwise_map.mpr
      exact ih.imp (fun h => by omega)

theorem gapPositions_bound {l : List Nat} {x : Nat} (h : x ∈ gapPositions l) :
    x < l.sum+l.length := by
  induction l generalizing x with
  | nil => simp [gapPositions] at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | ha
    · simp; omega
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      have := ih hb
      simp; omega

theorem gapPositions_inj (l r : List Nat) (h : gapPositions l = gapPositions r) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> simp [gapPositions] at *
  | cons a as ih =>
    cases r with
    | nil => simp [gapPositions] at h
    | cons b bs =>
      obtain ⟨e,me⟩ := List.cons.inj h
      subst b
      have e' := congrArg (List.map (·-(a+1))) me
      have hid : ((fun x : Nat => x-(a+1)) ∘ fun x => a+1+x) = id := by
        funext x
        change a+1+x-(a+1) = x
        omega
      simp only [List.map_map,hid,List.map_id] at e'
      rw [ih _ e']

theorem gapFinset_injective : Function.Injective (fun l : List Nat => (gapPositions l).toFinset) := by
  intro x y h
  apply gapPositions_inj
  apply sorted_eq _ _ (gapPositions_sorted _) (gapPositions_sorted _)
  intro z
  change (gapPositions x).toFinset = (gapPositions y).toFinset at h
  rw [← List.mem_toFinset, h, List.mem_toFinset]

theorem starsBars_upper (S : Finset (List Nat)) (b K : Nat)
    (hc : ∀ l ∈ S, l.length = b ∧ l.sum ≤ K) :
    S.card ≤ Nat.choose (K+b) b := by
  let T := (Finset.range (K+b)).powersetCard b
  have hf : ∀ l ∈ S, (gapPositions l).toFinset ∈ T := by
    intro l hl
    obtain ⟨hlb,hlk⟩ := hc l hl
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro a ha
      have hh := gapPositions_bound (List.mem_toFinset.mp ha)
      exact Finset.mem_range.mpr (by omega)
    · rw [List.toFinset_card_of_nodup, gapPositions_length, hlb]
      exact List.nodup_iff_pairwise_ne.mpr ((gapPositions_sorted l).imp (fun h => Nat.ne_of_lt h))
  have hle := Finset.card_le_card_of_injOn _ hf gapFinset_injective.injOn
  simpa [T,Finset.card_powersetCard] using hle

def boundedWords (b : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range b).flatMap (fun i => (boundedWords b n).map (i :: ·))

theorem sum_map_const_nat (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length*c := by
  induction l with
  | nil => simp
  | cons a as ih => simp [Nat.add_mul,Nat.add_comm]

theorem boundedWords_length (b n : Nat) : (boundedWords b n).length = b^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [boundedWords,List.length_flatMap,List.length_map,ih,Nat.pow_succ]
    rw [sum_map_const_nat,List.length_range,Nat.mul_comm]

theorem boundedWords_mem (b n : Nat) (l : List Nat) (hn : l.length=n)
    (hl : ∀ a∈l, a < b) : l ∈ boundedWords b n := by
  induction n generalizing l with
  | zero => have he : l=[] := List.length_eq_zero_iff.mp hn; simp [boundedWords,he]
  | succ n ih =>
    cases l with
    | nil => simp at hn
    | cons a as =>
      apply List.mem_flatMap.mpr
      refine ⟨a,List.mem_range.mpr (hl a (List.mem_cons_self ..)),List.mem_map.mpr ⟨as,?_,rfl⟩⟩
      exact ih as (by simpa using hn) (fun i hi => hl _ (List.mem_cons_of_mem _ hi))

theorem alphabet_card_upper (S : Finset (List Nat)) (b n : Nat)
    (hc : ∀ l ∈ S, l.length = n ∧ (∀ d ∈ l, d < b)) :
    S.card ≤ b^n := by
  have hS : S ⊆ (boundedWords b n).toFinset := fun l hl =>
    List.mem_toFinset.mpr (boundedWords_mem b n l (hc l hl).1 (hc l hl).2)
  exact (Finset.card_le_card hS).trans ((List.toFinset_card_le _).trans_eq (boundedWords_length b n))

theorem packet_skipped_le_erased (xs : List ChoiceCode) :
    (packet xs).skipped.length ≤ (packet xs).erased.length := by
  induction xs with
  | nil => simp [packet]
  | cons x xs ih => cases x <;> simp [packet] <;> omega

/-- Counting one shape fiber, with the true leading-zero budget and
the complete list of step codes. -/
theorem packet_fiber_upper (n : Nat) (s : List Bool) (sh : List Nat)
    (hsh : sh ∈ ((scripts n s).toFinset.image packet).image ScriptPacket.shape) :
    let D := sh.count 1
    let _E := sh.count 2
    let B := sh.count 3
    let F := ((scripts n s).toFinset.image packet).filter (fun p => p.shape = sh)
    F.card ≤ 2^(s.length+n) * (s.length^D * Nat.choose (s.length*(D+1)+B) B) := by
  let D := sh.count 1
  let E := sh.count 2
  let B := sh.count 3
  let F := ((scripts n s).toFinset.image packet).filter (fun p => p.shape = sh)
  let A := F.image ScriptPacket.descents
  let Q := F.image ScriptPacket.erased
  let W := F.image ScriptPacket.skipped
  have main (p : ScriptPacket) (hp : p ∈ F) :
      p.descents.length = D ∧ p.erased.length = E+B ∧ p.skipped.length = B ∧
        p.erased.sum ≤ s.length ∧ p.skipped.sum ≤ s.length*(D+1) ∧
        (∀ d ∈ p.descents, d < s.length) ∧ E+B≤n := by
    obtain ⟨hf, hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨xs,hx,rfl⟩ := Finset.mem_image.mp hf
    have hsx := List.mem_toFinset.mp hx
    obtain ⟨_,_,hdl,her,hsk,_,hdt⟩ := script_packet_budget n s xs hsx
    obtain ⟨hD,hE,hB⟩ := packet_shape_counts xs
    dsimp [D,E,B]
    rw [← hs,hD,hB]
    have hBbound := packet_skipped_le_erased xs
    rw [hE]
    exact ⟨rfl,by omega,rfl,her,hsk,hdl,by omega⟩
  have hA : A.card ≤ s.length^D := by
    apply alphabet_card_upper
    intro l hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hl
    have h := main p hp
    exact ⟨h.1,h.2.2.2.2.2.1⟩
  have hQ : Q.card ≤ 2^(s.length+n) := by
    have hcard : Q.card ≤ Nat.choose (s.length+(E+B)) (E+B) := by
      apply starsBars_upper
      intro l hl
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hl
      have h := main p hp
      exact ⟨h.2.1,h.2.2.2.1⟩
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hsh
    have hF : p ∈ F := Finset.mem_filter.mpr ⟨hp,he⟩
    exact hcard.trans ((Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by omega) (by have := (main p hF).2.2.2.2.2.2; omega)))
  have hW : W.card ≤ Nat.choose (s.length*(D+1)+B) B := by
    apply starsBars_upper
    intro l hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hl
    have h := main p hp
    exact ⟨h.2.2.1,h.2.2.2.2.1⟩
  have hP : F.card ≤ A.card*(Q.card*W.card) := by
    rw [← Finset.card_product,← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun p : ScriptPacket => (p.descents,p.erased,p.skipped))
    · intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩⟩
    · intro p hp q hq he
      have heq := Prod.mk.inj he
      apply packet_ext
      · exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
      · exact heq.1
      · exact (Prod.mk.inj heq.2).1
      · exact (Prod.mk.inj heq.2).2
  change F.card ≤ 2^(s.length+n)*(s.length^D*Nat.choose (s.length*(D+1)+B) B)
  exact hP.trans ((Nat.mul_le_mul hA (Nat.mul_le_mul hQ hW)).trans_eq (by ac_rfl))

theorem transfer_sharp_code_upper (n : Nat) (s : List Bool) (M : Nat)
    (hM : ∀ D E B, D ≤ E+s.length → D+B+E ≤ n →
      s.length^D * Nat.choose (s.length*(D+1)+B) B ≤ M) :
    walks step n s ≤ 4^n * (2^(s.length+n) * M) := by
  let T := (scripts n s).toFinset
  let P := T.image packet
  let H := P.image ScriptPacket.shape
  have hcard : P.card = walks step n s := by
    rw [Finset.card_image_of_injective _ (fun _ _ => packet_injective _ _),
      List.toFinset_card_of_nodup (scripts_nodup _ _),scripts_length]
  have hH : H.card ≤ 4^n := by
    apply alphabet_card_upper
    intro sh hh
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨xs,hx,rfl⟩ := Finset.mem_image.mp hp
    have hb := script_packet_budget n s xs (List.mem_toFinset.mp hx)
    exact ⟨hb.1,hb.2.1⟩
  rw [← hcard, Finset.card_eq_sum_card_image ScriptPacket.shape P]
  have hh : ∀ sh ∈ H, (P.filter (fun p => p.shape = sh)).card ≤ 2^(s.length+n)*M := by
    intro sh hs
    apply (packet_fiber_upper n s sh hs).trans
    apply Nat.mul_le_mul_left
    apply hM (sh.count 1) (sh.count 2) (sh.count 3)
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨xs,hx,rfl⟩ := Finset.mem_image.mp hp
      have hb := script_packet_descent_strong n s xs (List.mem_toFinset.mp hx)
      obtain ⟨hD,hE,hB⟩ := packet_shape_counts xs
      simpa only [hD,hE] using hb
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨xs,hx,rfl⟩ := Finset.mem_image.mp hp
      have hb := (script_packet_budget n s xs (List.mem_toFinset.mp hx)).2.2.2.2.2.2
      obtain ⟨hD,hE,hB⟩ := packet_shape_counts xs
      simpa only [hD,hB,hE] using hb
  apply (Finset.sum_le_sum hh).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ hH


/-- The complete finite counting bound from the short packet. All
multiplicities are matched with the actual original avoidance count. -/
theorem original_sharp_code_upper (n M : Nat)
    (hM : ∀ r, 1 ≤ r → 2*r ≤ n → ∀ D E B,
      D ≤ E+(r+1) → D+B+E ≤ n-2*r →
      (r+1)^D * Nat.choose ((r+1)*(D+1)+B) B ≤ M) :
    ascentAvoidanceCount (n+1) ≤ 2^(5*n)*(1+n^3*M) := by
  rw [ordinaryGenerating_coefficients]
  have hrow (m r : Nat) (hm : m+1≤n) (hr : 1≤r) (hrm : 2*r ≤ m+1) :
      row r (n-1-m) ≤ n*(2^(4*n)*M) := by
    have hl : r+1 ≤ n := by omega
    have hq : n-1-m ≤ n-2*r := by omega
    unfold row
    apply (sum_map_upper _ _ _ (fun j _ => ?_)).trans
    · rw [List.length_range]
      exact Nat.mul_le_mul_right _ (by omega)
    · let s := bits (initial r (j+2))
      have hs : s.length = r+1 := by simp [s,bits,initial]
      have hx : walks step (n-1-m) s ≤ 4^(n-1-m) * (2^(s.length+(n-1-m))*M) := by
        apply transfer_sharp_code_upper
        intro D E B hD hB
        rw [hs] at hD ⊢
        exact hM r hr (by omega) _ _ _ hD (Nat.le_trans hB hq)
      apply hx.trans
      rw [hs,show 4=2^2 by decide,← Nat.pow_mul,← Nat.mul_assoc,← Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hbound : ∀ m ∈ List.range n,
      ((List.range (m+1)).map (fun r =>
        choose (m+1) (2*r) * row r (n-1-m))).sum ≤ n*(2^(5*n)*n*M) := by
    intro m hmem
    have hm : m+1≤n := by have := List.mem_range.mp hmem; omega
    have hh := sum_map_upper (List.range (m+1)) (fun r =>
      choose (m+1) (2*r)*row r (n-1-m)) (2^(5*n)*n*M) (fun r _ => by
        by_cases he : 2*r ≤ m+1
        · cases r with
          | zero => simp [row]
          | succ r =>
            have hc := (choose_upper (m+1) (2*(r+1))).trans
              (Nat.pow_le_pow_right (show 0<2 by omega) hm)
            have hmul := Nat.mul_le_mul hc (hrow m (r+1) hm (by omega) he)
            apply hmul.trans_eq
            rw [show 5*n = n+4*n by omega,Nat.pow_add]
            generalize 2^n = A
            generalize 2^(4*n) = Q
            ac_rfl
        · rw [choose_zero_of_lt _ _ (by omega),Nat.zero_mul]
          exact Nat.zero_le _)
    rw [List.length_range] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hm)
  have hs := sum_map_upper (List.range n) _ _ hbound
  rw [List.length_range] at hs
  have hc : 2^n ≤ 2^(5*n) := Nat.pow_le_pow_right (by omega) (by omega)
  apply (Nat.add_le_add hc hs).trans_eq
  rw [Nat.mul_add,Nat.mul_one,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_zero]
  ac_rfl

end SimultaneousPatterns

#print axioms SimultaneousPatterns.original_sharp_code_upper
