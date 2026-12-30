import CanonicalInduction

namespace Chromatic

theorem fin_inj_size {n m : Nat} (f : Fin n → Fin m) (hf : Injective f) :
    n ≤ m := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f 0)
    | succ m =>
      let c := (f 0).val
      have hc : c < m+1 := (f 0).isLt
      have hd : ∀ i : Fin n, (f i.succ).val ≠ c := by
        intro i he
        have hi := hf (Fin.ext he)
        have hv := congrArg Fin.val hi
        rw [Fin.val_succ,Fin.val_zero] at hv
        omega
      let dec := fun i : Fin n => if (f i.succ).val < c then (f i.succ).val else (f i.succ).val-1
      have hdec : ∀ i, dec i < m := by
        intro i
        have hi := (f i.succ).isLt
        have hn := hd i
        dsimp [dec]
        split <;> omega
      let g : Fin n → Fin m := fun i => ⟨dec i,hdec i⟩
      have hg : Injective g := by
        intro i j he
        have h := congrArg Fin.val he
        change dec i = dec j at h
        have hdi := hd i
        have hdj := hd j
        dsimp [dec] at h
        have hh : (f i.succ).val = (f j.succ).val := by split at h <;> split at h <;> omega
        have hh' := hf (Fin.ext hh)
        exact Fin.ext (by have := congrArg Fin.val hh'; simp only [Fin.val_succ] at this; omega)
      have := ih g hg
      omega

theorem periodic_chain {B : Branch → Prop} {e : Nat → Branch}
    (hd : Dense B) (he : Enumerates e B) {k l : Nat} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    Katetov (periodicWord k (by omega)) (periodicWord l (by omega)) B B ↔ l ≤ k := by
  constructor
  · intro h
    obtain ⟨pi,t,_,hc⟩ := (arbitrary_classification _ _ hd he).mp h
    have hcol : ∀ n, pi (periodicWord k (by omega) (t n)) = periodicWord l (by omega) n := by
      intro n
      have hr := periodic_runs hl n
      have hlab := runLabel_spec (periodicWord l (by omega)) n
      rw [hr] at hlab
      exact (hc n ⟨n,hr⟩).trans hlab
    let f : Fin l → Fin k := fun j => periodicWord k (by omega) (t j.val)
    apply fin_inj_size f
    intro i j hh
    have hp := congrArg pi hh
    change pi (periodicWord k (by omega) (t i.val)) = pi (periodicWord k (by omega) (t j.val)) at hp
    rw [hcol,hcol] at hp
    have hv := congrArg Fin.val hp
    change i.val % l = j.val % l at hv
    rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at hv
    exact Fin.ext hv
  · intro hkl
    let pi : Fin k → Fin l := fun j => periodicWord l (by omega) j.val
    apply kb_implies_k
    apply recolored_level_reduction hd he pi (fun n => n*k + n%l)
    · intro a b hab
      by_cases he : a = b
      · simp [he]
      · have ha : a%l < l := Nat.mod_lt _ (by omega)
        have habk : (a+1)*k ≤ b*k := Nat.mul_le_mul_right k (by omega)
        rw [Nat.add_mul,Nat.one_mul] at habk
        change a*k + a%l ≤ b*k + b%l
        omega
    · intro n
      apply Fin.ext
      change n%l = ((n*k+n%l)%k)%l
      rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkl),Nat.mod_mod]

#print axioms periodic_chain
end Chromatic
