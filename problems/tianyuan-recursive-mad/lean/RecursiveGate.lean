import Mathlib.Computability.RE
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

noncomputable section
open Set Function Encodable Denumerable
open Nat.Partrec (Code)

namespace RecursiveMAD

abbrev RealSeq := ℕ→Bool

def bit (b : Bool) : ℕ := if b then 1 else 0

def run (i k s : ℕ) : Option ℕ := Code.evaln s (ofNat Code i) k

theorem run_prim : Primrec (fun p : ℕ×ℕ×ℕ => run p.1 p.2.1 p.2.2) := by
  exact Code.primrec_evaln.comp ((Primrec.snd.comp Primrec.snd).pair
    ((Primrec.ofNat Code).comp Primrec.fst) |>.pair (Primrec.fst.comp Primrec.snd))

theorem run_mono {i k s t b : ℕ} (h : s≤t) (he : run i k s=some b) :
    run i k t=some b := Code.evaln_mono h he

theorem run_unique {i k s t b b' : ℕ} (h : run i k s=some b) (h' : run i k t=some b') :
    b=b' := by
  have h₁ := run_mono (Nat.le_max_left s t) h
  have h₂ := run_mono (Nat.le_max_right s t) h'
  exact Option.some.inj (h₁.symm.trans h₂)

theorem bit_prim : Primrec bit := by
  exact (Primrec.cond Primrec.id (Primrec.const (1:ℕ)) (Primrec.const 0)).of_eq (fun b => by cases b <;> rfl)

theorem bit_inj : Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp_all [bit]

/-- Genuine universal enumeration, obtained from Mathlib's standard
partial-recursive code theorem and bounded interpreter. -/
theorem exists_program {x : RealSeq} (hx : Computable x) :
    ∃ i, ∀ k, ∃ s, run i k s=some (bit (x k)) := by
  have h : Computable (fun k => bit (x k)) := bit_prim.to_comp.comp hx
  have hpart : Nat.Partrec (fun k => Part.some (bit (x k))) := Partrec.nat_iff.mp h.partrec
  obtain ⟨c,hc⟩ := Code.exists_code.mp hpart
  refine ⟨encode c,fun k => ?_⟩
  have hr : bit (x k) ∈ Code.eval c k := by rw [hc]; simp
  obtain ⟨s,hs⟩ := Code.evaln_complete.mp hr
  exact ⟨s,by simpa [run,ofNat_encode] using hs⟩

/-- Conversely, a total binary program defines a recursive sequence. -/
theorem program_computable (i : ℕ) {x : RealSeq}
    (hx : ∀ k, ∃ s, run i k s=some (bit (x k))) : Computable x := by
  let c := ofNat Code i
  have hp : Partrec (fun k => Code.eval c k) := Partrec.nat_iff.mpr (Code.exists_code.mpr ⟨c,rfl⟩)
  have hb : Computable (fun k => bit (x k)) := hp.of_eq_tot (fun k => by
    obtain ⟨s,hs⟩ := hx k
    exact Code.evaln_sound hs)
  have hd : Computable (fun n : ℕ => decide (n=1)) := (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide.to_comp
  exact (hd.comp hb).of_eq (fun k => by cases x k <;> rfl)

/-- A genuine diagonal nonrecursive closed class; no computability of the
infinite characteristic function chosen below is claimed. -/
def DNR (z : RealSeq) : Prop :=
  ∀ i s b, run i i s=some (bit b) → z i≠b

theorem dnr_nonrecursive {z : RealSeq} (hz : DNR z) : ¬Computable z := by
  intro h
  obtain ⟨i,hi⟩ := exists_program h
  obtain ⟨s,hs⟩ := hi i
  exact hz i s (z i) hs rfl

theorem dnr_exists : ∃ z : RealSeq, DNR z := by
  classical
  let z : RealSeq := fun i => if ∃ s, run i i s=some 0 then true else false
  refine ⟨z,?_⟩
  intro i s b hb
  cases b
  · have h : ∃ s, run i i s=some 0 := ⟨s,hb⟩
    simp [z,h]
  · have h : ¬∃ s,run i i s=some 0 := by
      rintro ⟨t,ht⟩
      have he := run_unique hb ht
      contradiction
    simp [z,h]

/-- Bounded diagonal approximation at stage s, extended by zero. -/
def sample (s p : ℕ) : Bool :=
  if p<s then decide (run p p s=some 0) else false

theorem sample_prim : Primrec (fun a : ℕ×ℕ => sample a.1 a.2) := by
  apply Primrec.ite (Primrec.nat_lt.comp Primrec.snd Primrec.fst)
  · exact (Primrec.eq.comp (run_prim.comp (Primrec.snd.pair (Primrec.snd.pair Primrec.fst)))
      (Primrec.const (some 0))).decide
  · exact Primrec.const false

theorem sample_dnr {s t p : ℕ} (ht : t≤s) (hp : p<t) (b : Bool)
    (hb : run p p t=some (bit b)) : sample s p≠b := by
  have hps := hp.trans_le ht
  have hr := run_mono ht hb
  cases b
  · simp [sample,hps] at hr ⊢
    exact hr
  · simp [sample,hps]
    intro hh
    have he := run_unique hr hh
    contradiction

/-- The row-wise waiting construction for an arbitrary decidable Π₂
condition. A nonterminating row must be a DNR real; a terminating row is
fixed by a finite witness and recursive. -/
def Gate (Q : ℕ→ℕ→Prop) (z : RealSeq) : Prop :=
  (∀ n t p b, (∀ s≤t,¬Q n s) → p<t →
      run p p t=some (bit b) → z (Nat.pair n p)≠b) ∧
  (∀ n s p, Q n s → (∀ t<s,¬Q n t) → z (Nat.pair n p)=sample s p)

theorem gate_true_unique {Q : ℕ→ℕ→Prop} [DecidableRel Q]
    (hQ : ∀ n,∃ s,Q n s)
    (hc : ComputablePred (fun a : ℕ×ℕ => Q a.1 a.2)) :
    ∃ z : RealSeq, Gate Q z ∧ Computable z ∧ ∀ z', Gate Q z' → z'=z := by
  let w : ℕ→ℕ := fun n => Nat.find (hQ n)
  have hw := Computable.find hc hQ
  let z : RealSeq := fun k => sample (w (Nat.unpair k).1) (Nat.unpair k).2
  have hzcomp : Computable z := sample_prim.to_comp.comp
    ((hw.comp (Computable.fst.comp Computable.unpair)).pair (Computable.snd.comp Computable.unpair))
  refine ⟨z,⟨?_,?_⟩,hzcomp,?_⟩
  · intro n t p b hfail hp hb
    have ht : t≤w n := by
      by_contra! h
      exact hfail _ h.le (Nat.find_spec (hQ n))
    simpa [z,Nat.unpair_pair] using sample_dnr ht hp b hb
  · intro n s p hs hmin
    have he : w n=s := (Nat.find_eq_iff (hQ n)).mpr ⟨hs,hmin⟩
    simp [z,Nat.unpair_pair,he]
  · intro z' hz'
    funext k
    let n := (Nat.unpair k).1
    let p := (Nat.unpair k).2
    have he : Nat.pair n p=k := Nat.pair_unpair k
    rw [← he]
    have hh := hz'.2 n (w n) p (Nat.find_spec (hQ n)) (fun t ht => Nat.find_min _ ht)
    simpa [z,Nat.unpair_pair] using hh

theorem gate_false_nonrecursive {Q : ℕ→ℕ→Prop} (hQ : ¬∀ n,∃ s,Q n s)
    {z : RealSeq} (hz : Gate Q z) : ¬Computable z := by
  classical
  obtain ⟨n,hn⟩ := not_forall.mp hQ
  intro hc
  let row : RealSeq := fun p => z (Nat.pair n p)
  have hrow : Computable row := hc.comp ((Primrec₂.pair.comp (Primrec.const n) Primrec.id).to_comp)
  apply dnr_nonrecursive (z := row) ?_ hrow
  intro p t b h
  let t' := max t (p+1)
  have hh : run p p t'=some (bit b) := run_mono (Nat.le_max_left _ _) h
  exact hz.1 n t' p b (fun s _ hs => hn ⟨s,hs⟩)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)) hh

theorem gate_exists (Q : ℕ→ℕ→Prop) : ∃ z : RealSeq, Gate Q z := by
  classical
  obtain ⟨v,hv⟩ := dnr_exists
  let row : ℕ→ℕ→Bool := fun n p =>
    if h : ∃ s,Q n s then sample (Nat.find h) p else v p
  let z : RealSeq := fun k => row (Nat.unpair k).1 (Nat.unpair k).2
  refine ⟨z,⟨?_,?_⟩⟩
  · intro n t p b hf hp hb
    simp only [z,Nat.unpair_pair,row]
    split
    next h =>
      have ht : t≤Nat.find h := by
        by_contra! hh
        exact hf _ hh.le (Nat.find_spec h)
      exact sample_dnr ht hp b hb
    next h => exact hv p t b hb
  · intro n s p hs hm
    simp only [z,Nat.unpair_pair,row]
    split
    next h => rw [(Nat.find_eq_iff h).mpr ⟨hs,hm⟩]
    next h => exact False.elim (h ⟨s,hs⟩)

#print axioms exists_program
#print axioms dnr_nonrecursive
#print axioms gate_true_unique
#print axioms gate_false_nonrecursive

end RecursiveMAD
