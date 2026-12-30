import Cores.Flips

/-!
# Two lower reductions for the reduced power

Work with representatives first. Each positive representative has
unbounded support. A decision has a single side and a single cutoff,
with possibly different exceptional null sets at different coordinates.
-/
namespace RandomPart.Coin
open Classical
variable {μ : Probability X}

abbrev InfiniteSet := {S : Nat → Prop // ∀ k, ∃ n, k ≤ n ∧ S n}

def Classic (a : Nat → Prop) (S : InfiniteSet) :=
  ∃ b : Bool, ∃ m : Nat, ∀ n, m ≤ n → S.val n → (a n ↔ b = true)

abbrev Seq (μ : Probability X) := Nat → Borel μ

def positive (f : Seq μ) (n : Nat) := ¬ Null μ (f n).val
abbrev Supported (μ : Probability X) := {f : Seq μ // ∀ k, ∃ n, k ≤ n ∧ positive f n}

def Reduced (μ : Probability X) (g : Seq μ) (f : Supported μ) :=
  ∃ b : Bool, ∃ m : Nat, ∀ n, m ≤ n → BelowSide μ (f.val n).val (g n).val b

def char (μ : Probability X) (a : Nat → Prop) : Seq μ :=
  fun n => ⟨fun _ => a n,μ.all _⟩

theorem classic_lower (μ : Probability X) : Tukey Classic (Reduced μ) := by
  refine ⟨char μ,fun f => ⟨positive f.val,f.property⟩,?_⟩
  rintro a f ⟨b,m,h⟩
  refine ⟨b,m,fun n hn hp => ?_⟩
  apply Classical.byContradiction
  intro g
  exact hp (μ.ae_mono (h n hn) (fun _ e hx => g (e hx)))

theorem null_count (L : Laws μ) (F : Nat → NullSet μ) :
    Null μ (fun x => ∃ n, (F n).val x) :=
  L.countable _ (fun n => (F n).property)

noncomputable def combined (L : Laws μ) (D : Positive μ → NullSet μ) (f : Seq μ) :
    NullSet μ :=
  let choose := fun n => if h : positive f n then D ⟨f n,h⟩ else
    (⟨fun _ => False,L.conull _ (fun _ => id)⟩ : NullSet μ)
  ⟨fun x => ∃ n, (choose n).val x,null_count L choose⟩

theorem combine_spec (L : Laws μ) (D : Positive μ → NullSet μ) (f : Seq μ)
    (n) (h : positive f n) :
    Included (D ⟨f n,h⟩) (combined L D f) := by
  intro x hx
  refine ⟨n,?_⟩
  simpa only [dite_eq_left h] using hx

/-- The right map can use any chosen representative of the class.
No coordinate of the input sequence depends on the output representative. -/
theorem null_lower (L : Laws μ) : Tukey (@Included μ) (Reduced μ) := by
  obtain ⟨c,D,h⟩ := null_to_reap L
  refine ⟨fun N _ => c N,fun f => combined L D f.val,?_⟩
  rintro N f ⟨b,m,hf⟩ x hx
  obtain ⟨n,hn,p⟩ := f.property m
  exact combine_spec L D _ n p x (h N ⟨f.val n,p⟩ ⟨b,hf n hn⟩ x hx)

def Same (μ : Probability X) (A B : Borel μ) := μ.ae fun x => A.val x ↔ B.val x

def SameTail (μ : Probability X) (g h : Seq μ) :=
  ∃ k : Nat, ∀ n, k ≤ n → Same μ (g n) (h n)

theorem same_trans {A B C : Borel μ} (s : Same μ A B) (t : Same μ B C) : Same μ A C :=
  μ.ae_mono (μ.ae_and s t) fun _ h => h.1.trans h.2

theorem same_symm {A B : Borel μ} (s : Same μ A B) : Same μ B A :=
  μ.ae_mono s fun _ e => e.symm

theorem same_tail_equiv (L : Laws μ) : Equivalence (SameTail μ) := by
  constructor
  · exact fun x => ⟨0,fun _ _ => L.conull _ fun _ => Iff.rfl⟩
  · rintro _ _ ⟨m,h⟩
    exact ⟨m,fun n hn => same_symm (h n hn)⟩
  · rintro _ _ _ ⟨m,h⟩ ⟨l,g⟩
    exact ⟨max m l,fun n hn => same_trans (h n (by omega)) (g n (by omega))⟩

theorem move_side {A B C D : Borel μ} {b}
    (f : Same μ A B) (g : Same μ C D) (s : BelowSide μ A.val C.val b) :
    BelowSide μ B.val D.val b :=
  μ.ae_mono (μ.ae_and (μ.ae_and f g) s)
    (fun _ h hx => h.1.2.symm.trans (h.2 (h.1.1.mpr hx)))

theorem move_reduced {A B : Seq μ} {C D : Supported μ}
    (g : SameTail μ A B) (f : SameTail μ C.val D.val) (s : Reduced μ A C) :
    Reduced μ B D := by
  obtain ⟨m,h⟩ := g
  obtain ⟨l,t⟩ := f
  obtain ⟨b,k,r⟩ := s
  exact ⟨b,max (max m l) k,fun n hn =>
    move_side (t n (by omega)) (h n (by omega)) (r n (by omega))⟩

def leftEq (L : Laws μ) : Setoid (Seq μ) := ⟨SameTail μ,same_tail_equiv L⟩
def rightEq (L : Laws μ) : Setoid (Supported μ) :=
  ⟨fun f g => SameTail μ f.val g.val,
    ⟨fun _ => (same_tail_equiv L).refl _,
     fun h => (same_tail_equiv L).symm h,fun h g => (same_tail_equiv L).trans h g⟩⟩

def QuotReap (L : Laws μ) : Quotient (leftEq L) → Quotient (rightEq L) → Prop :=
  Quotient.lift₂ (Reduced μ) (fun _ _ _ _ h g => propext
    ⟨move_reduced h g,move_reduced ((same_tail_equiv L).symm h) ((same_tail_equiv L).symm g)⟩)

end RandomPart.Coin

namespace RandomPart.Coin
open Classical
variable {μ : Probability X}

theorem quot_equiv (L : Laws μ) :
    Tukey (QuotReap L) (Reduced μ) ∧ Tukey (Reduced μ) (QuotReap L) := by
  constructor
  · refine ⟨fun x => (Quotient.exists_rep x).choose, Quotient.mk _,fun x f h => ?_⟩
    change QuotReap L (Quotient.mk _ (Quotient.exists_rep x).choose) (Quotient.mk _ f) at h
    rwa [(Quotient.exists_rep x).choose_spec] at h
  · refine ⟨Quotient.mk _, fun y => (Quotient.exists_rep y).choose, fun g y h => ?_⟩
    change QuotReap L (Quotient.mk _ g) (Quotient.mk _ (Quotient.exists_rep y).choose)
    rwa [(Quotient.exists_rep y).choose_spec]

end RandomPart.Coin
