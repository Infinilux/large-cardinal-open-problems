import ComputationalWitnesses

namespace BrouwerComparison

/-- The rank quotient really is the supremum for the initial-embedding order, not merely
an ad hoc choice of carrier for the particular codes in the proof. -/
def rawMap {I : Type} {A : I → COrd} {B : COrd}
    (f : ∀ i, Sim (A i) B) (x : Raw I A) : B := f x.1 x.2

theorem rawMap_mono {I : Type} {A : I → COrd} {B : COrd}
    (f : ∀ i, Sim (A i) B) {x y : Raw I A}
    (h : rawLt A x y) : B.lt (rawMap f x) (rawMap f y) := by
  rcases x with ⟨i,x⟩; rcases y with ⟨j,y⟩
  obtain ⟨he,h⟩ := h
  cases he
  exact (f i).mono h

theorem rawMap_initial {I : Type} {A : I → COrd} {B : COrd}
    (f : ∀ i, Sim (A i) B) (x : Raw I A) (z : B)
    (h : B.lt z (rawMap f x)) : ∃ y, rawLt A y x ∧ rawMap f y = z := by
  obtain ⟨y,hy,he⟩ := (f x.1).initial x.2 z h
  exact ⟨⟨x.1,y⟩,⟨rfl,hy⟩,he⟩

theorem rawMap_respects {I : Type} {A : I → COrd} {B : COrd}
    (f : ∀ i, Sim (A i) B) (x y : Raw I A) (h : sameRank A x y) :
    rawMap f x = rawMap f y := by
  induction x using (rawLt_wf A).induction generalizing y with
  | h x ih =>
    apply B.ext
    intro z
    have hh := (sameRank_unfold A x y).mp h
    constructor
    · intro hz
      obtain ⟨u,hu,hue⟩ := rawMap_initial f x z hz
      obtain ⟨v,hv,huv⟩ := hh.1 u hu
      rw [← hue,ih u hu v huv]
      exact rawMap_mono f hv
    · intro hz
      obtain ⟨v,hv,hve⟩ := rawMap_initial f y z hz
      obtain ⟨u,hu,huv⟩ := hh.2 v hv
      rw [← hve,← ih u hu v huv]
      exact rawMap_mono f hu

def sup_le {I : Type} {A : I → COrd} {B : COrd}
    (f : ∀ i, Sim (A i) B) : Sim (supOrd A) B where
  toFun := Quotient.lift (rawMap f) (fun x y h => rawMap_respects f x y h)
  mono := by
    intro x y h
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    obtain ⟨z,hz,he⟩ := h
    change B.lt (rawMap f _) (rawMap f _)
    rw [rawMap_respects f _ z he]
    exact rawMap_mono f hz
  initial x z h := by
    induction x using Quotient.inductionOn with
    | h x =>
      obtain ⟨y,hy,he⟩ := rawMap_initial f x z h
      exact ⟨Quotient.mk _ y,⟨y,hy,sameRank_refl A y⟩,he⟩

theorem sup_le_extends {I : Type} {A : I → COrd} {B : COrd}
    (f : ∀ i, Sim (A i) B) (i : I) (x : A i) :
    sup_le f (supIn A i x) = f i x := rfl

theorem sup_le_unique {I : Type} {A : I → COrd} {B : COrd}
    (f : ∀ i, Sim (A i) B) (g : Sim (supOrd A) B) (x : supOrd A) :
    sup_le f x = g x := Sim.eq_point _ _ x

#print axioms sup_le
#print axioms question6_18
#print axioms remark6_5
#print axioms question6_18_sup_witness
#print axioms question6_18_sum_witness
#print axioms remark6_5_witness

end BrouwerComparison
