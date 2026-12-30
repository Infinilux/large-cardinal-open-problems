import DualPath

namespace Granular
attribute [local instance] Classical.propDecidable

def DualPathDegree (n d : Nat) : Prop :=
  (n%3=0 ∧ d=2*(n/3)) ∨ (n%3=2 ∧ d=2*(n/3)+1)

theorem dual_path_zero_base {K : Type} [Coeff K] (d : Nat) (hd : d≠0) :
    @Vanishes K _ 0 DualPath d := by
  intro x hS hG hc
  have hx : x=vzero := by
    funext s; exact hG s (by have := edgeDegree_le s; omega)
  exact ⟨vzero,by intro s hs; rfl,by rw [hx]; exact (cubeLinear DualPath).mapZero⟩

theorem dual_path_one_base {K : Type} [Coeff K] (d : Nat) :
    @Vanishes K _ 1 DualPath d := by
  have he : @DualPath 1=@PathValid 1 := by
    funext s; apply propext
    constructor <;> intro h i j hij <;> have hi := i.isLt <;> have hj := j.isLt <;> omega
  rw [he]
  exact path_one_base d

def twoQ (s : Bits 2) : Prop := s 1=true

theorem dual_two_pair : UpperPairData 1 DualPath twoQ where
  convex := dual_path_convex _
  qUp := by intro s i h; exact clear_true s i _ h
  qClear := by
    intro s h
    unfold twoQ at *
    have hn : (1:Fin 2)≠zeroIndex 1 := by decide
    rwa [clear_other _ hn]
  pClear := by
    intro s hp hq a b hab h
    have ha : a=0 := Fin.ext (by change a.val=0; have hh := b.isLt; change b.val=a.val+1 at hab; omega)
    have hb : b=1 := Fin.ext (by change b.val=1; have hh := b.isLt; change b.val=a.val+1 at hab; omega)
    subst a; subst b
    change !clear s (zeroIndex 1) 0=true ∧ !clear s (zeroIndex 1) 1=true at h
    have hn : (1:Fin 2)≠zeroIndex 1 := by decide
    rw [clear_other _ hn] at h
    change s 1=true at hq
    rw [hq] at h; simp at h
  pRaise := by
    intro s hp hq a b hab h
    have ha : a=0 := Fin.ext (by change a.val=0; have hh := b.isLt; change b.val=a.val+1 at hab; omega)
    have hb : b=1 := Fin.ext (by change b.val=1; have hh := b.isLt; change b.val=a.val+1 at hab; omega)
    subst a; subst b
    have he : setBit s (zeroIndex 1) true 0=true := set_same _ _ _
    change !(setBit s (zeroIndex 1) true 0)=true ∧ !(setBit s (zeroIndex 1) true 1)=true at h
    rw [he] at h; simp at h

theorem dual_two_base {K : Type} [Coeff K] (d : Nat) (hd : d≠1) :
    @Vanishes K _ 2 DualPath d := by
  rw [upper_pair_vanishing dual_two_pair]
  intro x hS hG hc
  have he : x=vzero := by
    funext s
    by_cases h : outside DualPath twoQ s
    · have h1 : s 1=false := by unfold twoQ at h; cases he : s 1 <;> simp_all [outside]
      have h0 : s 0=true := by
        have hh := h.1 (0:Fin 2) 1 rfl
        change ¬(!s 0=true ∧ !s 1=true) at hh
        rw [h1] at hh
        cases he : s 0 <;> simp_all
      have hdeg : edgeDegree s=1 := by
        unfold edgeDegree
        rw [show List.finRange 2=[0,1] from rfl]
        simp [onesOn,bitNat,h0,h1]
      exact hG s (by omega)
    · exact hS s h
  exact ⟨vzero,by intro s hs; rfl,by rw [he]; exact (cubeLinear _).mapZero⟩

theorem dual_path_low {K : Type} [Coeff K] (m d : Nat) (hd : d<2) :
    @Vanishes K _ (m+3) DualPath d := by
  rw [upper_pair_vanishing (dual_upper_pair m)]
  intro x hS hG hc
  have he : x=vzero := by
    funext s
    by_cases h : outside DualPath (dualQ m) s
    · have hh := dual_expand_degree (tailBits s)
      rw [dual_expand_tail h] at hh
      exact hG s (by omega)
    · exact hS s h
  exact ⟨vzero,by intro s hs; rfl,by rw [he]; exact (cubeLinear _).mapZero⟩

theorem dual_path_concentration {K : Type} [Coeff K] (n d : Nat) (h : ¬DualPathDegree n d) :
    @Vanishes K _ n DualPath d := by
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    by_cases hn : n<3
    · have he : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases he with rfl | rfl | rfl
      · exact dual_path_zero_base d (by simpa [DualPathDegree] using h)
      · exact dual_path_one_base d
      · exact dual_two_base d (by simpa [DualPathDegree] using h)
    · obtain ⟨m,hm⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
      subst n
      by_cases hd : d<2
      · exact dual_path_low m d hd
      · have he : d=(d-2)+2 := by omega
        rw [he]
        apply (dual_shift_vanishing m (d-2)).mpr
        apply ih m (by omega)
        intro hh
        apply h
        unfold DualPathDegree at *
        rcases hh with h1 | h2
        · exact Or.inl ⟨by omega,by omega⟩
        · exact Or.inr ⟨by omega,by omega⟩

#print axioms dual_path_concentration
end Granular
