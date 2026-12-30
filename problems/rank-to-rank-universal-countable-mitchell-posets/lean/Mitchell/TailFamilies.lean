import Mitchell.DenseObstruction

/-! # Mod-finite universality on cofinal families of extenders

This is a change of comparison object: individual extenders are replaced
by families allowing finite changes to a sparse mask and arbitrarily
late critical anchors. The exact relation on these families is almost
inclusion. It does not claim a pointwise realization of P(ω)/Fin.
-/
namespace Mitchell
universe u

namespace TailFamilies

def AlmostSub (S T : Mask) : Prop := ∃ n, ∀ i, n ≤ i → S i → T i

def Equivalent (S T : Mask) : Prop := AlmostSub S T ∧ AlmostSub T S

theorem AlmostSub.refl (S : Mask) : AlmostSub S S := ⟨0,fun _ _ h => h⟩

theorem AlmostSub.trans {S T U : Mask} (h : AlmostSub S T) (k : AlmostSub T U) :
    AlmostSub S U := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := k
  exact ⟨max n m,fun i hi hs => hm i (Nat.le_trans (Nat.le_max_right ..) hi)
    (hn i (Nat.le_trans (Nat.le_max_left ..) hi) hs)⟩

theorem Equivalent.refl (S : Mask) : Equivalent S S := ⟨AlmostSub.refl _,AlmostSub.refl _⟩
theorem Equivalent.symm {S T : Mask} (h : Equivalent S T) : Equivalent T S := ⟨h.2,h.1⟩
theorem Equivalent.trans {S T U : Mask} (h : Equivalent S T) (k : Equivalent T U) :
    Equivalent S U := ⟨h.1.trans k.1,k.2.trans h.2⟩

def even (S : Mask) : Mask := fun i => i % 2 = 0 ∧ S (i/2)

theorem even_at (S : Mask) (i : Nat) : even S (2*i) ↔ S i := by
  have hm : (2*i)%2 = 0 := by omega
  have hd : (2*i)/2 = i := by omega
  simp [even,hm,hd]

theorem even_odd (S : Mask) (i : Nat) : ¬ even S (2*i+1) := by
  have hm : (2*i+1)%2 = 1 := by omega
  simp [even,hm]

theorem almostSub_even {S T : Mask} : AlmostSub (even S) (even T) ↔ AlmostSub S T := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,fun i hi hs => (even_at T i).mp
      (h (2*i) (by omega) ((even_at S i).mpr hs))⟩
  · rintro ⟨n,h⟩
    exact ⟨2*n,fun i hi hs => ⟨hs.1,h (i/2) (by omega) hs.2⟩⟩

structure Member (S : Mask) where
  mask : Mask
  a : Nat
  equiv : Equivalent mask (even S)
  absent : ¬ mask a

/-- Each family has arbitrarily late reserved odd anchors. -/
theorem member_exists (S : Mask) (N : Nat) :
    ∃ s : Member S, N < s.a :=
  ⟨⟨even S,2*N+1,Equivalent.refl _,even_odd S N⟩,by change N < 2*N+1; omega⟩

/-- If T is almost contained in S, adjust finitely many slots in a
representative of S so it contains the entire chosen representative
of T, including its anchor. There is freedom to choose arbitrarily late
unused anchors in the source family. -/
theorem contain_member {S T : Mask} (h : AlmostSub T S) (t : Member T) (N : Nat) :
    ∃ s : Member S, N < s.a ∧ ∀ i, t.mask i ∨ i = t.a → s.mask i := by
  have hsub := t.equiv.1.trans (almostSub_even.mpr h)
  obtain ⟨n,hn⟩ := hsub
  obtain ⟨m,hm⟩ := t.equiv.1
  let K := n + m + t.a + N + 1
  let a := 2*K+1
  let B : Mask := fun i => even S i ∨ t.mask i ∨ i = t.a
  have ha : ¬ B a := by
    rintro (he|ht|e)
    · exact even_odd S K he
    · have hx := hm a (by unfold a K; omega) ht
      exact even_odd T K hx
    · unfold a K at e
      omega
  have hB : AlmostSub B (even S) := by
    refine ⟨n+t.a+1,?_⟩
    intro i hi h
    rcases h with h|h|h
    · exact h
    · exact hn i (by omega) h
    · omega
  exact ⟨⟨B,a,⟨hB,⟨0,fun _ _ h => .inl h⟩⟩,ha⟩,
    by change N < a; unfold a K; omega,fun i h => .inr h⟩

theorem infinitely_missing {S T : Mask} (h : ¬ AlmostSub T S)
    (s : Member S) (t : Member T) (N : Nat) :
    ∃ i, N < i ∧ t.mask i ∧ ¬ s.mask i := by
  have hn : ¬ AlmostSub t.mask s.mask := by
    intro e
    exact h (almostSub_even.mp (t.equiv.2.trans (e.trans s.equiv.1)))
  apply Classical.byContradiction
  intro he
  apply hn
  exact ⟨N+1,fun i hi ht => Classical.byContradiction fun hs => he ⟨i,by omega,ht,hs⟩⟩

end TailFamilies

open V
namespace I2
variable {j : V.{u} → V.{u}} {M} {κ lam : V.{u}} (H : I2 j M κ lam)

noncomputable def tailMember {S : Mask} (s : TailFamilies.Member S) : RankExtender lam where
  A := H.ladder
  height := rfl
  f := anchor H.embedding.restrict s.mask s.a
  good := H.start.anchorGood _ _
  crit := H.ladder.κ (mark s.a)
  rankToRank := H.ladder.J_i2 (H.start.anchorGood _ _) H.ordinal
    (H.start.critical s.absent) (H.start.anchorOrbit s.absent)

theorem tail_positive {S T : Mask} (h : TailFamilies.AlmostSub T S)
    (t : TailFamilies.Member T) (N : Nat) :
    ∃ s : TailFamilies.Member S, N < s.a ∧
      (H.tailMember t).target (H.ladder.groupedCode (H.tailMember s).good) := by
  obtain ⟨s,hs,hcontain⟩ := TailFamilies.contain_member h t N
  let B : Mask := fun i => t.mask i ∨ i = t.a
  have hB : ∀ i, t.mask i ↔ B i ∧ i ≠ t.a := by
    intro i
    exact ⟨fun hi => ⟨.inl hi,fun e => t.absent (e ▸ hi)⟩,
      fun h => h.1.elim id (fun e => False.elim (h.2 e))⟩
  obtain ⟨k,hk,e⟩ := H.start.literal (S := s.mask) (T := t.mask)
    (B := B) (.inr rfl) hB hcontain s.a
  have hbelow : Below (H.tailMember s).f (H.tailMember t).f := by
    change Below (anchor H.embedding.restrict s.mask s.a)
      (anchor H.embedding.restrict t.mask t.a)
    rw [e]
    exact (image_below (H.tailMember t).good.toMap hk.toElementary).1
  have hmem : Ult (H.tailMember t).good (derived H.ladder.height (J (H.tailMember s).good)) := by
    exact Eq.mpr (congrArg (Ult (H.tailMember t).good) (H.ladder.derived_eq (H.tailMember s).good))
      ((membership_iff H.ladder.founded (H.tailMember t).good _).mpr hbelow)
  exact ⟨s,hs,(H.ladder.groupedCode_derived_iff H.start (H.tailMember s).good
    (H.tailMember t).good).mpr hmem⟩

theorem tail_negative {S T : Mask} (h : ¬ TailFamilies.AlmostSub T S)
    (s : TailFamilies.Member S) (t : TailFamilies.Member T) :
    ¬ (H.tailMember t).target (H.ladder.groupedCode (H.tailMember s).good) := by
  intro hmem
  have hD := (H.ladder.groupedCode_derived_iff H.start (H.tailMember s).good
    (H.tailMember t).good).mp hmem
  rw [H.ladder.derived_eq (H.tailMember s).good] at hD
  have hB := (membership_iff H.ladder.founded (H.tailMember t).good _).mp hD
  exact H.start.separated _ _ (TailFamilies.infinitely_missing h s t)
    (read_ext (H.tailMember t).good.toElementary hB)

/-- At the same height, the relation on families is exactly almost
reverse inclusion. In the positive case the source critical anchor can
be arbitrarily high; in the negative case not a single cross comparison
exists. -/
theorem tail_family_order {S T : Mask} :
    TailFamilies.AlmostSub T S ↔
    ∀ t : TailFamilies.Member T, ∀ N, ∃ s : TailFamilies.Member S, N < s.a ∧
      (H.tailMember t).target (H.ladder.groupedCode (H.tailMember s).good) := by
  constructor
  · exact H.tail_positive
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨t,_⟩ := TailFamilies.member_exists T 0
    obtain ⟨s,_,he⟩ := h t 0
    exact H.tail_negative hn s t he

/-- Distinct mod-finite classes cannot share a grouped extender. -/
theorem tail_codes_separate {S T : Mask}
    (s : TailFamilies.Member S) (t : TailFamilies.Member T)
    (he : H.ladder.groupedCode (H.tailMember s).good =
      H.ladder.groupedCode (H.tailMember t).good) :
    TailFamilies.Equivalent S T := by
  have hf := (H.ladder.groupedCode_eq_iff H.start (H.tailMember s).good
    (H.tailMember t).good).mp he
  have htail : TailFamilies.Equivalent s.mask t.mask := by
    have h (i : Nat) (hi : s.a+t.a+1 ≤ i) : s.mask i ↔ t.mask i := by
      have e := congrFun hf L[mark i - 1]
      change anchor H.embedding.restrict s.mask s.a L[mark i - 1] =
        anchor H.embedding.restrict t.mask t.a L[mark i - 1] at e
      rw [H.start.jump s.mask (by omega : s.a < i),H.start.jump t.mask (by omega : t.a < i)] at e
      have e' := level_eq.mp e
      by_cases hs : s.mask i <;> by_cases ht : t.mask i <;> simp_all
      all_goals omega
    exact ⟨⟨_,fun i hi => (h i hi).mp⟩,⟨_,fun i hi => (h i hi).mpr⟩⟩
  have q := s.equiv.symm.trans (htail.trans t.equiv)
  exact ⟨TailFamilies.almostSub_even.mp q.1,TailFamilies.almostSub_even.mp q.2⟩

end I2
end Mitchell
