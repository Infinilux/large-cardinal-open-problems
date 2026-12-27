
import UlamOneStars

namespace UlamEndpoint
open Finset

def fork {n : Nat} (a b c : Fin n) (e : Edge n) : Prop :=
  hit e a ∧ (hit e b ∨ hit e c)

theorem fork_swap {n : Nat} (a b c : Fin n) : fork a b c = fork a c b := by
  funext e
  apply propext
  simp only [fork,or_comm]

theorem fork_center {n : Nat} (a b c : Fin n) : star (fork a b c) a := fun _ h => h.1

theorem fork_multi {n : Nat} {a b c : Fin n} (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    multi (fork a b c) := by
  refine ⟨edgeOf a b hab,edgeOf a c hac,
    ⟨edgeOf_hit1 hab,Or.inl (edgeOf_hit2 hab)⟩,
    ⟨edgeOf_hit1 hac,Or.inr (edgeOf_hit2 hac)⟩,?_⟩
  intro he
  exact no_three_hits hab hac hbc (edgeOf_hit1 hab) (edgeOf_hit2 hab)
    (he.symm ▸ edgeOf_hit2 hac)

theorem fork_aux_eq {n : Nat} {a b c d : Fin n} (hab : a≠b) (hac : a≠c)
    (hbc : b≠c) (had : a≠d) (h : fork a b c = fork a b d) : c=d := by
  have hyes : fork a b c (edgeOf a c hac) := ⟨edgeOf_hit1 hac,Or.inr (edgeOf_hit2 hac)⟩
  rw [h] at hyes
  rcases hyes.2 with hb|hd
  · exact (no_three_hits hab hac hbc (edgeOf_hit1 hac) hb (edgeOf_hit2 hac)).elim
  · by_contra hne
    exact no_three_hits hac had hne (edgeOf_hit1 hac) (edgeOf_hit2 hac) hd

/-- The two-center star pattern on permutation inversions forces the
third vertex to lie between the two centers, with no intervening vertex. -/
theorem pattern_consecutive {n : Nat} {p q : Perm n} {a b c : Fin n} (hab : a<b)
    (hac : a≠c) (hbc : b≠c) (hp : inv p = fork a b c) (hq : inv q = fork b a c) :
    c.val=a.val+1 ∧ b.val=c.val+1 := by
  have haC : star (inv p) a := hp.symm ▸ fork_center a b c
  have hbC : star (inv q) b := hq.symm ▸ fork_center b a c
  have hac' : a<c := by
    by_contra hh
    have hca : c<a := lt_of_le_of_ne (le_of_not_gt hh) hac.symm
    exact no_middle_center hca hab haC
      (by rw [hp]; exact ⟨Or.inr rfl,Or.inr (Or.inl rfl)⟩)
      (by rw [hp]; exact ⟨Or.inl rfl,Or.inl (Or.inr rfl)⟩)
  have hcb : c<b := by
    by_contra hh
    have hbc' : b<c := lt_of_le_of_ne (le_of_not_gt hh) hbc
    exact no_middle_center hab hbc' hbC
      (by rw [hq]; exact ⟨Or.inr rfl,Or.inl (Or.inl rfl)⟩)
      (by rw [hq]; exact ⟨Or.inl rfl,Or.inr (Or.inr rfl)⟩)
  have hab' : a.val<b.val := hab
  have hac'' : a.val<c.val := hac'
  have hcb' : c.val<b.val := hcb
  constructor
  · by_contra h
    let x : Fin n := ⟨a.val+1,by have := c.isLt; omega⟩
    have hax : a<x := by change a.val<a.val+1; omega
    have hxc : x<c := by change a.val+1<c.val; omega
    have hxb := hxc.trans hcb
    have h0 : inv p (edge a b hab) := by rw [hp]; exact ⟨Or.inl rfl,Or.inl (Or.inr rfl)⟩
    rcases inv_split hax hxb h0 with hh|hh
    · rw [hp] at hh
      rcases hh.2 with he|he
      · exact he.elim (ne_of_lt hab) (ne_of_lt hxb)
      · exact he.elim hac (ne_of_lt hxc)
    · have hhit := haC _ hh
      exact hhit.elim (ne_of_gt hax) (ne_of_gt hab)
  · by_contra h
    let x : Fin n := ⟨c.val+1,by have := b.isLt; omega⟩
    have hcx : c<x := by change c.val<c.val+1; omega
    have hxb : x<b := by change c.val+1<b.val; omega
    have hax := hac'.trans hcx
    have h0 : inv q (edge a b hab) := by rw [hq]; exact ⟨Or.inr rfl,Or.inl (Or.inl rfl)⟩
    rcases inv_split hax hxb h0 with hh|hh
    · exact (hbC _ hh).elim (ne_of_lt hab) (ne_of_lt hxb)
    · rw [hq] at hh
      rcases hh.2 with he|he
      · exact he.elim (ne_of_gt hax) (ne_of_gt hab)
      · exact he.elim (ne_of_gt hcx) hbc

theorem fork_diff_center {n : Nat} {a b c : Fin n} :
    star (diff (fork a b c) (fork b a c)) c := by
  intro e h
  by_contra hnc
  apply h
  simp [fork,hnc,and_comm]

theorem no_other_inversions {n : Nat} {p q v : Perm n} {a b c : Fin n}
    (hac : c.val=a.val+1) (hcb : b.val=c.val+1)
    (hp : inv p=fork a b c) (hq : inv q=fork b a c)
    (hv : ∃ d, star (inv v) d)
    (hvp : ∃ z, star (diff (inv p) (inv v)) z)
    (hvq : ∃ z, star (diff (inv q) (inv v)) z) :
    v=Equiv.refl _ ∨ v=p ∨ v=q := by
  classical
  have hac' : a<c := by change a.val<c.val; omega
  have hcb' : c<b := by change c.val<b.val; omega
  have hab : a<b := hac'.trans hcb'
  have hpa : star (inv p) a := hp.symm ▸ fork_center a b c
  have hqb : star (inv q) b := hq.symm ▸ fork_center b a c
  have hpM : multi (inv p) := hp.symm ▸ fork_multi (ne_of_lt hab) (ne_of_lt hac') (ne_of_gt hcb')
  have hqM : multi (inv q) := hq.symm ▸ fork_multi (ne_of_gt hab) (ne_of_gt hcb') (ne_of_lt hac')
  obtain ⟨z₁,hz₁⟩ := hvp
  obtain ⟨z₂,hz₂⟩ := hvq
  by_cases hm : multi (inv v)
  · obtain ⟨d,hd⟩ := hv
    by_cases hda : d=a
    · subst d
      rw [diff_symm] at hz₂
      obtain ⟨hza,hzb,hve,hqe⟩ :=
        two_center_pattern hm hqM (ne_of_lt hab) hd hqb hz₂
      have hq' : inv q = fork b a z₂ := by funext e; exact propext (hqe e)
      have hcz := fork_aux_eq (ne_of_gt hab) (ne_of_gt hcb') (ne_of_lt hac') hzb (hq.symm.trans hq')
      right; left
      apply eq_of_inv_eq
      rw [hp,hcz]
      funext e
      exact propext (hve e)
    · by_cases hdb : d=b
      · subst d
        obtain ⟨hza,hzb,hpe,hve⟩ :=
          two_center_pattern hpM hm (ne_of_lt hab) hpa hd hz₁
        have hp' : inv p = fork a b z₁ := by funext e; exact propext (hpe e)
        have hcz := fork_aux_eq (ne_of_lt hab) (ne_of_lt hac') (ne_of_gt hcb') hza (hp.symm.trans hp')
        right; right
        apply eq_of_inv_eq
        rw [hq,hcz]
        funext e
        exact propext (hve e)
      · exfalso
        obtain ⟨_,_,hpe,hve⟩ :=
          two_center_pattern hpM hm (Ne.symm hda) hpa hd hz₁
        obtain ⟨_,_,hqe,hve'⟩ :=
          two_center_pattern hqM hm (Ne.symm hdb) hqb hd hz₂
        have hpc : inv p (edgeOf a d (Ne.symm hda)) :=
          (hpe _).mpr ⟨edgeOf_hit1 (Ne.symm hda),Or.inl (edgeOf_hit2 (Ne.symm hda))⟩
        have hdc : d=c := by
          rw [hp] at hpc
          rcases hpc.2 with hh|hh
          · exact (no_three_hits (ne_of_lt hab) (Ne.symm hda) (Ne.symm hdb)
              (edgeOf_hit1 (Ne.symm hda)) hh (edgeOf_hit2 (Ne.symm hda))).elim
          · rcases (hit_edgeOf (Ne.symm hda)).mp hh with hh|hh
            · exact ((ne_of_lt hac') hh).elim
            · exact hh
        subst d
        exact no_middle_center hac' hcb' hd
          ((hve _).mpr ⟨Or.inr rfl,Or.inl (Or.inl rfl)⟩)
          ((hve' _).mpr ⟨Or.inl rfl,Or.inl (Or.inr rfl)⟩)
  · left
    apply eq_of_inv_eq
    funext e
    apply propext
    apply iff_of_false _ (no_inv_id e)
    intro he
    have ha := singleton_hits_center hpM hpa hm hz₁ e he
    have hb := singleton_hits_center hqM hqb hm hz₂ e he
    have ee : e=edge a b hab := hit2_unique (ne_of_lt hab) ha hb (Or.inl rfl) (Or.inr rfl)
    have h := single_inv_adjacent hab (ee ▸ he) hm
    omega

#print axioms no_other_inversions
end UlamEndpoint

