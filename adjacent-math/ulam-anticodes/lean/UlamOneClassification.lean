
import UlamOneGeometry

namespace UlamEndpoint
open Finset

/-- Relative to the order o, the three consecutive ranks a,c,b are
cyclically rotated. The two displayed inversion patterns specify every
pairwise comparison, including all comparisons outside the block. -/
def CycleTriple {n : Nat} (S : Finset (Perm n)) : Prop :=
  ∃ o p q : Perm n, ∃ a c b : Fin n,
    c.val=a.val+1 ∧ b.val=c.val+1 ∧ inv (rel o p)=fork a b c ∧
      inv (rel o q)=fork b a c ∧ S={o,p,q}

theorem triple_of_stars {n : Nat} (hn : 2≤n) (M : Finset (Perm n))
    (hId : Equiv.refl _∈M) (hpair : ∀ p∈M, ∀ q∈M, ∃ a, star (diff (inv p) (inv q)) a)
    (hno : ¬ ∃ a, ∀ p∈M, star (inv p) a) :
    ∃ p q : Perm n, ∃ a c b : Fin n,
      c.val=a.val+1 ∧ b.val=c.val+1 ∧ inv p=fork a b c ∧
        inv q=fork b a c ∧ M={Equiv.refl _,p,q} := by
  classical
  have hsingle (u : Perm n) (hu : u∈M) : ∃ a, star (inv u) a := by
    obtain ⟨a,ha⟩ := hpair (Equiv.refl _) hId u hu
    exact ⟨a,inv_id_eq u ▸ ha⟩
  obtain ⟨p,hp,hmP⟩ : ∃ p∈M, multi (inv p) := by
    by_contra hh
    exact hno (all_small_common_center (by omega) M (fun q hq hmulti => hh ⟨q,hq,hmulti⟩) hpair)
  obtain ⟨a,ha⟩ := hsingle p hp
  obtain ⟨q,hq,hqa⟩ : ∃ q∈M, ¬star (inv q) a := by
    by_contra hh
    exact hno ⟨a,fun q hq => by_contra (fun h' => hh ⟨q,hq,h'⟩)⟩
  obtain ⟨w,hw⟩ := hpair p hp q hq
  have hmQ : multi (inv q) := by
    by_contra hsmall
    exact hqa (singleton_hits_center hmP ha hsmall hw)
  obtain ⟨b,hb⟩ := hsingle q hq
  have hab : a≠b := fun he => hqa (he.symm ▸ hb)
  have finish (p q : Perm n) (hp : p∈M) (hq : q∈M) {a b c : Fin n} (hab : a<b)
      (hac : a≠c) (hbc : b≠c) (hP : inv p=fork a b c) (hQ : inv q=fork b a c) :
      ∃ p q : Perm n, ∃ a c b : Fin n,
        c.val=a.val+1 ∧ b.val=c.val+1 ∧ inv p=fork a b c ∧
          inv q=fork b a c ∧ M={Equiv.refl _,p,q} := by
    obtain ⟨h1,h2⟩ := pattern_consecutive hab hac hbc hP hQ
    refine ⟨p,q,a,c,b,h1,h2,hP,hQ,?_⟩
    ext v
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun hv => no_other_inversions h1 h2 hP hQ (hsingle v hv)
      (hpair p hp v hv) (hpair q hq v hv),fun hh => by
      rcases hh with rfl|rfl|rfl
      · exact hId
      · exact hp
      · exact hq⟩
  obtain ⟨hac,hbc,hPe,hQe⟩ := two_center_pattern hmP hmQ hab ha hb hw
  have hP : inv p=fork a b w := by funext e; exact propext (hPe e)
  have hQ : inv q=fork b a w := by funext e; exact propext (hQe e)
  rcases lt_or_gt_of_ne hab with hh|hh
  · exact finish p q hp hq hh hac hbc hP hQ
  · exact finish q p hq hp hh hbc hac hQ hP

theorem one_classification_forward {n : Nat} (hn : 2≤n) (S : Finset (Perm n))
    (ha : Anticode 1 S) (ho : OutsideLifted 1 S) : CycleTriple S := by
  classical
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨o,hoi,_⟩ := ho {i} (Equiv.refl _) 0 (by simp)
  let M := S.image (rel o)
  have hId : Equiv.refl _∈M := Finset.mem_image.mpr ⟨o,hoi,rel_self o⟩
  have hpair : ∀ p∈M, ∀ q∈M, ∃ a, star (diff (inv p) (inv q)) a := by
    intro p hp q hq
    obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨a,ha'⟩ := (ulam_one_iff hn p' q').mp (ha p' hp' q' hq')
    exact ⟨o a,(star_rel_iff o p' q' a).mpr ha'⟩
  have hno : ¬ ∃ a, ∀ p∈M, star (inv p) a := by
    rintro ⟨a,h⟩
    obtain ⟨q,hq,hqno⟩ := ho {o.symm a} o 0 (by simp)
    apply hqno
    rw [lifted_zero_iff,sameOrder_del_iff,← star_rel_iff o]
    simp only [Equiv.apply_symm_apply,rel_self,inv_id_eq]
    exact h (rel o q) (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
  obtain ⟨p,q,a,c,b,h1,h2,hP,hQ,hM⟩ := triple_of_stars hn M hId hpair hno
  have hpM : p∈M := by simp [hM]
  have hqM : q∈M := by simp [hM]
  obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp hpM
  obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp hqM
  refine ⟨o,p',q',a,c,b,h1,h2,hP,hQ,?_⟩
  ext u
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hu
    have huM : rel o u∈M := Finset.mem_image.mpr ⟨u,hu,rfl⟩
    rw [hM,←rel_self o] at huM
    simpa only [Finset.mem_insert,Finset.mem_singleton,(rel_inj o).eq_iff] using huM
  · rintro (rfl|rfl|rfl)
    · exact hoi
    · exact hp'
    · exact hq'

theorem normalized_triple_stars {n : Nat} {p q : Perm n} {a b c : Fin n}
    (hp : inv p=fork a b c) (hq : inv q=fork b a c)
    (v w : Perm n) (hv : v=Equiv.refl _ ∨ v=p ∨ v=q) (hw : w=Equiv.refl _ ∨ w=p ∨ w=q) :
    ∃ d, star (diff (inv v) (inv w)) d := by
  have self (u : Perm n) : star (diff (inv u) (inv u)) a := fun _ h => (h Iff.rfl).elim
  have hP : star (diff (inv (Equiv.refl _)) (inv p)) a := by rw [inv_id_eq,hp]; exact fork_center a b c
  have hQ : star (diff (inv (Equiv.refl _)) (inv q)) b := by rw [inv_id_eq,hq]; exact fork_center b a c
  have hpq : star (diff (inv p) (inv q)) c := by rw [hp,hq]; exact fork_diff_center
  rcases hv with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl
  · exact ⟨a,self _⟩
  · exact ⟨a,hP⟩
  · exact ⟨b,hQ⟩
  · exact ⟨a,diff_symm _ _ ▸ hP⟩
  · exact ⟨a,self _⟩
  · exact ⟨c,hpq⟩
  · exact ⟨b,diff_symm _ _ ▸ hQ⟩
  · exact ⟨c,diff_symm _ _ ▸ hpq⟩
  · exact ⟨a,self _⟩

theorem one_classification {n : Nat} (hn : 2≤n) (S : Finset (Perm n)) :
    (Anticode 1 S ∧ OutsideLifted 1 S) ↔ CycleTriple S := by
  classical
  constructor
  · rintro ⟨ha,ho⟩
    exact one_classification_forward hn S ha ho
  · rintro ⟨o,p,q,a,c,b,hac,hcb,hP,hQ,rfl⟩
    have hac' : a<c := by change a.val<c.val; omega
    have hcb' : c<b := by change c.val<b.val; omega
    have hab := hac'.trans hcb'
    constructor
    · intro u hu v hv
      have hmu : rel o u=Equiv.refl _ ∨ rel o u=rel o p ∨ rel o u=rel o q := by
        simpa only [Finset.mem_insert,Finset.mem_singleton,←rel_self o,(rel_inj o).eq_iff] using hu
      have hmv : rel o v=Equiv.refl _ ∨ rel o v=rel o p ∨ rel o v=rel o q := by
        simpa only [Finset.mem_insert,Finset.mem_singleton,←rel_self o,(rel_inj o).eq_iff] using hv
      obtain ⟨d,hd⟩ := normalized_triple_stars hP hQ _ _ hmu hmv
      refine (ulam_one_iff hn _ _).mpr ⟨o.symm d,(star_rel_iff o u v _).mp ?_⟩
      simpa using hd
    · intro free center r hr
      have hz : r=0 := by omega
      subst r
      have hfree : free.card=1 := by omega
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hfree
      by_contra hall
      have hkeep (u : Perm n) (hu : u∈({o,p,q} : Finset (Perm n))) :
          SameOrderOn center u ({x} : Finset (Fin n))ᶜ :=
        lifted_zero_iff.mp (by_contra fun hx => hall ⟨u,hu,hx⟩)
      have hcommon (u : Perm n) (hu : u∈({o,p,q} : Finset (Perm n))) :
          star (inv (rel o u)) (o x) := by
        have hs : SameOrderOn o u ({x} : Finset (Fin n))ᶜ :=
          fun a ha b hb => ((hkeep o (by simp)) a ha b hb).symm.trans ((hkeep u hu) a ha b hb)
        have hh := (star_rel_iff o o u x).mpr ((sameOrder_del_iff o u x).mp hs)
        simpa only [rel_self,inv_id_eq] using hh
      have hpa : star (inv (rel o p)) a := hP.symm ▸ fork_center a b c
      have hqb : star (inv (rel o q)) b := hQ.symm ▸ fork_center b a c
      have hMp : multi (inv (rel o p)) := hP.symm ▸
        fork_multi (ne_of_lt hab) (ne_of_lt hac') (ne_of_gt hcb')
      have hMq : multi (inv (rel o q)) := hQ.symm ▸
        fork_multi (ne_of_gt hab) (ne_of_gt hcb') (ne_of_lt hac')
      have hpx := distinct_edges_center hMp hpa (hcommon p (by simp))
      have hqx := distinct_edges_center hMq hqb (hcommon q (by simp))
      exact (ne_of_lt hab) (hpx.trans hqx.symm)

#print axioms one_classification
end UlamEndpoint

