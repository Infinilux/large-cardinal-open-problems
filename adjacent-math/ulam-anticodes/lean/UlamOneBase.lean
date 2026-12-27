
import UlamExtremal

namespace UlamEndpoint
open Finset

abbrev Edge (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}

def hit {n : Nat} (e : Edge n) (a : Fin n) : Prop := e.val.1=a ∨ e.val.2=a

def inv {n : Nat} (u : Perm n) (e : Edge n) : Prop := u e.val.2 < u e.val.1

def star {n : Nat} (E : Edge n → Prop) (a : Fin n) : Prop :=
  ∀ e, E e → hit e a

def multi {n : Nat} (E : Edge n → Prop) : Prop :=
  ∃ e f, E e ∧ E f ∧ e≠f

def diff {n : Nat} (E F : Edge n → Prop) (e : Edge n) : Prop := ¬ (E e ↔ F e)

theorem diff_symm {n : Nat} (E F : Edge n → Prop) : diff E F = diff F E := by
  funext e
  apply propext
  exact not_congr Iff.comm

def edge {n : Nat} (a b : Fin n) (h : a<b) : Edge n := ⟨(a,b),h⟩

theorem hit2_unique {n : Nat} {e f : Edge n} {a b : Fin n}
    (hab : a≠b) (hea : hit e a) (heb : hit e b) (hfa : hit f a) (hfb : hit f b) :
    e=f := by
  rcases e with ⟨⟨x,y⟩,hxy⟩
  rcases f with ⟨⟨u,v⟩,huv⟩
  simp only [hit] at hea heb hfa hfb
  apply Subtype.ext
  dsimp at hxy huv ⊢
  rcases hea with he|he <;> rcases heb with he'|he' <;>
  rcases hfa with hf|hf <;> rcases hfb with hf'|hf' <;> simp_all <;> omega

theorem distinct_edges_center {n : Nat} {E : Edge n → Prop} (hm : multi E)
    {a b : Fin n} (ha : star E a) (hb : star E b) : a=b := by
  by_contra hne
  obtain ⟨e,f,he,hf,hn⟩ := hm
  exact hn (hit2_unique hne (ha e he) (hb e he) (ha f hf) (hb f hf))

theorem no_three_hits {n : Nat} {e : Edge n} {a b c : Fin n}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (ha : hit e a) (hb : hit e b) (hc : hit e c) :
    False := by
  rcases e with ⟨⟨x,y⟩,hxy⟩
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;> simp_all

theorem sameOrder_iff_inv {n : Nat} (u v : Perm n) (K : Finset (Fin n)) :
    SameOrderOn u v K ↔ ∀ e : Edge n, e.val.1∈K → e.val.2∈K → (inv u e ↔ inv v e) := by
  constructor
  · intro h e ha hb
    exact h _ hb _ ha
  · intro h a ha b hb
    rcases lt_trichotomy a b with hab|rfl|hab
    · have he := h (edge a b hab) ha hb
      exact (le_iff_lt_iff (v := u) (a := a) (b := b) (ne_of_lt hab)).symm.trans
        (not_lt.symm.trans ((not_congr he).trans (not_lt.trans
          (le_iff_lt_iff (v := v) (a := a) (b := b) (ne_of_lt hab)))))
    · simp
    · exact h (edge b a hab) hb ha
where
  le_iff_lt_iff {n : Nat} {v : Perm n} {a b : Fin n} (h : a≠b) :
      (v a ≤ v b) ↔ v a < v b :=
    ⟨fun hn => lt_of_le_of_ne hn (fun he => h (v.injective he)),le_of_lt⟩

theorem sameOrder_del_iff {n : Nat} (u v : Perm n) (a : Fin n) :
    SameOrderOn u v ({a} : Finset (Fin n))ᶜ ↔ star (diff (inv u) (inv v)) a := by
  classical
  rw [sameOrder_iff_inv]
  simp only [Finset.mem_compl,Finset.mem_singleton,star,diff,hit]
  constructor
  · intro h e hne
    by_contra hh
    exact hne (h e (fun he => hh (Or.inl he)) (fun he => hh (Or.inr he)))
  · intro h e ha hb
    by_contra hne
    rcases h e hne with hh|hh
    · exact ha hh
    · exact hb hh

theorem ulam_one_iff {n : Nat} (hn : 2≤n) (u v : Perm n) :
    ulam u v ≤ 1 ↔ ∃ a : Fin n, star (diff (inv u) (inv v)) a := by
  classical
  have he : ulam u v ≤ 1 ↔ n-1 ≤ commonLength u v := by unfold ulam; omega
  rw [he,le_commonLength_iff (by omega : 0<n-1)]
  constructor
  · rintro ⟨K,hcard,hord⟩
    by_cases hu : K=univ
    · refine ⟨⟨0,by omega⟩,(sameOrder_del_iff u v _).mp ?_⟩
      intro a ha b hb
      exact hord a (by simp [hu]) b (by simp [hu])
    · have hcon : ∃ a : Fin n, a∉K := by
        by_contra hh
        exact hu (Finset.eq_univ_iff_forall.mpr fun a => by_contra (fun ha => hh ⟨a,ha⟩))
      obtain ⟨a,ha⟩ := hcon
      have hsub : K ⊆ ({a} : Finset (Fin n))ᶜ := by
        intro b hb
        simpa using fun h : b=a => ha (h ▸ hb)
      have heq := Finset.eq_of_subset_of_card_le hsub (by simpa [Finset.card_compl] using hcard)
      exact ⟨a,(sameOrder_del_iff u v _).mp (heq ▸ hord)⟩
  · rintro ⟨a,h⟩
    refine ⟨({a} : Finset (Fin n))ᶜ,by simp [Finset.card_compl],(sameOrder_del_iff u v a).mpr h⟩
def rel {n : Nat} (o p : Perm n) : Perm n := o.symm.trans p

theorem rel_self {n : Nat} (o : Perm n) : rel o o = Equiv.refl _ := o.symm_trans_self

theorem rel_inj {n : Nat} (o : Perm n) : Function.Injective (rel o) := by
  intro a b h
  apply Equiv.ext
  intro x
  have hh := congrArg (fun p : Perm n => p (o x)) h
  simpa [rel] using hh

theorem star_rel_iff {n : Nat} (o p q : Perm n) (a : Fin n) :
    star (diff (inv (rel o p)) (inv (rel o q))) (o a) ↔
      star (diff (inv p) (inv q)) a := by
  rw [← sameOrder_del_iff, ← sameOrder_del_iff]
  constructor
  · intro h x hx y hy
    have hx' : o x ∈ ({o a} : Finset (Fin n))ᶜ := by simpa using hx
    have hy' : o y ∈ ({o a} : Finset (Fin n))ᶜ := by simpa using hy
    simpa [rel] using h (o x) hx' (o y) hy'
  · intro h x hx y hy
    have hx' : o.symm x ∈ ({a} : Finset (Fin n))ᶜ := by
      simpa only [Finset.mem_compl, Finset.mem_singleton, Equiv.symm_apply_eq] using hx
    have hy' : o.symm y ∈ ({a} : Finset (Fin n))ᶜ := by
      simpa only [Finset.mem_compl, Finset.mem_singleton, Equiv.symm_apply_eq] using hy
    exact h (o.symm x) hx' (o.symm y) hy'

theorem no_inv_id {n : Nat} (e : Edge n) : ¬ inv (Equiv.refl _) e :=
  not_lt_of_ge e.prop.le

theorem inv_id_eq {n : Nat} (u : Perm n) : diff (inv (Equiv.refl _)) (inv u) = inv u := by
  funext e
  apply propext
  simp [diff,no_inv_id e]

theorem eq_of_inv_eq {n : Nat} {u v : Perm n} (he : inv u=inv v) : u=v := by
  have h := (sameOrder_iff_inv u v univ).mpr (by intro e _ _; rw [he])
  let E : Fin n ≃o Fin n :=
    { toEquiv := u.symm.trans v
      map_rel_iff' := by
        intro a b
        change v (u.symm a) ≤ v (u.symm b) ↔ a≤b
        rw [← not_lt,← not_lt]
        have he := h (u.symm b) (by simp) (u.symm a) (by simp)
        simpa using (not_congr he).symm }
  have hh : E = OrderIso.refl _ := Subsingleton.elim _ _
  apply Equiv.ext
  intro a
  have hh' := congrArg (fun e : Fin n ≃o Fin n => e (u a)) hh
  change v (u.symm (u a)) = u a at hh'
  simpa using hh'.symm

theorem inv_chain {n : Nat} {u : Perm n} {a b c : Fin n} (hab : a<b) (hbc : b<c) :
    inv u (edge a b hab) → inv u (edge b c hbc) → inv u (edge a c (hab.trans hbc)) :=
  fun h₁ h₂ => lt_trans h₂ h₁

theorem inv_split {n : Nat} {u : Perm n} {a b c : Fin n} (hab : a<b) (hbc : b<c) :
    inv u (edge a c (hab.trans hbc)) → inv u (edge a b hab) ∨ inv u (edge b c hbc) := by
  intro h
  by_cases hh : inv u (edge a b hab)
  · exact Or.inl hh
  · exact Or.inr (h.trans_le (le_of_not_gt hh))

theorem no_middle_center {n : Nat} {u : Perm n} {a b c : Fin n}
    (hab : a<b) (hbc : b<c) (hs : star (inv u) b) (hi : inv u (edge a b hab))
    (hj : inv u (edge b c hbc)) : False := by
  have h := hs _ (inv_chain hab hbc hi hj)
  exact h.elim (ne_of_lt hab) (ne_of_gt hbc)

/-- If there is only one inverted pair, its endpoints are consecutive. -/
theorem single_inv_adjacent {n : Nat} {u : Perm n} {a b : Fin n} (hab : a<b)
    (he : inv u (edge a b hab)) (hs : ¬ multi (inv u)) : b.val=a.val+1 := by
  have hab' : a.val<b.val := hab
  by_contra hh
  let x : Fin n := ⟨a.val+1,by have := b.isLt; omega⟩
  have hax : a<x := by change a.val<a.val+1; omega
  have hxb : x<b := by change a.val+1<b.val; omega
  rcases inv_split hax hxb he with h|h
  · refine hs ⟨edge a b hab,edge a x hax,he,h,?_⟩
    exact fun eq => (ne_of_gt hxb) (congrArg (fun e : Edge n => e.val.2) eq)
  · refine hs ⟨edge a b hab,edge x b hxb,he,h,?_⟩
    exact fun eq => (ne_of_lt hax) (congrArg (fun e : Edge n => e.val.1) eq)

#print axioms ulam_one_iff
end UlamEndpoint

