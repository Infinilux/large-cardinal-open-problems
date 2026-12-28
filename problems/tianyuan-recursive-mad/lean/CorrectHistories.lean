import History
import Mathlib.Data.List.GetD

noncomputable section
open Set Function Encodable Denumerable

namespace RecursiveMAD

abbrev History := List (Option Cert)
def hist (e : ℕ) : History := ofNat History e
def idx (e : ℕ) : ℕ := (hist e).length-1
def entry (e j : ℕ) : Option Cert := (hist e).getD j none

theorem hist_prim : Primrec hist := Primrec.ofNat _
theorem idx_prim : Primrec idx := Primrec.nat_sub.comp (Primrec.list_length.comp hist_prim) (Primrec.const 1)
theorem entry_prim : Primrec₂ entry := (Primrec.list_getD none).comp (hist_prim.comp Primrec.fst) Primrec.snd

def Shape (e : ℕ) : Prop := 0<(hist e).length ∧ entry e (idx e)=none

theorem shape_prim : PrimrecPred Shape :=
  (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp hist_prim)).and
    (Primrec.eq.comp (entry_prim.comp Primrec.id idx_prim) (Primrec.const none))

def entryAt (j : ℕ) (c : Option Cert) (n s : ℕ) : Prop :=
  (c=none ∧ W j n s) ∨ (c≠none ∧ certAt (W j) (c.getD (0,[])) n)

theorem entryAt_prim : PrimrecPred (fun a : ℕ×Option Cert×ℕ×ℕ => entryAt a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have hc : Primrec (fun a : ℕ×Option Cert×ℕ×ℕ => a.2.1) := Primrec.fst.comp Primrec.snd
  have hnone := Primrec.eq.comp hc (Primrec.const none)
  apply PrimrecPred.or
  · exact hnone.and (W_prim.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
  · exact hnone.not.and ((certAt_prim W_prim).comp (Primrec.fst.pair
      ((Primrec.option_getD.comp hc (Primrec.const (0,[]))).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))

def PTest (e n s : ℕ) : Prop :=
  Shape e ∧ ∀ j<(hist e).length, entryAt j (entry e j) n s

theorem PTest_prim : PrimrecPred (fun a : ℕ×ℕ×ℕ => PTest a.1 a.2.1 a.2.2) := by
  apply PrimrecPred.and (shape_prim.comp Primrec.fst)
  apply prim_all (P := fun a : (ℕ×ℕ×ℕ)×ℕ => entryAt a.2 (entry a.1.1 a.2) a.1.2.1 a.1.2.2)
    (Primrec.list_length.comp (hist_prim.comp Primrec.fst))
  exact entryAt_prim.comp (Primrec.snd.pair ((entry_prim.comp
      (Primrec.fst.comp Primrec.fst) Primrec.snd).pair (Primrec.snd.comp Primrec.fst)))

instance (e n s : ℕ) : Decidable (PTest e n s) := by
  unfold PTest Shape entryAt certAt firstWitness
  infer_instance

def PTrue (e : ℕ) : Prop := ∀ n,∃ s,PTest e n s

def EntryCorrect (j : ℕ) (c : Option Cert) : Prop :=
  match c with
  | none => Valid j
  | some d => CertValid (W j) d

theorem common_bound {P : ℕ→ℕ→Prop} (hm : ∀ j s t, s≤t→P j s→P j t) :
    ∀ l, (∀ j<l,∃ s,P j s) → ∃ s,∀ j<l,P j s := by
  intro l
  induction l with
  | zero => intro _; exact ⟨0,fun j hj=>False.elim (Nat.not_lt_zero _ hj)⟩
  | succ l ih =>
    intro h
    obtain ⟨s,hs⟩ := ih (fun j hj=>h j (hj.trans (Nat.lt_succ_self _)))
    obtain ⟨t,ht⟩ := h l (Nat.lt_succ_self _)
    refine ⟨max s t,fun j hj=>?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · exact hm _ _ _ (le_max_left _ _) (hs j hj)
    · exact hm _ _ _ (le_max_right _ _) ht

theorem ptrue_iff (e : ℕ) :
    PTrue e ↔ Shape e ∧ ∀ j<(hist e).length, EntryCorrect j (entry e j) := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := h 0
    refine ⟨hs.1,?_⟩
    intro j hj
    cases he : entry e j with
    | none =>
      intro n
      obtain ⟨t,ht⟩ := h n
      exact ⟨t,by simpa [entryAt,he] using ht.2 j hj⟩
    | some c =>
      intro t
      obtain ⟨s,hs⟩ := h t
      simpa [entryAt,he] using hs.2 j hj
  · rintro ⟨hs,h⟩ n
    have hx (j : ℕ) (hj : j<(hist e).length) : ∃ s,entryAt j (entry e j) n s := by
      have hh := h j hj
      cases he : entry e j with
      | none =>
        have hv : Valid j := by simpa [EntryCorrect,he] using hh
        obtain ⟨s,h⟩ := hv n
        exact ⟨s,by simp [entryAt,h]⟩
      | some c =>
        have hv : CertValid (W j) c := by simpa [EntryCorrect,he] using hh
        exact ⟨0,by simp [entryAt,hv n]⟩
    have hm (j s t : ℕ) (hst : s≤t) : entryAt j (entry e j) n s → entryAt j (entry e j) n t := by
      cases he : entry e j with
      | none =>
        simpa [entryAt,he] using (W_mono (i := j) (n := n) hst)
      | some c => simp [entryAt]
    obtain ⟨s,hs'⟩ := common_bound hm _ hx
    exact ⟨s,hs,hs'⟩

theorem ptrue_len {e : ℕ} (he : PTrue e) : (hist e).length=idx e+1 := by
  have := (ptrue_iff e).mp he |>.1.1
  unfold idx
  omega

theorem ptrue_idx {e : ℕ} (he : PTrue e) : Valid (idx e) := by
  obtain ⟨hs,h⟩ := (ptrue_iff e).mp he
  have hlt : idx e<(hist e).length := by rw [ptrue_len he]; exact Nat.lt_succ_self _
  simpa [hs.2,EntryCorrect] using h _ hlt

theorem ptrue_entry {e j : ℕ} (he : PTrue e) (hj : j ≤ idx e) :
    entry e j=none ↔ Valid j := by
  have hlt : j<(hist e).length := by rw [ptrue_len he]; omega
  have h := (ptrue_iff e).mp he |>.2 j hlt
  cases hj' : entry e j with
  | none => exact ⟨fun _=>by simpa [EntryCorrect,hj'] using h,fun _=>rfl⟩
  | some c =>
    have hc : CertValid (W j) c := by simpa [EntryCorrect,hj'] using h
    exact ⟨by simp,fun hV => False.elim (cert_fail hc hV)⟩

theorem unique_correct_entry {j : ℕ} {c c' : Option Cert}
    (h : EntryCorrect j c) (h' : EntryCorrect j c') : c=c' := by
  cases c <;> cases c'
  · rfl
  · exact False.elim (cert_fail h' h)
  · exact False.elim (cert_fail h h')
  · exact congrArg some (cert_unique h h')

theorem ptrue_unique {e f : ℕ} (he : PTrue e) (hf : PTrue f) (hh : idx e=idx f) : e=f := by
  have hl : (hist e).length=(hist f).length := by rw [ptrue_len he,ptrue_len hf,hh]
  have heq : hist e=hist f := by
    apply List.ext_getElem hl
    intro j hj hj'
    have h₁ := (ptrue_iff e).mp he |>.2 j hj
    have h₂ := (ptrue_iff f).mp hf |>.2 j hj'
    have hc := unique_correct_entry h₁ h₂
    simpa [entry,List.getD_getElem?,hj,hj'] using hc
  simpa [hist] using congrArg encode heq

theorem ptrue_exists {i : ℕ} (hi : Valid i) : ∃ e, PTrue e ∧ idx e=i := by
  classical
  let l : History := List.ofFn (fun j : Fin (i+1) =>
    if h : Valid j then none else some (cert_exists h).choose)
  let e := encode l
  have he : hist e=l := ofNat_encode _
  have hl : (hist e).length=i+1 := by simp [he,l]
  have hi' : idx e=i := by simp [idx,hl]
  refine ⟨e,(ptrue_iff e).mpr ⟨⟨by omega,?_⟩,?_⟩,hi'⟩
  · rw [entry,he,hi']
    have hlt : i<l.length := by simp [l]
    rw [List.getD_eq_getElem l none hlt]
    change (List.ofFn _)[i] = none
    rw [List.getElem_ofFn]
    simp [hi]
  · intro j hj
    have hj' : j < i+1 := by omega
    have hc : entry e j= (if h : Valid j then none else some (cert_exists h).choose) := by
      rw [entry,he]
      have hlt : j<l.length := by simpa [l] using hj'
      rw [List.getD_eq_getElem l none hlt]
      change (List.ofFn _)[j] = _
      rw [List.getElem_ofFn]
    rw [hc]
    split
    next h => exact h
    next h => exact (cert_exists h).choose_spec

/-- Extra transversal points are awarded to their first valid program,
with the member's own column deleted. -/
def active (e : ℕ) : List ℕ := (List.range (idx e)).filter (fun j => (entry e j).isNone)

def Extra (e : ℕ) (k : ℕ) : Bool :=
  R (idx e) k && !(active e |>.any (fun j => R j k)) && decide (col k≠e)

theorem active_mem {e j : ℕ} : j∈active e ↔ j < idx e ∧ entry e j=none := by
  simp [active]

theorem extra_true_iff {e k : ℕ} (he : PTrue e) :
    Extra e k=true ↔ R (idx e) k=true ∧
      (∀ j < idx e, Valid j → R j k=false) ∧ col k≠e := by
  simp only [Extra,Bool.and_eq_true,Bool.not_eq_true',Bool.decide_iff,List.any_eq_false,
    active_mem]
  constructor
  · rintro ⟨⟨h,hf⟩,hc⟩
    exact ⟨h,fun j hj hv=>Bool.eq_false_of_not_eq_true (hf j ⟨hj,(ptrue_entry he hj.le).mpr hv⟩),hc⟩
  · rintro ⟨h,hf,hc⟩
    exact ⟨⟨h,fun j hj hn=>by have he := hf j hj.1 ((ptrue_entry he hj.1.le).mp hj.2); simp_all⟩,hc⟩

theorem extra_transversal {e : ℕ} (he : PTrue e) : Transversal (Extra e) :=
  fun k l hk hl h => valid_transversal (ptrue_idx he) k l
    ((extra_true_iff he).mp hk).1 ((extra_true_iff he).mp hl).1 h

theorem extra_disjoint {e f : ℕ} (he : PTrue e) (hf : PTrue f) (hne : e≠f) :
    ∀ k, Extra e k=true → Extra f k=false := by
  intro k hk
  by_contra! hh
  have hfk : Extra f k=true := Bool.eq_true_of_not_eq_false hh
  obtain ⟨heK,hprevE,_⟩ := (extra_true_iff he).mp hk
  obtain ⟨hfK,hprevF,_⟩ := (extra_true_iff hf).mp hfk
  rcases lt_trichotomy (idx e) (idx f) with h|h|h
  · rw [hprevF _ h (ptrue_idx he)] at heK
    contradiction
  · exact hne (ptrue_unique he hf h)
  · rw [hprevE _ h (ptrue_idx hf)] at hfK
    contradiction

theorem any_recursive (l : List ℕ) (hl : ∀ j∈l,Computable (R j)) :
    Computable (fun k => l.any (fun j => R j k)) := by
  induction l with
  | nil => exact Computable.const false
  | cons j l ih =>
    exact Primrec.or.to_comp.comp (hl j (List.mem_cons_self ..))
      (ih (fun j hj=>hl j (List.mem_cons_of_mem _ hj)))

theorem extra_recursive {e : ℕ} (he : PTrue e) : Computable (Extra e) := by
  have ha := any_recursive (active e) (fun j hj =>
    valid_recursive ((ptrue_entry he (active_mem.mp hj).1.le).mp (active_mem.mp hj).2))
  have hc : Computable (fun k => decide (col k≠e)) :=
    ((Primrec.eq.comp col_prim (Primrec.const e)).not.decide).to_comp
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (valid_recursive (ptrue_idx he))
    (Primrec.not.to_comp.comp ha)) hc

#print axioms ptrue_exists
#print axioms ptrue_unique
#print axioms extra_recursive

end RecursiveMAD
