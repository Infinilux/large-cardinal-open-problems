import RecursiveMembers

noncomputable section
open Set Function Encodable Denumerable
namespace RecursiveMAD

/-- Keep precisely the least hit in each column; bounded checking makes this
an actual recursive transversal of any recursive odd set. -/
def earlierOK (x : RealSeq) (k : ℕ) : ℕ→Bool
  | 0 => true
  | n+1 => earlierOK x k n && !(decide (col n=col k) && x n)

theorem earlierOK_spec (x : RealSeq) (k n : ℕ) :
    earlierOK x k n=true ↔ ∀ j<n,col j=col k→x j=false := by
  induction n with
  | zero => simp [earlierOK]
  | succ n ih =>
    simp only [earlierOK,Bool.and_eq_true,ih,Bool.not_eq_true']
    constructor
    · rintro ⟨h,h'⟩ j hj he
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
      · exact h j hj he
      · exact Bool.eq_false_of_not_eq_true (fun ht=>by simp [he,ht] at h')
    · intro h
      refine ⟨fun j hj=>h j (hj.trans (Nat.lt_succ_self _)),?_⟩
      by_cases he : col n=col k
      · simp [he,h n (Nat.lt_succ_self _) he]
      · simp [he]

theorem earlierOK_recursive {x : RealSeq} (hx : Computable x) : Computable₂ (earlierOK x) := by
  have hcomp : Computable₂ (fun (a : ℕ×ℕ) (p : ℕ×Bool) =>
      p.2 && !(decide (col p.1=col a.1) && x p.1)) := by
    have heq : Computable (fun a : (ℕ×ℕ)×(ℕ×Bool) => decide (col a.2.1=col a.1.1)) :=
      (Primrec.eq.comp ((col_prim.comp Primrec.fst).comp Primrec.snd)
      ((col_prim.comp Primrec.fst).comp Primrec.fst)).decide.to_comp
    exact Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (Primrec.not.to_comp.comp (Primrec.and.to_comp.comp heq (hx.comp (Computable.fst.comp Computable.snd))))
  exact (Computable.nat_rec Computable.snd (Computable.const true) hcomp).of_eq (by
    intro a
    induction a.2 with
    | zero => rfl
    | succ n ih =>
      simpa [earlierOK] using congrArg (fun t=>t && !(decide (col n=col a.1) && x n)) ih)

def Selector (x : RealSeq) (k : ℕ) := x k && earlierOK x k k

theorem selector_spec (x : RealSeq) (k : ℕ) :
    Selector x k=true ↔ x k=true ∧ ∀ j<k,col j=col k→x j=false := by
  simp [Selector,earlierOK_spec]

theorem selector_recursive {x : RealSeq} (hx : Computable x) : Computable (Selector x) :=
  Primrec.and.to_comp.comp hx ((earlierOK_recursive hx).comp Computable.id Computable.id)

theorem selector_transversal (x : RealSeq) : Transversal (Selector x) := by
  intro k l hk hl h
  rcases lt_trichotomy k l with hl'|he|hl'
  · have hh := (selector_spec _ _).mp hl |>.2 k hl' h
    rw [(selector_spec _ _).mp hk |>.1] at hh
    contradiction
  · exact he
  · have hh := (selector_spec _ _).mp hk |>.2 l hl' h.symm
    rw [(selector_spec _ _).mp hl |>.1] at hh
    contradiction

theorem selector_hits (x : RealSeq) {k : ℕ} (hk : x k=true) :
    ∃ j,Selector x j=true ∧ col j=col k := by
  classical
  let p : ℕ→Prop := fun j=>x j=true ∧ col j=col k
  have hp : ∃ j,p j := ⟨k,hk,rfl⟩
  let j := Nat.find hp
  have hh := Nat.find_spec hp
  refine ⟨j,(selector_spec _ _).mpr ⟨hh.1,?_⟩,hh.2⟩
  intro t ht hcol
  apply Bool.eq_false_of_not_eq_true
  intro he
  exact Nat.find_min hp ht ⟨he,hcol.trans hh.2⟩

theorem selector_infinite {x : RealSeq} (hx : (Points x).Infinite)
    (hcol : ∀ e,({k∈Points x | col k=e} : Set ℕ).Finite) :
    (Points (Selector x)).Infinite := by
  intro hf
  apply hx
  apply (hf.biUnion (fun j _=>hcol (col j))).subset
  intro k hk
  obtain ⟨j,hj,he⟩ := selector_hits x hk
  exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hk,he.symm⟩⟩

theorem finite_columns_of_no_hit {x : RealSeq}
    (h : ∀ a∈Family,(Points x∩Points a).Finite) :
    ∀ e,({k∈Points (odds x) | col k=e} : Set ℕ).Finite := by
  intro e
  obtain ⟨a,ha,b,hb,hcover⟩ := column_covered e
  have hf := (h a ha).preimage oddIndex_injective.injOn
  have hf' := (h b hb).preimage oddIndex_injective.injOn
  apply (hf.union hf').subset
  intro k hk
  rcases hcover k hk.2 with hl|hl
  · exact Or.inl ⟨hk.1,hl⟩
  · exact Or.inr ⟨hk.1,hl⟩

theorem odds_infinite_of_no_hit {x : RealSeq} (hx : (Points x).Infinite)
    (h : ∀ a∈Family,(Points x∩Points a).Finite) : (Points (odds x)).Infinite := by
  intro hfin
  apply hx
  apply ((h evenSet even_mem).union (hfin.image oddIndex)).subset
  intro k hk
  by_cases he : k%2=0
  · exact Or.inl ⟨hk,by simp [Points,evenSet,he]⟩
  · right
    have heq : oddIndex (k/2)=k := by unfold oddIndex; omega
    exact ⟨k/2,by simpa [Points,odds,heq] using hk,heq⟩

theorem finite_correct_codes (i : ℕ) :
    ({e : ℕ | PTrue e ∧ idx e ≤ i}).Finite := by
  apply (finite_Iic i).of_injOn (f := idx)
  · exact fun e he=>he.2
  · exact fun e he f hf hh=>ptrue_unique he.1 hf.1 hh

/-- Every hit by a recursive transversal is awarded to one of its first
finitely many valid program indices, except possibly one point in each
corresponding private column. -/
theorem selector_owned {s : RealSeq} {i : ℕ} (hi : Valid i) (he : R i=s) {k : ℕ}
    (hk : s k=true) :
    ∃ e, PTrue e ∧ idx e ≤ i ∧ (col k=e ∨ Extra e k=true) := by
  classical
  let P : ℕ→Prop := fun j=>Valid j ∧ R j k=true
  have hiK : R i k=true := by rw [he]; exact hk
  have hp : ∃ j,P j := ⟨i,hi,hiK⟩
  let j := Nat.find hp
  have hj := Nat.find_spec hp
  obtain ⟨e,he',hidx⟩ := ptrue_exists hj.1
  refine ⟨e,he',by rw [hidx]; exact Nat.find_min' hp ⟨hi,hiK⟩,?_⟩
  by_cases hcol : col k=e
  · exact Or.inl hcol
  · right
    apply (extra_true_iff he').mpr
    refine ⟨by rw [hidx]; exact hj.2,?_,hcol⟩
    intro l hl hv
    apply Bool.eq_false_of_not_eq_true
    intro hlt
    exact Nat.find_min hp (by rw [←hidx]; exact hl) ⟨hv,hlt⟩

theorem family_maximal {x : RealSeq} (hx : Computable x) (hi : (Points x).Infinite) :
    ∃ a∈Family,(Points x∩Points a).Infinite := by
  classical
  by_contra! h
  let y := odds x
  have hy := hx.comp oddIndex_prim.to_comp
  have hyi := odds_infinite_of_no_hit hi h
  have hcol := finite_columns_of_no_hit h
  let s := Selector y
  have hsi := selector_infinite hyi hcol
  have hscomp := selector_recursive hy
  obtain ⟨i,hi',he⟩ := transversal_program hscomp (selector_transversal y)
  let E := {e : ℕ | PTrue e ∧ idx e ≤ i}
  have hEf := finite_correct_codes i
  let U (e : ℕ) : Set ℕ := {k∈Points y | col k=e} ∪ {k∈Points y | Extra e k=true}
  have hU (e : ℕ) (he' : e∈E) : (U e).Finite := by
    apply (hcol e).union
    have hf := (h (mainReal e) (main_mem he'.1)).preimage oddIndex_injective.injOn
    apply hf.subset
    intro k hk
    have hn : col k≠e := (extra_true_iff he'.1).mp hk.2 |>.2.2
    refine ⟨hk.1,?_⟩
    change odds (mainReal e) k=true
    simpa [mainReal,mainSeq,hn] using hk.2
  apply hsi
  apply (hEf.biUnion hU).subset
  intro k hk
  obtain ⟨e,he',hei,hk'⟩ := selector_owned hi' he hk
  have hyk : k∈Points y := (selector_spec y k).mp hk |>.1
  exact mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨⟨he',hei⟩,
    hk'.elim (fun h=>Or.inl ⟨hyk,h⟩) (fun h=>Or.inr ⟨hyk,h⟩)⟩⟩

/-- Andre Nies, Tianyuan Workshop Problem 2.3 (arXiv:2608.26628v2).
Actual primitive-recursive binary tree presentation and actual Mathlib
computability. Recursive members are infinite, form an infinite pairwise
almost disjoint family, and meet every recursive infinite set infinitely. -/
theorem problem23 :
    ∃ C : Set RealSeq, Pi01 C ∧
      let Rec := {x | x∈C ∧ Computable x}
      Rec.Infinite ∧
      (∀ x∈Rec,(Points x).Infinite) ∧
      Rec.Pairwise (fun x y => (Points x∩Points y).Finite) ∧
      (∀ x : RealSeq,Computable x→(Points x).Infinite→∃ a∈Rec,(Points x∩Points a).Infinite) :=
  ⟨{x | FullClass x},fullClass_eff.pi01,family_infinite,
    fun _=>family_infinite_members,family_pairwise,fun _=>family_maximal⟩

#print axioms family_maximal
#print axioms problem23

end RecursiveMAD
