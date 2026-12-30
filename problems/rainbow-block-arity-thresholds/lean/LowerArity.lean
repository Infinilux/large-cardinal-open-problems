import BlockSupport

/-! In the low-arity range, any supported nontrivial equal-color pair
creates at least k elements of a single fiber. It suffices to transport
one single-block exchange by the stabilizer of the given finite subset:
one unchanged set plus two stars of single exchanges give k distinct
sets. No assumption that the original two sets have the same block
composition is made. -/
namespace RainbowBlocks
open scoped Classical
variable {k m n : ℕ}

lemma transfer_remove (R : Setoid (MSet k m)) {E : Finset ℕ} (hR : SupportedRel R E)
    (Q : MSet k m) {a b c : Atom k} (ha : a∈Q.val) (hb : b∉Q.val)
    (hc : c∈Q.val) (hac : a.1=c.1) (_hab : a.1=b.1) (he : a.1∉E)
    (h : R.r Q (replace Q a b ha hb)) :
    R.r Q (replace Q c b hc hb) := by
  let g := localSwap a c hac
  have fg := localSwap_fixes E a c hac he
  have eqQ : move g Q=Q := Subtype.ext (swap_in_inside Q.val a c hac ha hc)
  have hgb : g.val b=b := Equiv.swap_apply_of_ne_of_ne (fun e => hb (e ▸ ha)) (fun e => hb (e ▸ hc))
  have hga : g.val a=c := Equiv.swap_apply_left _ _
  have e := (hR g fg Q (replace Q a b ha hb)).mpr h
  rw [eqQ] at e
  have em : move g (replace Q a b ha hb)=replace Q c b hc hb := by
    apply Subtype.ext
    have ev := congrArg Subtype.val (map_replace g Q a b ha hb eqQ)
    change _=insert (g.val b) (Q.val.erase (g.val a)) at ev
    rw [hga,hgb] at ev
    exact ev
  rw [em] at e
  exact e

lemma transfer_insert (R : Setoid (MSet k m)) {E : Finset ℕ} (hR : SupportedRel R E)
    (Q : MSet k m) {a b c : Atom k} (ha : a∈Q.val) (hb : b∉Q.val)
    (hc : c∉Q.val) (hbc : b.1=c.1) (hab : a.1=b.1) (he : a.1∉E)
    (h : R.r Q (replace Q a b ha hb)) :
    R.r Q (replace Q a c ha hc) := by
  let g := localSwap b c hbc
  have fg := localSwap_fixes E b c hbc (hab ▸ he)
  have eqQ : move g Q=Q := Subtype.ext (swap_in_outside Q.val b c hbc hb hc)
  have hga : g.val a=a := Equiv.swap_apply_of_ne_of_ne (fun e => hb (e ▸ ha)) (fun e => hc (e ▸ ha))
  have hgb : g.val b=c := Equiv.swap_apply_left _ _
  have e := (hR g fg Q (replace Q a b ha hb)).mpr h
  rw [eqQ] at e
  have em : move g (replace Q a b ha hb)=replace Q a c ha hc := by
    apply Subtype.ext
    have ev := congrArg Subtype.val (map_replace g Q a b ha hb eqQ)
    change _=insert (g.val b) (Q.val.erase (g.val a)) at ev
    rw [hga,hgb] at ev
    exact ev
  rw [em] at e
  exact e

noncomputable def fiberStars (Q : MSet k m) (a b : Atom k) (ha : a∈Q.val) (hb : b∉Q.val) (j : Fin k) :
    MSet k m :=
  if _he : (a.1,j)=a then Q else
    if hc : (a.1,j)∈Q.val then replace Q (a.1,j) b hc hb else replace Q a (a.1,j) ha hc

lemma fiberStars_mem (R : Setoid (MSet k m)) {E : Finset ℕ} (hR : SupportedRel R E)
    (Q : MSet k m) {a b : Atom k} (ha : a∈Q.val) (hb : b∉Q.val)
    (hab : a.1=b.1) (he : a.1∉E) (h : R.r Q (replace Q a b ha hb)) (j : Fin k) :
    R.r Q (fiberStars Q a b ha hb j) := by
  unfold fiberStars
  split_ifs with hj hQ
  · exact R.refl _
  · exact transfer_remove R hR Q ha hb hQ rfl hab he h
  · exact transfer_insert R hR Q ha hb hQ hab.symm hab he h

lemma fiberStars_injective (Q : MSet k m) (a b : Atom k) (ha : a∈Q.val) (hb : b∉Q.val) :
    Function.Injective (fiberStars Q a b ha hb) := by
  classical
  intro i j eq
  by_cases hi : (a.1,i)=a <;> by_cases hj : (a.1,j)=a
  · exact congrArg Prod.snd (hi.trans hj.symm)
  · by_cases hjQ : (a.1,j)∈Q.val
    · simp [fiberStars,hi,hj,hjQ] at eq
      exact (replace_ne Q _ b hjQ hb eq.symm).elim
    · simp [fiberStars,hi,hj,hjQ] at eq
      exact (replace_ne Q a _ ha hjQ eq.symm).elim
  · by_cases hiQ : (a.1,i)∈Q.val
    · simp [fiberStars,hi,hj,hiQ] at eq
      exact (replace_ne Q _ b hiQ hb eq).elim
    · simp [fiberStars,hi,hj,hiQ] at eq
      exact (replace_ne Q a _ ha hiQ eq).elim
  · by_cases hiQ : (a.1,i)∈Q.val <;> by_cases hjQ : (a.1,j)∈Q.val
    · simp [fiberStars,hi,hj,hiQ,hjQ] at eq
      exact congrArg Prod.snd (replace_pair_unique Q hiQ hb hjQ hb eq).1
    · simp [fiberStars,hi,hj,hiQ,hjQ] at eq
      exact (hi (replace_pair_unique Q hiQ hb ha hjQ eq).1).elim
    · simp [fiberStars,hi,hj,hiQ,hjQ] at eq
      exact (hj (replace_pair_unique Q ha hiQ hjQ hb eq).1.symm).elim
    · simp [fiberStars,hi,hj,hiQ,hjQ] at eq
      exact congrArg Prod.snd (replace_pair_unique Q ha hiQ ha hjQ eq).2

lemma large_fiber_from_exchange (R : Setoid (MSet k m)) {E : Finset ℕ} (hR : SupportedRel R E)
    (Q : MSet k m) {a b : Atom k} (ha : a∈Q.val) (hb : b∉Q.val)
    (hab : a.1=b.1) (he : a.1∉E) (h : R.r Q (replace Q a b ha hb)) (hBn : Bounded R n) :
    k≤n := by
  let em (j : Fin k) : {T : MSet k m // R.r Q T} :=
    ⟨fiberStars Q a b ha hb j,fiberStars_mem R hR Q ha hb hab he h j⟩
  have inj : Function.Injective em := fun i j e => fiberStars_injective Q a b ha hb (congrArg Subtype.val e)
  have fin := (hBn Q).1
  have lc := Nat.card_le_card_of_injective em inj
  exact (by simpa using lc : k≤Nat.card {T : MSet k m // R.r Q T}).trans (hBn Q).2

theorem low_arity_off_support (R : Setoid (MSet k m)) {E : Finset ℕ}
    (hR : SupportedRel R E) (hBn : Bounded R n) (hk : 2*m<k) (hn : n<k) :
    RainbowOn R (OffSupport E) := by
  intro P Q hP hQ heq
  by_contra hne
  have hqp : ¬Q.val⊆P.val := by
    intro h
    apply hne
    apply Subtype.ext
    exact (Finset.eq_of_subset_of_card_le h (by rw [P.property,Q.property])).symm
  obtain ⟨a,haQ,haP⟩ := Finset.not_subset.mp hqp
  have hblock : ¬block (k:=k) a.1 ⊆ P.val ∪ Q.val := by
    intro h
    have hc := Finset.card_le_card h
    rw [card_block] at hc
    have hh := Finset.card_union_le P.val Q.val
    rw [P.property,Q.property] at hh
    omega
  obtain ⟨b,hbblock,hbPQ⟩ := Finset.not_subset.mp hblock
  have hab : a.1=b.1 := ((mem_block b a.1).mp hbblock).symm
  have hbP : b∉P.val := fun h => hbPQ (Finset.mem_union_left _ h)
  have hbQ : b∉Q.val := fun h => hbPQ (Finset.mem_union_right _ h)
  have haE : a.1∉E := hQ haQ
  let g := localSwap a b hab
  have fg := localSwap_fixes E a b hab haE
  have eP : move g P=P := Subtype.ext (swap_in_outside P.val a b hab haP hbP)
  have eQ : move g Q=replace Q a b haQ hbQ := swap_replace Q a b hab haQ hbQ
  have he := (hR g fg P Q).mpr heq
  rw [eP,eQ] at he
  exact (Nat.not_le_of_lt hn) (large_fiber_from_exchange R hR Q haQ hbQ hab haE (R.trans (R.symm heq) he) hBn)

theorem low_arity_rrt (r m n : ℕ) (hm : m<r) (hn : n<2*r) : RRT (2*r) m n := by
  intro R ⟨E,hE⟩ hBn
  exact ⟨OffSupport E,offSupport_supported E,offSupport_infinite E (by omega),
    low_arity_off_support R hE hBn (by omega) hn⟩

#print axioms low_arity_off_support
#print axioms low_arity_rrt
end RainbowBlocks
