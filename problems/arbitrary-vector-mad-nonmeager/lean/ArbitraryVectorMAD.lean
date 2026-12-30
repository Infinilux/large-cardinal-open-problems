import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Zorn
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.List
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Set Filter Cardinal Topology
open scoped Cardinal
namespace ArbitraryVectorMAD

noncomputable section
set_option linter.unusedSectionVars false

abbrev Cantor := ℕ→Bool
def nonM : Cardinal := sInf {κ : Cardinal | ∃ S : Set Cantor, ¬IsMeagre S ∧ Cardinal.mk S=κ}

lemma nonM_le {S : Set Cantor} (h : ¬IsMeagre S) : nonM≤Cardinal.mk S :=
  csInf_le (OrderBot.bddBelow _) ⟨S,h,rfl⟩

lemma small_meagre {I : Type} {f : I→Cantor} (h : Cardinal.mk I<nonM) : IsMeagre (range f) := by
  by_contra H
  exact h.not_ge ((nonM_le H).trans Cardinal.mk_range_le)

def Hits {α : Type} (f g : ℕ→α) : Prop := {n | f n=g n}.Infinite

def HittingFamily {I : Type} (f : I→ℕ→ℕ) : Prop :=
  ∀ g : ℕ→ℕ, ∃ i,Hits (f i) g

abbrev Payload (n : ℕ) := (Fin (n+1)↪ℕ) × (Fin (n+1)→ℕ)

lemma payload_countable (n : ℕ) : Countable (Payload n) := by
  let : Countable (Fin (n+1)↪ℕ) := (DFunLike.coe_injective : Function.Injective (fun e : Fin (n+1)↪ℕ => (e:Fin (n+1)→ℕ))).countable
  infer_instance

lemma payload_nonempty (n : ℕ) : Nonempty (Payload n) :=
  ⟨⟨Fin.val,Fin.val_injective⟩,fun _ => 0⟩

def decodePayload (n : ℕ) : ℕ→Payload n :=
  let : Countable (Payload n) := payload_countable n
  let : Nonempty (Payload n) := payload_nonempty n
  (exists_surjective_nat (Payload n)).choose

lemma decodePayload_surj (n : ℕ) : Function.Surjective (decodePayload n) := by
  let : Countable (Payload n) := payload_countable n
  let : Nonempty (Payload n) := payload_nonempty n
  exact (exists_surjective_nat (Payload n)).choose_spec

lemma exists_fresh (p : ∀ n,Payload n) (n : ℕ) (prev : ∀ k, k < n → Fin (k+1)) :
    ∃ j : Fin (n+1), ∀ k (hk : k < n), (p n).1 j ≠ (p k).1 (prev k hk) := by
  classical
  let T := (Finset.univ : Finset (Fin (n+1))).map (p n).1
  let U := (Finset.univ : Finset (Fin n)).image (fun k => (p k.val).1 (prev k.val k.isLt))
  have hT : T.card=n+1 := by simp [T]
  have hU : U.card≤n := (Finset.card_image_le).trans_eq (by simp)
  have H : ¬T⊆U := fun h => by have HH := Finset.card_le_card h; omega
  obtain ⟨x,hxT,hxU⟩ := Finset.not_subset.mp H
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hxT
  refine ⟨j,fun k hk he => hxU ?_⟩
  exact Finset.mem_image.mpr ⟨⟨k,hk⟩,Finset.mem_univ _,he.symm⟩

def selectFresh (p : ∀ n,Payload n) : ∀ n,Fin (n+1) :=
  wellFounded_lt.fix (fun n prev => (exists_fresh p n prev).choose)

lemma selectFresh_spec (p : ∀ n,Payload n) (n : ℕ) :
    ∀ k < n, (p n).1 (selectFresh p n) ≠ (p k).1 (selectFresh p k) := by
  have he : selectFresh p n=(exists_fresh p n (fun k _ => selectFresh p k)).choose :=
    wellFounded_lt.fix_eq _ _
  rw [he]
  exact (exists_fresh p n _).choose_spec

def selKey (p : ∀ n,Payload n) (n : ℕ) := (p n).1 (selectFresh p n)

lemma selKey_inj (p : ∀ n,Payload n) : Function.Injective (selKey p) := by
  intro i j h
  rcases lt_trichotomy i j with hij | he | hji
  · exact False.elim (selectFresh_spec p j i hij h.symm)
  · exact he
  · exact False.elim (selectFresh_spec p i j hji h)

def pickedFun (p : ∀ n,Payload n) : ℕ→ℕ :=
  Function.extend (selKey p) (fun n => (p n).2 (selectFresh p n)) (fun _ => 0)

lemma pickedFun_key (p : ∀ n,Payload n) (n : ℕ) :
    pickedFun p (selKey p n)=(p n).2 (selectFresh p n) :=
  (selKey_inj p).extend_apply _ _ _

def partialFamily {I : Type} (F : I→ℕ→ℕ) (i : I) : ℕ→ℕ :=
  pickedFun (fun n => decodePayload n (F i n))

lemma partial_hitting {I : Type} {F : I→ℕ→ℕ} (hF : HittingFamily F)
    (D : Set ℕ) (hD : D.Infinite) (g : ℕ→ℕ) :
    ∃ i, {n | n∈D ∧ partialFamily F i n=g n}.Infinite := by
  classical
  let e := Set.Infinite.natEmbedding D hD
  let p (n : ℕ) : Payload n :=
    (⟨fun j => (e j.val).val,Subtype.val_injective.comp (e.injective.comp Fin.val_injective)⟩,
     fun j => g ((e j.val).val))
  have he : ∀ n,∃ k,decodePayload n k=p n := fun n => decodePayload_surj n (p n)
  choose c hc using he
  obtain ⟨i,hi⟩ := hF c
  let P (n : ℕ) := decodePayload n (F i n)
  refine ⟨i,(hi.image (selKey_inj P).injOn).mono ?_⟩
  rintro _ ⟨n,hn,rfl⟩
  have hPn : P n=p n := by
    change decodePayload n (F i n)=p n
    rw [show F i n=c n from hn,hc n]
  refine ⟨?_,?_⟩
  · change (P n).1 (selectFresh P n)∈D
    rw [hPn]
    exact (e (selectFresh P n).val).property
  · change pickedFun P (selKey P n)=g (selKey P n)
    rw [pickedFun_key]
    unfold selKey
    rw [hPn]
    rfl

abbrev Word := List Bool
def wordDecode : ℕ→Word := (exists_surjective_nat Word).choose
lemma wordDecode_surj : Function.Surjective wordDecode := (exists_surjective_nat Word).choose_spec

def WordFamily {I : Type} (F : I→ℕ→ℕ) (i : I) (n : ℕ) : Word := wordDecode (F i n)

lemma word_hitting {I : Type} {F : I→ℕ→ℕ} (hF : HittingFamily F) (g : ℕ→Word) :
    ∃ i,Hits (WordFamily F i) g := by
  classical
  choose c hc using (fun n => wordDecode_surj (g n))
  obtain ⟨i,hi⟩ := hF c
  exact ⟨i,hi.mono (fun n hn => by change wordDecode (F i n)=g n; rw [show F i n=c n from hn,hc n])⟩

/-- A word fits at a designated position in an infinite Boolean sequence. -/
def Fits (w : Word) (x : Cantor) (m : ℕ) : Prop :=
  ∀ j : Fin w.length,x (m+j.val)=w.get j

def wordCylinder (w : Word) : Set Cantor := {x | Fits w x 0}

def wordOf (x : Cantor) (n : ℕ) : Word := List.ofFn (fun j : Fin n => x j.val)

lemma cylinder_wordOf (x : Cantor) (n : ℕ) :
    wordCylinder (wordOf x n)=PiNat.cylinder x n := by
  ext y
  simp only [wordCylinder,mem_ofPred_eq,Fits,wordOf,List.get_ofFn,zero_add,PiNat.mem_cylinder_iff]
  exact ⟨fun h j hj => h ⟨j,by simpa using hj⟩,fun h j => h j.val (by simpa using j.isLt)⟩

lemma wordOf_length (x : Cantor) (n : ℕ) : (wordOf x n).length=n := by simp [wordOf]

def wordExtend (w : Word) : Cantor := fun n => w[n]?.getD false

lemma wordExtend_fits (w : Word) : Fits w (wordExtend w) 0 := by
  intro j
  simp [wordExtend]

lemma wordCylinder_nonempty (w : Word) : (wordCylinder w).Nonempty :=
  ⟨wordExtend w,wordExtend_fits w⟩

lemma wordCylinder_isOpen (w : Word) : IsOpen (wordCylinder w) := by
  have he : wordOf (wordExtend w) w.length=w := by
    apply List.ext_getElem
    · simp [wordOf]
    · intro n hn hn'
      simp [wordOf,wordExtend]
  have H := PiNat.isOpen_cylinder (E := fun _ => Bool) (wordExtend w) w.length
  rw [← cylinder_wordOf,he] at H
  exact H

lemma extension_in_dense_open (D : Set Cantor) (hD : Dense D) (hopen : IsOpen D) (w : Word) :
    ∃ v : Word, wordCylinder (w++v)⊆D := by
  obtain ⟨x,hxw,hxD⟩ := hD.inter_open_nonempty _ (wordCylinder_isOpen w) (wordCylinder_nonempty w)
  obtain ⟨_,⟨z,n,rfl⟩,hxz,hsub⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hxD hopen
  let v := List.ofFn (fun j : Fin n => x (w.length+j.val))
  refine ⟨v,fun y hy => hsub ?_⟩
  have H : Fits (w++v) y 0 := hy
  apply PiNat.mem_cylinder_iff.mpr
  intro k hk
  have hxzk := PiNat.mem_cylinder_iff.mp hxz k hk
  rw [← hxzk]
  have hlen : k<(w++v).length := by simp [v]; omega
  have hY := H ⟨k,hlen⟩
  simp only [zero_add] at hY
  by_cases hkw : k<w.length
  · rw [List.get_eq_getElem,List.getElem_append_left hkw] at hY
    have hX := (show Fits w x 0 from hxw) ⟨k,hkw⟩
    simpa using hY.trans (by simpa using hX.symm)
  · rw [List.get_eq_getElem,List.getElem_append_right (not_lt.mp hkw)] at hY
    simp [v] at hY
    convert hY using 2; omega

lemma cyl_append_subset (w v : Word) : wordCylinder (w++v)⊆wordCylinder w := by
  intro x hx j
  have H := (show Fits (w++v) x 0 from hx) ⟨j.val,by simp; exact j.isLt.trans_le (Nat.le_add_right _ _)⟩
  simpa [List.get_eq_getElem,List.getElem_append_left j.isLt] using H

lemma fit_append {p w : Word} {x : Cantor}
    (hp : Fits p x 0) (hw : Fits w x p.length) : Fits (p++w) x 0 := by
  intro j
  simp only [zero_add,List.get_eq_getElem]
  by_cases h : j.val<p.length
  · rw [List.getElem_append_left h]
    simpa using hp ⟨j.val,h⟩
  · rw [List.getElem_append_right (not_lt.mp h)]
    have hj : j.val-p.length<w.length := by have := j.isLt; simp at this; omega
    have H := hw ⟨j.val-p.length,hj⟩
    simp only [List.get_eq_getElem] at H
    have he : p.length+(j.val-p.length)=j.val := by omega
    rw [he] at H
    exact H

/-- Uniform finite word for all prefixes of length at most n. -/
lemma uniform_word (D : Set Cantor) (hD : Dense D) (hopen : IsOpen D) (n : ℕ) :
    ∃ w : Word, 0<w.length ∧ ∀ x : Cantor,∀ m≤n,Fits w x m → x∈D := by
  classical
  have aux (S : Finset Word) : ∃ w : Word, 0<w.length ∧
      ∀ p∈S,wordCylinder (p++w)⊆D := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[false],by simp,by simp⟩
    | insert p S hp ih =>
      obtain ⟨w,hw,h⟩ := ih
      obtain ⟨v,hv⟩ := extension_in_dense_open D hD hopen (p++w)
      refine ⟨w++v,by simp; omega,?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simpa only [List.append_assoc] using hv
      · rw [← List.append_assoc]
        exact (cyl_append_subset _ _).trans (h _ hq)
  let S := (Finset.range (n+1)).biUnion (fun k =>
    (Finset.univ : Finset (Fin k→Bool)).image (fun f => List.ofFn f))
  obtain ⟨w,hw,h⟩ := aux S
  refine ⟨w,hw,fun x m hm hfit => h (wordOf x m) ?_ ?_⟩
  · apply Finset.mem_biUnion.mpr
    exact ⟨m,Finset.mem_range.mpr (Nat.lt_succ_of_le hm),Finset.mem_image.mpr ⟨fun j => x j.val,Finset.mem_univ _,rfl⟩⟩
  · apply fit_append
    · change x∈wordCylinder (wordOf x m)
      rw [cylinder_wordOf]
      exact PiNat.mem_cylinder_iff.mpr (fun _ _ => rfl)
    · simpa [wordOf_length] using hfit


/-- Space the blocks enough to fit every word in a preceding interval. -/
def boundSeq (φ : ℕ→Word) : ℕ→ℕ :=
  Nat.rec 0 (fun _ n => n+1+∑ j∈Finset.range n,(φ j).length)

lemma boundSeq_succ (φ : ℕ→Word) (k : ℕ) :
    boundSeq φ (k+1)=boundSeq φ k+1+∑ j∈Finset.range (boundSeq φ k),(φ j).length := rfl

lemma boundSeq_mono (φ : ℕ→Word) : StrictMono (boundSeq φ) :=
  strictMono_nat_of_lt_succ (fun k => by rw [boundSeq_succ]; omega)

lemma boundSeq_ge (φ : ℕ→Word) (k : ℕ) : k≤boundSeq φ k := by
  induction k with
  | zero => simp [boundSeq]
  | succ k ih => rw [boundSeq_succ]; omega

lemma boundSeq_fits (φ : ℕ→Word) {k n : ℕ} (hn : n<boundSeq φ (k+1)) :
    boundSeq φ k+(φ n).length≤boundSeq φ (k+2) := by
  have H : (φ n).length≤∑ j∈Finset.range (boundSeq φ (k+1)),(φ j).length :=
    Finset.single_le_sum (f := fun j => (φ j).length) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
  have H' : boundSeq φ k≤boundSeq φ (k+1) := (boundSeq_mono φ (Nat.lt_succ_self k)).le
  rw [show k+2=(k+1)+1 by omega,boundSeq_succ]
  omega

def start (φ : ℕ→Word) (b : Bool) (k : ℕ) := boundSeq φ (2*k+b.toNat)
def finish (φ : ℕ→Word) (b : Bool) (k : ℕ) := boundSeq φ (2*k+b.toNat+2)
def midway (φ : ℕ→Word) (b : Bool) (k : ℕ) := boundSeq φ (2*k+b.toNat+1)

def blockWord (φ : ℕ→Word) (g : ℕ→ℕ) (b : Bool) (k : ℕ) : Word :=
  if g k∈Ico (start φ b k) (midway φ b k) then φ (g k) else [false]

lemma blockWord_bound (φ : ℕ→Word) (g : ℕ→ℕ) (b : Bool) (k : ℕ) :
    start φ b k+(blockWord φ g b k).length≤finish φ b k := by
  unfold blockWord
  split
  next h =>
    exact boundSeq_fits φ h.2
  next _ =>
    have h : start φ b k<finish φ b k := boundSeq_mono φ (by omega)
    simp
    omega

def position (φ : ℕ→Word) (g : ℕ→ℕ) (b : Bool)
    (z : Σ k : ℕ,Fin (blockWord φ g b k).length) : ℕ := start φ b z.1+z.2.val

lemma position_inj (φ : ℕ→Word) (g : ℕ→ℕ) (b : Bool) : Function.Injective (position φ g b) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have hi : start φ b i+u.val<finish φ b i := (Nat.add_lt_add_left u.isLt _).trans_le (blockWord_bound φ g b i)
  have hj : start φ b j+v.val<finish φ b j := (Nat.add_lt_add_left v.isLt _).trans_le (blockWord_bound φ g b j)
  change start φ b i+u.val=start φ b j+v.val at h
  rcases lt_trichotomy i j with hij | hij | hij
  · have H : finish φ b i≤start φ b j := (boundSeq_mono φ).monotone (by omega)
    omega
  · subst j
    have he : u=v := Fin.ext (by omega)
    subst v
    rfl
  · have H : finish φ b j≤start φ b i := (boundSeq_mono φ).monotone (by omega)
    omega

def wordReal (φ : ℕ→Word) (g : ℕ→ℕ) (b : Bool) : Cantor :=
  Function.extend (position φ g b) (fun z => (blockWord φ g b z.1).get z.2) (fun _ => false)

lemma wordReal_fits (φ : ℕ→Word) (g : ℕ→ℕ) (b : Bool) (k : ℕ) :
    Fits (blockWord φ g b k) (wordReal φ g b) (start φ b k) := by
  intro j
  exact (position_inj φ g b).extend_apply _ _ ⟨k,j⟩

def activeSlots (φ : ℕ→Word) (C : Set ℕ) (b : Bool) : Set ℕ :=
  {k | (C∩Ico (start φ b k) (midway φ b k)).Nonempty}

lemma covered_by_slots (φ : ℕ→Word) (n : ℕ) :
    ∃ b : Bool,∃ k : ℕ,n∈Ico (start φ b k) (midway φ b k) := by
  have H : ∃ t : ℕ,n<boundSeq φ (t+1) := ⟨n,(Nat.lt_succ_self n).trans_le (boundSeq_ge φ (n+1))⟩
  let t := Nat.find H
  have h1 : n<boundSeq φ (t+1) := Nat.find_spec H
  have h0 : boundSeq φ t≤n := by
    cases ht : t with
    | zero => simp [boundSeq]
    | succ k =>
      by_contra! h
      exact (Nat.find_min' H h).not_gt (by omega)
  by_cases ht : t%2=0
  · refine ⟨false,t/2,?_⟩
    have he : 2*(t/2)+false.toNat=t := by simp; omega
    change boundSeq φ (2*(t/2)+false.toNat)≤n ∧ n<boundSeq φ (2*(t/2)+false.toNat+1)
    rw [he]
    exact ⟨h0,h1⟩
  · refine ⟨true,t/2,?_⟩
    have he : 2*(t/2)+true.toNat=t := by simp; omega
    change boundSeq φ (2*(t/2)+true.toNat)≤n ∧ n<boundSeq φ (2*(t/2)+true.toNat+1)
    rw [he]
    exact ⟨h0,h1⟩

lemma infinite_slots (φ : ℕ→Word) (C : Set ℕ) (hC : C.Infinite) :
    ∃ b, (activeSlots φ C b).Infinite := by
  classical
  by_contra! h
  have hf (b : Bool) : (⋃ k∈activeSlots φ C b,Ico (start φ b k) (midway φ b k)).Finite :=
    (h b).biUnion (fun _ _ => finite_Ico _ _)
  apply hC
  apply ((hf false).union (hf true)).subset
  intro n hn
  obtain ⟨b,k,hk⟩ := covered_by_slots φ n
  have ha : k∈activeSlots φ C b := ⟨n,hn,hk⟩
  cases b
  · exact Or.inl (mem_iUnion₂.mpr ⟨k,ha,hk⟩)
  · exact Or.inr (mem_iUnion₂.mpr ⟨k,ha,hk⟩)

lemma exists_real_meets_dense {I : Type} {F : I→ℕ→ℕ} (hF : HittingFamily F)
    (D : ℕ→Set Cantor) (hD : ∀ n,Dense (D n)) (hopen : ∀ n,IsOpen (D n))
    (hmono : Antitone D) :
    ∃ i j b,∀ n,wordReal (WordFamily F i) (partialFamily F j) b∈D n := by
  classical
  choose w hw hwfit using (fun n => uniform_word (D n) (hD n) (hopen n) n)
  obtain ⟨i,hi⟩ := word_hitting hF w
  let φ := WordFamily F i
  let C := {n : ℕ | φ n=w n}
  obtain ⟨b,hb⟩ := infinite_slots φ C hi
  let kTarget (k : ℕ) : ℕ := if h : k∈activeSlots φ C b then h.choose else 0
  have hTarget {k : ℕ} (h : k∈activeSlots φ C b) :
      kTarget k∈C ∧ kTarget k∈Ico (start φ b k) (midway φ b k) := by
    unfold kTarget
    rw [dite_eq_left h]
    exact h.choose_spec
  obtain ⟨j,hj⟩ := partial_hitting hF _ hb kTarget
  refine ⟨i,j,b,fun n => ?_⟩
  obtain ⟨k,hk,hkn⟩ := hj.exists_gt n
  have hT := hTarget hk.1
  have hkw : blockWord φ (partialFamily F j) b k = w (kTarget k) := by
    unfold blockWord
    rw [hk.2,ite_eq_left hT.2]
    exact hT.1
  have hwF := wordReal_fits φ (partialFamily F j) b k
  rw [hkw] at hwF
  have hstart : k≤start φ b k := (show k≤2*k+b.toNat by omega).trans (boundSeq_ge φ _)
  have hn' : n≤kTarget k := hkn.le.trans (hstart.trans hT.2.1)
  have hm : start φ b k≤kTarget k := hT.2.1
  exact hmono hn' (hwfit _ _ _ hm hwF)

lemma meagre_has_dense_sequence {S : Set Cantor} (hS : IsMeagre S) :
    ∃ D : ℕ→Set Cantor, (∀ n,Dense (D n)) ∧ (∀ n,IsOpen (D n)) ∧ Antitone D ∧
      Disjoint S (⋂ n,D n) := by
  classical
  obtain ⟨U,hU,hUc,hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hS
  let U' := insert ∅ U
  have hU'c : U'.Countable := hUc.insert _
  obtain ⟨e,he⟩ := hU'c.exists_eq_range (insert_nonempty _ _)
  have hN (n : ℕ) : IsNowhereDense (e n) := by
    have h : e n∈U' := he ▸ mem_range_self n
    rcases h with h | h
    · rw [h]; exact isNowhereDense_empty
    · exact hU _ h
  let D : ℕ→Set Cantor := fun n => ⋂ k∈Finset.range (n+1),(closure (e k))ᶜ
  have hopen (n : ℕ) : IsOpen (D n) := isOpen_biInter_finset (fun _ _ => isClosed_closure.isOpen_compl)
  have hden (n : ℕ) : Dense (D n) := by
    have H : ∀ s : Finset ℕ,Dense (⋂ k∈s,(closure (e k))ᶜ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.set_biInter_insert]
        exact ((isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure,(hN a).closure⟩).2).inter_of_isOpen_left ih (isClosed_closure.isOpen_compl)
    exact H _
  have hmono : Antitone D := by
    intro i j hij x hx
    exact mem_iInter₂.mpr (fun k hk => mem_iInter₂.mp hx k (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (Nat.succ_le_succ hij))))
  refine ⟨D,hden,hopen,hmono,disjoint_left.mpr ?_⟩
  intro x hx hD
  obtain ⟨s,hs,hxs⟩ := mem_sUnion.mp (hsub hx)
  have hSr : s∈range e := he ▸ (show s∈U' from Or.inr hs)
  obtain ⟨k,rfl⟩ := hSr
  exact (mem_iInter₂.mp (mem_iInter.mp hD k) k (Finset.mem_range.mpr (Nat.lt_succ_self k))) (subset_closure hxs)

lemma hitting_index_infinite {I : Type} {F : I→ℕ→ℕ} (hF : HittingFamily F) : Infinite I := by
  classical
  by_contra! h
  let : Fintype I := Fintype.ofFinite I
  let g (n : ℕ) := 1+∑ i,F i n
  obtain ⟨i,hi⟩ := hF g
  obtain ⟨n,hn⟩ := hi.nonempty
  have H : F i n≤∑ j,F j n := Finset.single_le_sum (f := fun j => F j n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change F i n=1+∑ j,F j n at hn
  omega

lemma hitting_nonM_le {I : Type} {F : I→ℕ→ℕ} (hF : HittingFamily F) :
    nonM≤Cardinal.mk I := by
  classical
  let : Infinite I := hitting_index_infinite hF
  let f : I×I×Bool→Cantor := fun z => wordReal (WordFamily F z.1) (partialFamily F z.2.1) z.2.2
  have hcard : Cardinal.mk (I×I×Bool)=Cardinal.mk I := by
    have hi := Cardinal.aleph0_le_mk I
    have htwo : (2:Cardinal)≤Cardinal.mk I := (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hi
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_bool,
      Cardinal.mul_eq_left hi htwo two_ne_zero,Cardinal.mul_eq_self hi]
  by_contra! h
  have hm := small_meagre (f := f) (by rwa [hcard])
  obtain ⟨D,hD,hopen,hmono,hdis⟩ := meagre_has_dense_sequence hm
  obtain ⟨i,j,b,h⟩ := exists_real_meets_dense hF D hD hopen hmono
  exact disjoint_left.mp hdis (show f (i,j,b)∈range f from ⟨_,rfl⟩) (mem_iInter.mpr h)

lemma eventually_different {I : Type} (F : I→ℕ→ℕ) (hI : Cardinal.mk I<nonM) :
    ∃ g : ℕ→ℕ, ∀ i,∃ N,∀ n≥N,F i n≠g n := by
  classical
  by_contra! h
  apply hI.not_ge
  apply hitting_nonM_le (F := F)
  intro g
  obtain ⟨i,hi⟩ := h g
  refine ⟨i,?_⟩
  by_contra hfin
  have hf : {n | F i n=g n}.Finite := Set.not_infinite.mp hfin
  obtain ⟨N,hN⟩ := hf.bddAbove
  obtain ⟨n,hn,hfn⟩ := hi (N+1)
  have := hN (show n∈{n | F i n=g n} from hfn)
  omega


def nodeCode (p : List ℕ×ℕ) : ℕ := Nat.pair p.1.length (Encodable.encode p)
lemma nodeCode_inj : Function.Injective nodeCode := by
  intro p q h
  have he : (p.1.length,Encodable.encode p)=(q.1.length,Encodable.encode q) := Nat.pairEquiv.injective (show Nat.pairEquiv _=Nat.pairEquiv _ from h)
  exact Encodable.encode_injective (congrArg Prod.snd he)

lemma nodeCode_ge (s : List ℕ) (j : ℕ) : s.length≤nodeCode (s,j) :=
  Nat.left_le_pair _ _

def predDigit (P : List ℕ→Finset ℕ) (p : List ℕ×ℕ) : ℕ :=
  let v := ((P p.1).sort (·≤·))[p.2]?.getD 0
  ((Encodable.decode (α := List ℕ) v).getD [])[p.2]?.getD 0

def predReal (P : List ℕ→Finset ℕ) : ℕ→ℕ :=
  Function.extend nodeCode (predDigit P) (fun _ => 0)

lemma predReal_code (P : List ℕ→Finset ℕ) (p : List ℕ×ℕ) :
    predReal P (nodeCode p)=predDigit P p := nodeCode_inj.extend_apply _ _ _

def selectorCode (h : List ℕ→ℕ) (g : ℕ→ℕ) (s : List ℕ) : ℕ :=
  Encodable.encode (List.ofFn (fun j : Fin (h s) => g (nodeCode (s,j.val))))

lemma slalom_selector {I : Type} (hI : Cardinal.mk I<nonM)
    (P : I→List ℕ→Finset ℕ) (h : List ℕ→ℕ) (hP : ∀ i s,(P i s).card≤h s) :
    ∃ g : List ℕ→ℕ,∀ i,∃ N,∀ s : List ℕ,N≤s.length → g s∉P i s := by
  obtain ⟨r,hr⟩ := eventually_different (fun i => predReal (P i)) hI
  refine ⟨selectorCode h r,fun i => ?_⟩
  obtain ⟨N,hN⟩ := hr i
  refine ⟨N,fun s hs hm => ?_⟩
  have hmem : selectorCode h r s∈(P i s).sort (·≤·) := (Finset.mem_sort _).mpr hm
  obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hmem
  have hj' : j<h s := by rw [Finset.length_sort] at hj; exact hj.trans_le (hP i s)
  have H := hN (nodeCode (s,j)) (hs.trans (nodeCode_ge s j))
  rw [predReal_code] at H
  apply H
  unfold predDigit selectorCode at *
  simp only [List.getElem?_eq_getElem hj,Option.getD_some,heq,Encodable.encodek]
  rw [List.getElem?_eq_getElem (by simpa using hj' : j<(List.ofFn (fun j : Fin (h s) => r (nodeCode (s,j.val)))).length)]
  simp

/-- A single branch simultaneously avoids all bounded-width predictors
after their respective finite initial levels. -/
def branchPrefix (g : List ℕ→ℕ) : ℕ→List ℕ :=
  Nat.rec [] (fun _ s => s++[g s])

lemma branchPrefix_length (g : List ℕ→ℕ) (n : ℕ) : (branchPrefix g n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => change (branchPrefix g n++[g (branchPrefix g n)]).length=n+1; simp [ih]

lemma predictor_avoidance {I : Type} (hI : Cardinal.mk I<nonM)
    (P : I→List ℕ→Finset ℕ) (h : List ℕ→ℕ) (hP : ∀ i s,(P i s).card≤h s) :
    ∃ r : ℕ→List ℕ, r 0=[] ∧ (∀ n,∃ j,r (n+1)=r n++[j]) ∧
      ∀ i,∃ N,∀ n≥N,∃ j, r (n+1)=r n++[j] ∧ j∉P i (r n) := by
  obtain ⟨g,hg⟩ := slalom_selector hI P h hP
  refine ⟨branchPrefix g,rfl,fun n => ⟨g (branchPrefix g n),rfl⟩,fun i => ?_⟩
  obtain ⟨N,hN⟩ := hg i
  exact ⟨N,fun n hn => ⟨g (branchPrefix g n),rfl,hN _ (by simpa [branchPrefix_length] using hn)⟩⟩

#print axioms eventually_different
#print axioms predictor_avoidance


section Vector

open Submodule Module
variable {F E : Type} [Field F] [AddCommGroup E] [Module F E]
local instance : DecidableEq E := Classical.decEq _
set_option maxHeartbeats 500000

def InfiniteDim (W : Submodule F E) : Prop := ¬Module.Finite F W

def AlmostDisjoint (P V : Submodule F E) : Prop := Module.Finite F (P⊓V : Submodule F E)

lemma independent_in (W : Submodule F E) (hW : InfiniteDim W) :
    ∃ v : ℕ→E, LinearIndependent F v ∧ ∀ i,v i∈W := by
  classical
  let b := Module.Free.chooseBasis F W
  have hInf : Infinite (Module.Free.ChooseBasisIndex F W) := by
    by_contra! h
    let : Fintype (Module.Free.ChooseBasisIndex F W) := Fintype.ofFinite _
    exact hW (Module.Finite.of_basis b)
  let e := Infinite.natEmbedding (Module.Free.ChooseBasisIndex F W)
  exact ⟨fun i => (b (e i)).val,
    (b.linearIndependent.comp e e.injective).map_injOn W.subtype W.injective_subtype.injOn,
    fun i => (b (e i)).property⟩

/-- Lift an independent sequence in the image of an old space in the quotient
by the fixed variable space V. -/
lemma independent_mod (A V : Submodule F E) (hA : InfiniteDim A) (hAV : AlmostDisjoint A V) :
    ∃ u : ℕ→E, (∀ n,u n∈A) ∧ LinearIndependent F (V.mkQ ∘ u) := by
  have hImage : InfiniteDim (A.map V.mkQ) := by
    intro h
    have h₁ := Module.rank_lt_aleph0_iff.mpr h
    have h₂ := Module.rank_lt_aleph0_iff.mpr hAV
    apply hA
    apply Module.rank_lt_aleph0_iff.mp
    rw [← V.mkQ.rank_map_add_rank_inf_ker A,ker_mkQ]
    exact Cardinal.add_lt_aleph0 h₁ h₂
  obtain ⟨v,hv,hvm⟩ := independent_in (F := F) (E := E ⧸ V) (A.map V.mkQ) hImage
  choose u huA hu using (fun n => mem_map.mp (hvm n))
  refine ⟨u,huA,?_⟩
  have he : V.mkQ ∘ u=v := funext hu
  rwa [he]

lemma intersection_rank_le (P V S : Submodule F E) :
    Module.rank F (V⊓(P⊔S) : Submodule F E)≤
      Module.rank F S+Module.rank F (V⊓P : Submodule F E) := by
  let W := V⊓(P⊔S)
  have hm : W.map P.mkQ ≤ S.map P.mkQ := by
    have hh : W.map P.mkQ ≤ (P⊔S).map P.mkQ := map_mono inf_le_right
    rwa [Submodule.map_sup,mkQ_map_self,bot_sup_eq] at hh
  have hi : W⊓P≤V⊓P := inf_le_inf_right _ inf_le_left
  change Module.rank F W≤_
  rw [← P.mkQ.rank_map_add_rank_inf_ker W,ker_mkQ]
  exact add_le_add ((Submodule.rank_mono hm).trans (rank_map_le _ _)) (Submodule.rank_mono hi)

def prefixFinset (u v : ℕ→E) (s : List ℕ) : Finset E :=
  (Finset.univ : Finset (Fin s.length)).image (fun j => u j.val+v (s.get j))

def prefixSpace (u v : ℕ→E) (s : List ℕ) : Submodule F E :=
  span F (↑(prefixFinset u v s) : Set E)

def nextSpace (u v : ℕ→E) (s : List ℕ) : Submodule F E :=
  span F (↑(insert (u s.length) (prefixFinset u v s)) : Set E)

lemma prefixFinset_card (u v : ℕ→E) (s : List ℕ) : (prefixFinset u v s).card≤s.length :=
  by unfold prefixFinset; exact Finset.card_image_le.trans_eq (by simp)

lemma nextSpace_rank (u v : ℕ→E) (s : List ℕ) :
    Module.rank F (nextSpace (F := F) u v s)≤(s.length+1 : ℕ) := by
  unfold nextSpace
  apply (rank_span_finset_le _).trans
  have hc : (insert (u s.length) (prefixFinset u v s)).card≤s.length+1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (prefixFinset_card u v s) 1)
  exact_mod_cast hc

def badSet (P : Submodule F E) (u v : ℕ→E) (s : List ℕ) : Set ℕ :=
  {i | u s.length+v i∈P⊔prefixSpace (F := F) u v s}

lemma badSet_rank (P V : Submodule F E) (u v : ℕ→E) (hv : LinearIndependent F v)
    (hvV : ∀ i,v i∈V) (s : List ℕ) :
    Cardinal.mk (badSet P u v s)≤(s.length+1 : ℕ)+Module.rank F (V⊓P : Submodule F E) := by
  let S := nextSpace (F := F) u v s
  let W := V⊓(P⊔S)
  have hL : prefixSpace (F := F) u v s≤S := span_mono (by intro y hy; exact Finset.mem_insert_of_mem hy)
  have hu : u s.length∈S := subset_span (Finset.mem_insert_self _ _)
  have hmem (i : badSet P u v s) : v i.val∈W := by
    have hb : u s.length+v i.val∈P⊔S := (sup_le_sup_left hL P) i.property
    have hsub := (P⊔S).sub_mem hb (mem_sup_right hu)
    exact ⟨hvV _,by simpa [add_sub_cancel_left] using hsub⟩
  let v' : badSet P u v s→W := fun i => ⟨v i.val,hmem i⟩
  have hLI : LinearIndependent F v' := LinearIndependent.of_comp W.subtype (hv.comp Subtype.val Subtype.val_injective)
  exact hLI.cardinal_le_rank.trans ((intersection_rank_le P V S).trans (add_le_add (nextSpace_rank (F := F) u v s) le_rfl))

lemma badSet_finite (P V : Submodule F E) (hPV : AlmostDisjoint V P)
    (u v : ℕ→E) (hv : LinearIndependent F v) (hvV : ∀ i,v i∈V) (s : List ℕ) :
    (badSet P u v s).Finite := by
  apply Cardinal.lt_aleph0_iff_set_finite.mp
  exact (badSet_rank P V u v hv hvV s).trans_lt
    (Cardinal.add_lt_aleph0 Cardinal.natCast_lt_aleph0 (Module.rank_lt_aleph0_iff.mpr hPV))

def forbiddenFinset (P V : Submodule F E) (hPV : AlmostDisjoint V P)
    (u v : ℕ→E) (hv : LinearIndependent F v) (hvV : ∀ i,v i∈V) (s : List ℕ) : Finset ℕ :=
  (badSet_finite P V hPV u v hv hvV s).toFinset

lemma forbidden_card (P V : Submodule F E) (hPV : AlmostDisjoint V P)
    (u v : ℕ→E) (hv : LinearIndependent F v) (hvV : ∀ i,v i∈V) (s : List ℕ) :
    (forbiddenFinset P V hPV u v hv hvV s).card≤s.length+1+Module.finrank F (V⊓P : Submodule F E) := by
  let : Module.Finite F (V⊓P : Submodule F E) := hPV
  have h := badSet_rank P V u v hv hvV s
  rw [← Module.finrank_eq_rank] at h
  have he : Cardinal.mk (badSet P u v s)=(forbiddenFinset P V hPV u v hv hvV s).card := by
    unfold forbiddenFinset
    rw [← Cardinal.mk_coe_finset]
    congr
    exact (badSet_finite P V hPV u v hv hvV s).coe_toFinset.symm
  rw [he,← Nat.cast_add] at h
  exact_mod_cast h

def boundedPred (P V : Submodule F E) (hPV : AlmostDisjoint V P)
    (u v : ℕ→E) (hv : LinearIndependent F v) (hvV : ∀ i,v i∈V) (s : List ℕ) : Finset ℕ :=
  if (forbiddenFinset P V hPV u v hv hvV s).card≤2*s.length+2 then forbiddenFinset P V hPV u v hv hvV s else ∅

lemma boundedPred_card (P V : Submodule F E) (hPV : AlmostDisjoint V P)
    (u v : ℕ→E) (hv : LinearIndependent F v) (hvV : ∀ i,v i∈V) (s : List ℕ) :
    (boundedPred P V hPV u v hv hvV s).card≤2*s.length+2 := by
  unfold boundedPred
  split <;> simp_all

lemma pred_exact (P V : Submodule F E) (hPV : AlmostDisjoint V P)
    (u v : ℕ→E) (hv : LinearIndependent F v) (hvV : ∀ i,v i∈V) (s : List ℕ)
    (h : Module.finrank F (V⊓P : Submodule F E)≤s.length) :
    (↑(boundedPred P V hPV u v hv hvV s) : Set ℕ)=badSet P u v s := by
  have hb := forbidden_card P V hPV u v hv hvV s
  have hle : (forbiddenFinset P V hPV u v hv hvV s).card≤2*s.length+2 := by omega
  unfold boundedPred
  rw [ite_eq_left hle]
  exact Set.Finite.coe_toFinset _

def prefixSpan (x : ℕ→E) (n : ℕ) : Submodule F E := span F (x '' Iio n)

lemma prefixSpan_mono (x : ℕ→E) : Monotone (prefixSpan (F := F) x) :=
  fun _ _ h => span_mono (image_mono (Iio_subset_Iio h))

lemma prefixSpan_succ (x : ℕ→E) (n : ℕ) :
    prefixSpan (F := F) x (n+1)=span F {x n}⊔prefixSpan (F := F) x n := by
  unfold prefixSpan
  rw [show Iio (n+1) = insert n (Iio n) from by ext k; simp, Set.image_insert_eq, span_insert]

lemma prefixSpan_rank_lt (x : ℕ→E) (n : ℕ) : Module.rank F (prefixSpan (F := F) x n)<Cardinal.aleph0 :=
  (rank_span_le _).trans_lt (Cardinal.lt_aleph0_iff_set_finite.mpr ((finite_Iio n).image x))

lemma span_range_prefix (x : ℕ→E) :
    span F (range x)=⨆ n,prefixSpan (F := F) x n := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact (le_iSup (prefixSpan (F := F) x) (k+1)) (subset_span ⟨k,Nat.lt_succ_self _,rfl⟩)
  · exact iSup_le (fun n => span_mono (image_subset_range _ _))

lemma inf_prefix_stable (P : Submodule F E) (x : ℕ→E) (n : ℕ)
    (hn : x n∉P⊔prefixSpan (F := F) x n) :
    P⊓prefixSpan (F := F) x (n+1)≤P⊓prefixSpan (F := F) x n := by
  rw [prefixSpan_succ]
  intro w hw
  obtain ⟨y,hy,z,hz,he⟩ := mem_sup.mp hw.2
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
  by_cases hc : c=0
  · rw [hc,zero_smul,zero_add] at he
    exact ⟨hw.1,he ▸ hz⟩
  · exfalso
    apply hn
    have H : c • x n∈P⊔prefixSpan (F := F) x n := by
      have h := (P⊔prefixSpan (F := F) x n).sub_mem (mem_sup_left hw.1) (mem_sup_right hz)
      convert h using 1
      rw [← he,add_sub_cancel_right]
    have H' := (P⊔prefixSpan (F := F) x n).smul_mem c⁻¹ H
    simpa [smul_smul,inv_mul_cancel₀ hc] using H'

lemma eventually_independent_mod_finite (P : Submodule F E) (x : ℕ→E) (N : ℕ)
    (h : ∀ n≥N,x n∉P⊔prefixSpan (F := F) x n) :
    Module.Finite F (span F (range x)⊓P : Submodule F E) := by
  have H : ∀ n,P⊓prefixSpan (F := F) x n≤prefixSpan (F := F) x N := by
    intro n
    induction n with
    | zero => exact inf_le_right.trans (prefixSpan_mono x (Nat.zero_le _))
    | succ n ih =>
      by_cases hn : n≥N
      · exact (inf_prefix_stable P x n (h n hn)).trans ih
      · exact inf_le_right.trans (prefixSpan_mono x (by omega))
  have he : span F (range x)⊓P≤prefixSpan (F := F) x N := by
    intro w hw
    have hw' := hw.1
    rw [span_range_prefix] at hw'
    change w∈⨆ n,prefixSpan (F := F) x n at hw'
    obtain ⟨n,hn⟩ := (mem_iSup_of_directed _ (prefixSpan_mono x).directed_le).mp hw'
    exact H n ⟨hw.2,hn⟩
  exact Module.rank_lt_aleph0_iff.mp ((Submodule.rank_mono he).trans_lt (prefixSpan_rank_lt x N))

lemma branchPrefix_getOpt (g : List ℕ→ℕ) (n j : ℕ) (hj : j<n) :
    (branchPrefix g n)[j]?=some (g (branchPrefix g j)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((branchPrefix g n)++[g (branchPrefix g n)])[j]?=_
    by_cases h : j<n
    · rw [List.getElem?_append_left (by rwa [branchPrefix_length])]
      exact ih h
    · have he : j=n := by omega
      subst j
      rw [List.getElem?_append_right (by rw [branchPrefix_length]),branchPrefix_length,Nat.sub_self]
      rfl

lemma branchPrefix_get (g : List ℕ→ℕ) (n j : ℕ) (hj : j<n) :
    (branchPrefix g n)[j]'(by rwa [branchPrefix_length])=g (branchPrefix g j) := by
  have h := branchPrefix_getOpt g n j hj
  rw [List.getElem?_eq_getElem (by rwa [branchPrefix_length])] at h
  exact Option.some.inj h

lemma prefixSpace_branch (u v : ℕ→E) (g : List ℕ→ℕ) (n : ℕ) :
    prefixSpace (F := F) u v (branchPrefix g n)=
      prefixSpan (F := F) (fun j => u j+v (g (branchPrefix g j))) n := by
  unfold prefixSpace prefixSpan prefixFinset
  congr 1
  ext w
  constructor
  · intro hw
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hw
    have hlt : j.val<n := by simpa [branchPrefix_length] using j.isLt
    refine ⟨j.val,hlt,?_⟩
    change u j.val+v (g (branchPrefix g j.val))=w
    rw [← hj,List.get_eq_getElem,branchPrefix_get g n j.val hlt]
  · rintro ⟨j,hj,rfl⟩
    refine Finset.mem_image.mpr ⟨⟨j,by rwa [branchPrefix_length]⟩,Finset.mem_univ _,?_⟩
    simp only [List.get_eq_getElem]
    rw [branchPrefix_get g n j hj]

/-- Stronger than needed for the source problem: two chosen members suffice
as the ambient sum, and the field need not be countable. -/
theorem extension_under_nonM (A : Set (Submodule F E))
    (hA : ∀ W∈A,InfiniteDim W)
    (hAD : ∀ P∈A,∀ Q∈A,P≠Q → AlmostDisjoint P Q)
    (hsize : Cardinal.mk A<nonM)
    {A₀ V : Submodule F E} (h₀ : A₀∈A) (hV : V∈A) (hne : A₀≠V) :
    ∃ W : Submodule F E, InfiniteDim W ∧ W≤A₀⊔V ∧
      ∀ P∈A,AlmostDisjoint W P := by
  classical
  obtain ⟨v,hv,hvv⟩ := independent_in V (hA V hV)
  obtain ⟨u,hu,hui⟩ := independent_mod A₀ V (hA A₀ h₀) (hAD A₀ h₀ V hV hne)
  let I := {P : Submodule F E // P∈A ∧ P≠V}
  have hI : Cardinal.mk I<nonM :=
    (Cardinal.mk_le_of_injective (f := fun p : I => (⟨p.val,p.property.1⟩ : A))
      (fun _ _ h => Subtype.ext (congrArg (fun a : A => a.val) h))).trans_lt hsize
  let hPV (p : I) := hAD V hV p.val p.property.1 p.property.2.symm
  let P (p : I) := boundedPred p.val V (hPV p) u v hv hvv
  obtain ⟨g,hg⟩ := slalom_selector hI P (fun s => 2*s.length+2) (fun p => boundedPred_card _ _ _ _ _ _ _)
  let x (n : ℕ) := u n+v (g (branchPrefix g n))
  let W := span F (range x)
  have hmod : LinearIndependent F (V.mkQ ∘ x) := by
    have he : V.mkQ ∘ x = V.mkQ ∘ u := by
      funext n
      have hz : V.mkQ (v (g (branchPrefix g n)))=0 := by
        rw [← LinearMap.mem_ker,ker_mkQ]
        exact hvv _
      change V.mkQ (u n + v (g (branchPrefix g n)))=V.mkQ (u n)
      rw [map_add,hz,add_zero]
    rwa [he]
  have hlix : LinearIndependent F x := LinearIndependent.of_comp V.mkQ hmod
  have hdis : Disjoint W V := by
    have H := Submodule.range_ker_disjoint hmod
    rwa [ker_mkQ] at H
  have hW : InfiniteDim W := by
    have hvW (i : ℕ) : x i∈W := subset_span (mem_range_self i)
    let xW : ℕ→W := fun i => ⟨x i,hvW i⟩
    have hliW : LinearIndependent F xW := LinearIndependent.of_comp W.subtype hlix
    exact fun h => (hliW.aleph0_le_rank).not_gt (Module.rank_lt_aleph0_iff.mpr h)
  refine ⟨W,hW,span_le.mpr ?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (A₀⊔V).add_mem (mem_sup_left (hu n)) (mem_sup_right (hvv _))
  · intro Q hQ
    by_cases h : Q=V
    · subst Q
      rw [AlmostDisjoint,hdis.eq_bot]
      infer_instance
    · let p : I := ⟨Q,hQ,h⟩
      obtain ⟨N,hN⟩ := hg p
      let N' := max N (Module.finrank F (V⊓Q : Submodule F E))
      have H : ∀ n≥N', x n∉Q⊔prefixSpan (F := F) x n := by
        intro n hn
        let s := branchPrefix g n
        have hd : Module.finrank F (V⊓Q : Submodule F E)≤s.length := by
          rw [branchPrefix_length]
          exact (le_max_right _ _).trans hn
        have hnot := hN s (by rw [branchPrefix_length]; exact (le_max_left _ _).trans hn)
        have he := pred_exact Q V (hPV p) u v hv hvv s hd
        have hbad : g s∉badSet Q u v s := by
          intro hb
          apply hnot
          change g s∈(↑(boundedPred Q V (hPV p) u v hv hvv s) : Set ℕ)
          rwa [he]
        intro hx
        apply hbad
        change u s.length+v (g s)∈Q⊔prefixSpace (F := F) u v s
        rw [prefixSpace_branch u v g n,branchPrefix_length]
        exact hx
      exact eventually_independent_mod_finite Q x N' H

def MAD (A : Set (Submodule F E)) : Prop :=
  (∀ W∈A,InfiniteDim W) ∧
  (∀ P∈A,∀ Q∈A,P≠Q → AlmostDisjoint P Q) ∧
  (∀ W : Submodule F E, InfiniteDim W → (∀ P∈A,AlmostDisjoint W P) → W∈A)

theorem Yung_Problem_8_2_family (A : Set (Submodule F E)) (hA : A.Infinite) (hMAD : MAD A) :
    nonM≤Cardinal.mk A := by
  by_contra! h
  obtain ⟨A₀,h₀⟩ := hA.nonempty
  obtain ⟨V,hV,hne'⟩ := hA.exists_notMem_finite (Set.finite_singleton A₀)
  have hne : V≠A₀ := hne'
  obtain ⟨W,hW,_,hAD⟩ := extension_under_nonM A hMAD.1 hMAD.2.1 h h₀ hV hne.symm
  have hm := hMAD.2.2 W hW hAD
  have H := hAD W hm
  rw [AlmostDisjoint,inf_idem] at H
  exact hW H

#print axioms Yung_Problem_8_2_family

def InitialAD (A : Set (Submodule F E)) : Prop :=
  (∀ W∈A,InfiniteDim W) ∧
  (∀ P∈A,∀ Q∈A,P≠Q → AlmostDisjoint P Q)

lemma infinite_ad_exists (hE : Module.rank F E=Cardinal.aleph0) :
    ∃ A : Set (Submodule F E), A.Infinite ∧ InitialAD A := by
  classical
  have htop : InfiniteDim (⊤ : Submodule F E) := by
    intro h
    have hh := Module.rank_lt_aleph0_iff.mpr h
    rw [rank_top,hE] at hh
    exact (lt_irrefl _) hh
  obtain ⟨v,hv,_⟩ := independent_in (⊤ : Submodule F E) htop
  let K (i : ℕ) := range (Nat.pair i)
  let P (i : ℕ) := span F (v '' K i)
  have hP (i : ℕ) : InfiniteDim (P i) := by
    let w : ℕ→P i := fun j => ⟨v (Nat.pair i j),subset_span ⟨_,⟨j,rfl⟩,rfl⟩⟩
    have hw : LinearIndependent F w := LinearIndependent.of_comp (P i).subtype
      (hv.comp (Nat.pair i) (fun j k h => (Nat.pair_eq_pair.mp h).2))
    exact fun h => hw.aleph0_le_rank.not_gt (Module.rank_lt_aleph0_iff.mpr h)
  have hPD {i j : ℕ} (h : i≠j) : Disjoint (P i) (P j) := by
    apply hv.disjoint_span_image
    apply disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    exact h (Nat.pair_eq_pair.mp hb.symm).1
  have hPinj : Function.Injective P := by
    intro i j h
    by_contra hn
    have hd := hPD hn
    rw [h,disjoint_self] at hd
    exact hP j (hd ▸ inferInstanceAs (Module.Finite F (⊥ : Submodule F E)))
  exact ⟨range P,infinite_range_of_injective hPinj,⟨by rintro _ ⟨i,rfl⟩; exact hP i,
    by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hn
      have h : i≠j := fun e => hn (congrArg P e)
      rw [AlmostDisjoint,(hPD h).eq_bot]
      infer_instance⟩⟩

lemma mad_exists (hE : Module.rank F E=Cardinal.aleph0) :
    ∃ A : Set (Submodule F E), A.Infinite ∧ MAD A := by
  classical
  obtain ⟨A,hAi,hAD⟩ := infinite_ad_exists (F := F) (E := E) hE
  let S := {B : Set (Submodule F E) | InitialAD B}
  have hx : A∈S := hAD
  have H : ∀ c⊆S, IsChain (·⊆·) c → c.Nonempty → ∃ ub∈S,∀ B∈c,B⊆ub := by
    intro c hc hchain _
    refine ⟨⋃₀ c,?_,fun s hs => subset_sUnion_of_mem hs⟩
    constructor
    · rintro W ⟨B,hB,hWB⟩
      exact (hc hB).1 _ hWB
    · rintro P ⟨B,hB,hPB⟩ Q ⟨C,hC,hQC⟩ hne
      rcases hchain.total hB hC with hBC | hCB
      · exact (hc hC).2 P (hBC hPB) Q hQC hne
      · exact (hc hB).2 P hPB Q (hCB hQC) hne
  obtain ⟨B,hAB,hMax⟩ := zorn_subset_nonempty S H A hx
  refine ⟨B,hAi.mono hAB,hMax.1.1,hMax.1.2,?_⟩
  intro W hW h
  have hW' : insert W B∈S := by
    constructor
    · intro U hU
      rcases hU with rfl | hU
      · exact hW
      · exact hMax.1.1 _ hU
    · intro P hP Q hQ hne
      rcases hP with rfl | hP <;> rcases hQ with rfl | hQ
      · exact False.elim (hne rfl)
      · exact h Q hQ
      · rw [AlmostDisjoint,inf_comm]; exact h P hP
      · exact hMax.1.2 P hP Q hQ hne
  exact hMax.2 hW' (subset_insert _ _) (mem_insert _ _)

def madSizes : Set Cardinal :=
  {κ | ∃ A : Set (Submodule F E), A.Infinite ∧ MAD A ∧ Cardinal.mk A=κ}

def aVecStar : Cardinal := sInf (madSizes (F := F) (E := E))

/-- Yung, Fundamenta Mathematicae 274 (2026), Problem 8.2.
The cardinal is the minimum size of any infinite MAD family of arbitrary
infinite-dimensional subspaces of a countably infinite-dimensional space. -/
theorem Yung_Problem_8_2 (hE : Module.rank F E=Cardinal.aleph0) :
    nonM≤aVecStar (F := F) (E := E) := by
  have hne : (madSizes (F := F) (E := E)).Nonempty := by
    obtain ⟨A,hAi,hA⟩ := mad_exists (F := F) (E := E) hE
    exact ⟨Cardinal.mk A,A,hAi,hA,rfl⟩
  apply le_csInf hne
  rintro _ ⟨A,hAi,hA,rfl⟩
  exact Yung_Problem_8_2_family A hAi hA

#print axioms Yung_Problem_8_2

end Vector

/-- The usual uniformity of the meager ideal on the real line. -/
def nonMReal : Cardinal := sInf {κ : Cardinal | ∃ S : Set ℝ, ¬IsMeagre S ∧ Cardinal.mk S=κ}

def binaryReal (x : Cantor) : ℝ := Real.ofDigits (fun n => finTwoEquiv.symm (x n))

lemma binaryReal_continuous : Continuous binaryReal := by
  exact Real.continuous_ofDigits.comp (continuous_pi (fun i =>
    (continuous_of_discreteTopology (f := finTwoEquiv.symm)).comp (continuous_apply i)))

/-- Every nonempty basic Cantor cylinder maps onto a nondegenerate interval. -/
lemma binaryReal_interval (x : Cantor) (n : ℕ) :
    ∃ p q : ℝ,p<q ∧ Ioo p q⊆binaryReal '' PiNat.cylinder x n := by
  let a : ℕ→Fin 2 := fun k => finTwoEquiv.symm (x k)
  let l := ∑ i∈Finset.range n,Real.ofDigitsTerm a i
  let d : ℝ := ((2:ℝ)^n)⁻¹
  have hd : 0<d := by dsimp [d]; positivity
  refine ⟨l,l+d,by linarith,?_⟩
  intro r hr
  let t : ℝ := (r-l)/d
  have ht : t∈Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hr.1.le) hd.le
    · apply (div_le_iff₀ hd).mpr
      have h := hr.2
      linarith
  obtain ⟨z,_,hz⟩ := Real.ofDigits_SurjOn (b := 2) (by decide) ht
  let b : ℕ→Fin 2 := fun k => if k<n then a k else z (k-n)
  let y : Cantor := fun k => finTwoEquiv (b k)
  refine ⟨y,PiNat.mem_cylinder_iff.mpr (fun k hk => by simp [y,b,hk,a]),?_⟩
  have hb : ∀ k<n,b k=a k := fun k hk => by simp [b,hk]
  have htail : (fun i => b (i+n))=z := by
    funext i
    simp [b]
  have he : (fun n => finTwoEquiv.symm (y n))=b := by funext i; simp [y]
  unfold binaryReal
  rw [he,Real.ofDigits_eq_sum_add_ofDigits b n,htail,hz]
  have hsum : ∑ i∈Finset.range n,Real.ofDigitsTerm b i=l := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Real.ofDigitsTerm,hb _ (Finset.mem_range.mp hi)]
  rw [hsum]
  change l+d*t=r
  have hh : t*d=r-l := (eq_div_iff hd.ne').mp rfl
  linarith

lemma binaryReal_preimage_nowhereDense {S : Set ℝ} (hS : IsNowhereDense S) :
    IsNowhereDense (binaryReal ⁻¹' S) := by
  apply IsNowhereDense.mono (s := binaryReal ⁻¹' closure S) (preimage_mono subset_closure)
  have hc : IsClosed (binaryReal ⁻¹' closure S) := isClosed_closure.preimage binaryReal_continuous
  apply hc.isNowhereDense_iff.mpr
  by_contra! hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨_,⟨z,n,rfl⟩,_,hsub⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx isOpen_interior
  obtain ⟨p,q,hpq,himg⟩ := binaryReal_interval z n
  have hden : Dense (closure S)ᶜ := (isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure,hS.closure⟩).2
  obtain ⟨r,hr,hout⟩ := hden.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hpq)
  obtain ⟨y,hy,hyEq⟩ := himg hr
  have hyS : y∈binaryReal ⁻¹' closure S := interior_subset (hsub hy)
  change binaryReal y∈closure S at hyS
  exact hout (hyEq ▸ hyS)

lemma binaryReal_preimage_meagre {S : Set ℝ} (hS : IsMeagre S) :
    IsMeagre (binaryReal ⁻¹' S) := by
  obtain ⟨U,hU,hUc,hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hS
  apply isMeagre_iff_countable_union_isNowhereDense.mpr
  refine ⟨(fun D : Set ℝ => binaryReal ⁻¹' D) '' U,?_,hUc.image _,?_⟩
  · rintro _ ⟨D,hD,rfl⟩
    exact binaryReal_preimage_nowhereDense (hU _ hD)
  · intro x hx
    obtain ⟨D,hD,hxD⟩ := mem_sUnion.mp (hsub hx)
    exact mem_sUnion.mpr ⟨binaryReal ⁻¹' D,mem_image_of_mem _ hD,hxD⟩

lemma nonMReal_le_nonM : nonMReal≤nonM := by
  have hne : ({κ : Cardinal | ∃ S : Set Cantor, ¬IsMeagre S ∧ Cardinal.mk S=κ} : Set Cardinal).Nonempty :=
    ⟨Cardinal.mk (Set.univ : Set Cantor),Set.univ,not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty,rfl⟩
  have hm : nonM∈{κ : Cardinal | ∃ S : Set Cantor, ¬IsMeagre S ∧ Cardinal.mk S=κ} := csInf_mem hne
  obtain ⟨S,hS,hcard⟩ := hm
  have himg : ¬IsMeagre (binaryReal '' S) :=
    fun h => hS ((binaryReal_preimage_meagre h).mono (subset_preimage_image _ _))
  have h₁ : nonMReal≤Cardinal.mk (binaryReal '' S) :=
    csInf_le (OrderBot.bddBelow _) ⟨binaryReal '' S,himg,rfl⟩
  exact h₁.trans (Cardinal.mk_image_le.trans_eq hcard)

/-- Original real-line formulation, with the countable field hypothesis
available (the actual proof works over every field). -/
theorem Yung_Problem_8_2_real {F E : Type} [Field F] [Countable F] [AddCommGroup E] [Module F E]
    (hE : Module.rank F E=Cardinal.aleph0) :
    nonMReal≤aVecStar (F := F) (E := E) :=
  nonMReal_le_nonM.trans (Yung_Problem_8_2 hE)

#print axioms Yung_Problem_8_2_real
end
end ArbitraryVectorMAD
