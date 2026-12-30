import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.DiscreteSubset

/-! Brendle–Parente, JSL 87 (2022), Question 5.3. -/

open Set Filter Cardinal MeasureTheory MeasurableSpace Topology
open scoped ENNReal NNReal symmDiff Cardinal
namespace MeasureAlgebraCHNonmaximal

set_option linter.unusedSectionVars false
noncomputable section

section Generic
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

abbrev M := MeasuredSets μ

local instance : DecidableEq (M μ) := Classical.decEq _

def topM : M μ := ⟨Set.univ,MeasurableSet.univ⟩
def botM : M μ := ⟨∅,MeasurableSet.empty⟩
def complM (a : M μ) : M μ := ⟨(a : Set X)ᶜ,a.2.compl⟩
def infM (a b : M μ) : M μ := ⟨(a : Set X)∩b,a.2.inter b.2⟩
def interM (a : ℕ→M μ) : M μ := ⟨⋂ n,(a n : Set X),MeasurableSet.iInter (fun n => (a n).2)⟩

def fm (s : Finset (M μ)) : Set X := ⋂ a∈s,(a : Set X)

lemma mem_fm {s : Finset (M μ)} {x : X} : x∈fm μ s ↔ ∀ a∈s,x∈(a : Set X) := by
  simp [fm]

lemma fm_empty : fm μ ∅ = Set.univ := by ext x; simp [mem_fm]

lemma fm_union (s t : Finset (M μ)) : fm μ (s∪t)=fm μ s∩fm μ t := by
  classical
  ext x
  simp only [mem_fm,mem_inter_iff,Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun a ha => h a (Or.inl ha),fun a ha => h a (Or.inr ha)⟩
  · rintro ⟨hs,ht⟩ a (ha | ha)
    · exact hs a ha
    · exact ht a ha

lemma fm_insert (a : M μ) (s : Finset (M μ)) : fm μ (insert a s)=(a : Set X)∩fm μ s := by
  classical
  ext x
  simp only [mem_fm,mem_inter_iff,Finset.mem_insert]
  constructor
  · intro h
    exact ⟨h a (Or.inl rfl),fun b hb => h b (Or.inr hb)⟩
  · rintro ⟨h₁,h₂⟩ b (rfl | hb)
    · exact h₁
    · exact h₂ b hb

def FIP (G : Set (M μ)) : Prop :=
  ∀ s : Finset (M μ), (↑s : Set (M μ))⊆G → 0 < μ (fm μ s)

lemma FIP_mono {G H : Set (M μ)} (h : FIP μ H) (hsub : G⊆H) : FIP μ G :=
  fun s hs => h s (hs.trans hsub)

lemma FIP_empty : FIP μ ∅ := by
  intro s hs
  have he : s=∅ := Finset.coe_eq_empty.mp (subset_empty_iff.mp hs)
  rw [he,fm_empty,measure_univ]
  simp

lemma FIP_insert_iff {G : Set (M μ)} {a : M μ} :
    FIP μ (insert a G) ↔ ∀ s : Finset (M μ), (↑s : Set (M μ))⊆G →
      0 < μ ((a : Set X)∩fm μ s) := by
  classical
  constructor
  · intro h s hs
    rw [← fm_insert]
    apply h
    simpa using (insert_subset_insert (a := a) hs)
  · intro h s hs
    have hsub : (↑(s.erase a) : Set (M μ))⊆G := by
      intro b hb
      rcases Finset.mem_erase.mp hb with ⟨hne,hb⟩
      exact (hs hb).resolve_left hne
    apply (h (s.erase a) hsub).trans_le
    apply measure_mono
    intro x hx
    apply (mem_fm μ).mpr
    intro b hb
    by_cases hba : b=a
    · simpa [hba] using hx.1
    · exact (mem_fm μ).mp hx.2 b (Finset.mem_erase.mpr ⟨hba,hb⟩)

lemma FIP_decide {G : Set (M μ)} (hG : FIP μ G) (b : M μ) :
    FIP μ (insert b G) ∨ FIP μ (insert (complM μ b) G) := by
  classical
  by_contra! h
  have hs := h.1
  have ht := h.2
  rw [FIP_insert_iff] at hs ht
  push Not at hs ht
  obtain ⟨s,hs,h0⟩ := hs
  obtain ⟨t,ht,h1⟩ := ht
  have hpos := hG (s∪t) (by simpa using union_subset hs ht)
  rw [fm_union] at hpos
  have hsub : fm μ s∩fm μ t⊆((b : Set X)∩fm μ s) ∪ ((b : Set X)ᶜ∩fm μ t) := by
    intro x hx
    by_cases hx' : x∈(b : Set X)
    · exact Or.inl ⟨hx',hx.1⟩
    · exact Or.inr ⟨hx',hx.2⟩
  have hzero := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
  change μ ((b : Set X)ᶜ∩fm μ t)≤0 at h1
  rw [le_antisymm h0 bot_le,le_antisymm h1 bot_le,zero_add] at hzero
  exact (not_lt_of_ge hzero) hpos

/-- A set of finite intersections, enumerated without assuming the family finite. -/
lemma enumerate_finite {G : Set (M μ)} (hG : G.Countable) :
    ∃ f : ℕ→Finset (M μ), (∀ n,(↑(f n) : Set (M μ))⊆G) ∧
      ∀ s : Finset (M μ), (↑s : Set (M μ))⊆G → ∃ n,f n=s := by
  classical
  let : Countable G := hG
  let : Nonempty (Finset G) := ⟨∅⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (Finset G)
  let v : G↪M μ := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨fun n => (e n).map v,?_,?_⟩
  · intro n x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  · intro s hs
    let u : {z : M μ // z∈s} ↪ G :=
      ⟨fun z => ⟨z.val,hs z.property⟩,fun x y h => Subtype.ext (congrArg (fun g : G => g.val) h)⟩
    let s' : Finset G := s.attach.map u
    obtain ⟨n,hn⟩ := he s'
    refine ⟨n,?_⟩
    change (e n).map v=s
    rw [hn]
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,hyx⟩ := Finset.mem_map.mp hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
      exact hyx ▸ z.property
    · intro hx
      exact Finset.mem_map.mpr ⟨u ⟨x,hx⟩,Finset.mem_map.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩

def tSet (F : ℕ→Finset (M μ)) (b : M μ) (a : ℕ→M μ) (n : ℕ→ℕ) (k : ℕ) : Set X :=
  fm μ (F k) ∩ (b : Set X) ∩ ⋂ j : Fin k,(a (n j.val) : Set X)

lemma tSet_pos {G : Set (M μ)} (hG : FIP μ G) (F : ℕ→Finset (M μ))
    (hF : ∀ k,(↑(F k) : Set (M μ))⊆G) (b : M μ) (hb : b∈G)
    (a : ℕ→M μ) (ha : ∀ j,a j∈G) (n : ℕ→ℕ) (k : ℕ) :
    0 < μ (tSet μ F b a n k) := by
  classical
  let s := insert b (F k ∪ ((Finset.univ : Finset (Fin k)).image (fun j => a (n j.val))))
  have hs : (↑s : Set (M μ))⊆G := by
    intro x hx
    simp only [s,Finset.coe_insert,Finset.coe_union,Finset.coe_image,Finset.coe_univ, image_univ,
      mem_insert_iff,mem_union,mem_range] at hx
    rcases hx with rfl | h | ⟨j,rfl⟩
    · exact hb
    · exact hF _ h
    · exact ha _
  have he : fm μ s=tSet μ F b a n k := by
    ext x
    simp only [s,fm_insert,fm_union,tSet,mem_inter_iff,mem_iInter,mem_fm,Finset.mem_image,Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hb',hF',hi⟩
      exact ⟨⟨hF',hb'⟩,fun j => hi (a (n j.val)) ⟨j,rfl⟩⟩
    · rintro ⟨⟨hF',hb'⟩,hi⟩
      refine ⟨hb',hF',?_⟩
      rintro z ⟨j,hj⟩
      rw [← hj]
      exact hi j
  rw [← he]
  exact hG s hs

lemma tSet_congr (F : ℕ→Finset (M μ)) (b : M μ) (a : ℕ→M μ)
    {n m : ℕ→ℕ} (k : ℕ) (h : ∀ j < k,n j=m j) :
    tSet μ F b a n k=tSet μ F b a m k := by
  unfold tSet
  congr 1
  apply iInter_congr
  intro j
  rw [h j.val j.isLt]

def LossConverges (a : ℕ→M μ) (b : M μ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, μ ((b : Set X)\(a n : Set X)) < ε

lemma lossConverges_of_tendsto {a : ℕ→M μ} {b : M μ} (h : Tendsto a atTop (𝓝 b)) :
    LossConverges μ a b := by
  intro ε hε
  filter_upwards [(EMetric.tendsto_nhds.mp h) ε hε] with n hn
  rw [MeasuredSets.edist_def] at hn
  exact (measure_mono (show (b : Set X)\(a n : Set X)⊆((a n : Set X)∆(b : Set X)) from subset_union_right)).trans_lt hn

noncomputable def prefixExt (l : ℕ) (p : ∀ j, j < l → ℕ) (j : ℕ) : ℕ :=
  if h : j < l then p j h else 0

structure ThinningData where
  G : Set (M μ)
  F : ℕ→Finset (M μ)
  b : M μ
  a : ℕ→M μ
  w : ℕ→ℝ≥0∞
  hG : FIP μ G
  hF : ∀ k,(↑(F k) : Set (M μ))⊆G
  henum : ∀ s : Finset (M μ), (↑s : Set (M μ))⊆G → ∃ k,F k=s
  hb : b∈G
  ha : ∀ j,a j∈G
  hw : ∀ l,0 < w l
  hsum : ∑' l,w l < 1
  hconv : LossConverges μ a b

lemma exists_next (d : ThinningData μ) (l : ℕ) (p : ∀ j,j < l → ℕ) :
    ∃ n : ℕ, (∀ j (hj : j < l),p j hj<n) ∧
      ∀ k≤l, μ ((d.b : Set X)\(d.a n : Set X)) <
        μ (tSet μ d.F d.b d.a (prefixExt l p) k)*d.w l := by
  classical
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ j : Fin l,p j.val j.isLt<n :=
    eventually_all.mpr (fun j => eventually_gt_atTop _)
  have h2 : ∀ᶠ n : ℕ in atTop, ∀ k : Fin (l+1), μ ((d.b : Set X)\(d.a n : Set X)) <
      μ (tSet μ d.F d.b d.a (prefixExt l p) k.val)*d.w l := by
    apply eventually_all.mpr
    intro k
    exact d.hconv _ (ENNReal.mul_pos (tSet_pos μ d.hG d.F d.hF d.b d.hb d.a d.ha _ _).ne' (d.hw _).ne')
  obtain ⟨n,hn1,hn2⟩ := (h1.and h2).exists
  exact ⟨n,fun j hj => hn1 ⟨j,hj⟩,fun k hk => hn2 ⟨k,Nat.lt_succ_of_le hk⟩⟩

noncomputable def selectSeq (d : ThinningData μ) : ℕ→ℕ :=
  wellFounded_lt.fix (fun l p => (exists_next μ d l p).choose)

lemma selectSeq_spec (d : ThinningData μ) (l : ℕ) :
    (∀ j < l,selectSeq μ d j<selectSeq μ d l) ∧
      ∀ k≤l, μ ((d.b : Set X)\(d.a (selectSeq μ d l) : Set X)) <
        μ (tSet μ d.F d.b d.a (selectSeq μ d) k)*d.w l := by
  let n := selectSeq μ d
  have he : n l = (exists_next μ d l (fun j _ => n j)).choose := wellFounded_lt.fix_eq _ _
  have h := (exists_next μ d l (fun j _ => n j)).choose_spec
  rw [← he] at h
  refine ⟨h.1,fun k hk => ?_⟩
  have H := h.2 k hk
  have hEq : tSet μ d.F d.b d.a (prefixExt l (fun j _ => n j)) k=
      tSet μ d.F d.b d.a n k := by
    apply tSet_congr
    intro j hj
    simp [prefixExt,hj.trans_le hk]
  rwa [hEq] at H

def qSet (d : ThinningData μ) : M μ := interM μ (fun j => d.a (selectSeq μ d j))

lemma q_preserves (d : ThinningData μ) : FIP μ (insert (qSet μ d) d.G) := by
  classical
  apply (FIP_insert_iff μ).mpr
  intro s hs
  obtain ⟨k,hk⟩ := d.henum s hs
  let n := selectSeq μ d
  let T := tSet μ d.F d.b d.a n k
  have hT : 0 < μ T := tSet_pos μ d.hG d.F d.hF d.b d.hb d.a d.ha n k
  let L (l : ℕ) : Set X := if k≤l then (d.b : Set X)\(d.a (n l) : Set X) else ∅
  have hL : ∀ l, μ (L l) ≤ μ T*d.w l := by
    intro l
    by_cases h : k≤l
    · simpa [L,h,T,n] using ((selectSeq_spec μ d l).2 k h).le
    · simp [L,h]
  have hsub : T\(qSet μ d : Set X) ⊆ ⋃ l,L l := by
    intro x hx
    have hxT := hx.1
    have hn : ∃ l, x∉(d.a (n l) : Set X) := by
      have H : x∉⋂ l,(d.a (n l) : Set X) := hx.2
      simpa only [mem_iInter,not_forall] using H
    obtain ⟨l,hl⟩ := hn
    have hkl : k≤l := by
      by_contra! h
      exact hl (mem_iInter.mp hxT.2 ⟨l,h⟩)
    exact mem_iUnion.mpr ⟨l,by simp [L,hkl,hxT.1.2,hl]⟩
  have hloss : μ (T\(qSet μ d : Set X)) < μ T := by
    calc
      _ ≤ μ (⋃ l,L l) := measure_mono hsub
      _ ≤ ∑' l, μ (L l) := measure_iUnion_le _
      _ ≤ ∑' l, μ T*d.w l := tsum_le_tsum hL
      _ = μ T*(∑' l,d.w l) := ENNReal.tsum_mul_left
      _ < μ T*1 := ENNReal.mul_lt_mul_right hT.ne' (measure_ne_top _ _) d.hsum
      _ = _ := mul_one _
  have hpos : 0<μ (T∩(qSet μ d : Set X)) := by
    by_contra! hz
    have hz' := le_antisymm hz bot_le
    have he : μ (T∩(qSet μ d : Set X)) + μ (T\(qSet μ d : Set X))=μ T :=
      measure_inter_add_sdiff (μ := μ) T (qSet μ d).2
    rw [hz',zero_add] at he
    exact hloss.ne he
  apply hpos.trans_le (measure_mono ?_)
  intro x hx
  exact ⟨hx.2,by simpa [T,tSet,hk] using hx.1.1.1⟩


def PairFamily (G : Set (M μ)) (a : ℕ→M μ) (b : M μ) : Set (M μ) := G∪{b}∪range a

lemma pair_countable {G : Set (M μ)} (hG : G.Countable) (a : ℕ→M μ) (b : M μ) :
    (PairFamily μ G a b).Countable := (hG.union (countable_singleton _)).union (countable_range _)

lemma pair_subset (G : Set (M μ)) (a : ℕ→M μ) (b : M μ) : G⊆PairFamily μ G a b :=
  fun _ h => Or.inl (Or.inl h)

/-- Process the convergent sequence first, then decide the Boolean element. -/
lemma extend_exists {G : Set (M μ)} (hGc : G.Countable) (hG : FIP μ G)
    (e : M μ) (a : ℕ→M μ) (b : M μ) :
    ∃ H : Set (M μ), H.Countable ∧ FIP μ H ∧ G⊆H ∧ (e∈H ∨ complM μ e∈H) ∧
      (LossConverges μ a b → FIP μ (PairFamily μ G a b) →
        ∃ n : ℕ→ℕ, StrictMono n ∧ interM μ (fun j => a (n j))∈H) := by
  classical
  let P := PairFamily μ G a b
  have hex : ∃ H : Set (M μ), H.Countable ∧ FIP μ H ∧ G⊆H ∧
      (LossConverges μ a b → FIP μ P →
        ∃ n : ℕ→ℕ, StrictMono n ∧ interM μ (fun j => a (n j))∈H) := by
    by_cases h : LossConverges μ a b ∧ FIP μ P
    · obtain ⟨F,hF,henum⟩ := enumerate_finite μ (pair_countable μ hGc a b)
      obtain ⟨w,hw,hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ε := 1) one_ne_zero ℕ
      let d : ThinningData μ :=
        ⟨P,F,b,a,w,h.2,hF,henum,Or.inl (Or.inr rfl),fun j => Or.inr ⟨j,rfl⟩,hw,hsum,h.1⟩
      let H := insert (qSet μ d) P
      refine ⟨H,(pair_countable μ hGc a b).insert _,q_preserves μ d,
        (pair_subset μ G a b).trans (subset_insert _ _),fun _ _ => ?_⟩
      exact ⟨selectSeq μ d,fun i j hij => (selectSeq_spec μ d j).1 i hij,mem_insert _ _⟩
    · exact ⟨G,hGc,hG,Subset.rfl,fun h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)⟩
  obtain ⟨H,hHc,hH,hs,hprop⟩ := hex
  rcases FIP_decide μ hH e with he | he
  · exact ⟨insert e H,hHc.insert _,he,hs.trans (subset_insert _ _),Or.inl (mem_insert _ _),
      fun h₁ h₂ => by obtain ⟨n,hn,hq⟩ := hprop h₁ h₂; exact ⟨n,hn,Or.inr hq⟩⟩
  · exact ⟨insert (complM μ e) H,hHc.insert _,he,hs.trans (subset_insert _ _),Or.inr (mem_insert _ _),
      fun h₁ h₂ => by obtain ⟨n,hn,hq⟩ := hprop h₁ h₂; exact ⟨n,hn,Or.inr hq⟩⟩

abbrev O := (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType

lemma O_card : Cardinal.mk O=Cardinal.aleph 1 := Cardinal.mk_ord_toType _
lemma O_initial_countable (i : O) : Countable {j : O // j < i} := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have hlt := Ordinal.typein_lt_self (o := (Cardinal.aleph 1 : Cardinal.{0}).ord) i
  have hh := (Ordinal.isInitial_ord (Cardinal.aleph 1 : Cardinal.{0})).card_lt_card.mpr hlt
  rw [Cardinal.card_ord,Ordinal.card_typein] at hh
  exact hh

lemma finite_in_chain {ι : Type} [LinearOrder ι] (S : ι→Set (M μ)) (hm : Monotone S)
    (s : Finset (M μ)) (hs : (↑s : Set (M μ))⊆⋃ i,S i) :
    s=∅ ∨ ∃ i,(↑s : Set (M μ))⊆S i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl rfl
  | insert a s ha ih =>
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (Finset.mem_insert_self _ _))
    have hsub : (↑s : Set (M μ))⊆⋃ i,S i := fun x hx => hs (Finset.mem_insert_of_mem hx)
    rcases ih hsub with rfl | ⟨j,hj⟩
    · exact Or.inr ⟨i,by simpa using hi⟩
    · refine Or.inr ⟨max i j,?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hm (le_max_left _ _) hi
      · exact hm (le_max_right _ _) (hj hx)

lemma FIP_chain {ι : Type} [LinearOrder ι] (S : ι→Set (M μ)) (hm : Monotone S)
    (hS : ∀ i,FIP μ (S i)) : FIP μ (⋃ i,S i) := by
  intro s hs
  rcases finite_in_chain μ S hm s hs with rfl | ⟨i,hi⟩
  · rw [fm_empty,measure_univ]; simp
  · exact hS i s hi

abbrev Request := M μ × ((ℕ→M μ)×M μ)

def Before (i : O) (p : ∀ j : O,j < i → Set (M μ)) : Set (M μ) :=
  ⋃ j : {j : O // j < i},p j.val j.property

noncomputable def step (r : O→Request μ) (i : O) (p : ∀ j : O,j < i → Set (M μ)) : Set (M μ) := by
  classical
  exact if h : (Before μ i p).Countable ∧ FIP μ (Before μ i p) then
    (extend_exists μ h.1 h.2 (r i).1 (r i).2.1 (r i).2.2).choose
  else Before μ i p

lemma step_extends (r : O→Request μ) (i : O) (p : ∀ j : O,j < i → Set (M μ)) :
    Before μ i p⊆step μ r i p := by
  classical
  unfold step
  split
  next h => exact (extend_exists μ h.1 h.2 _ _ _).choose_spec.2.2.1
  next _ => exact Subset.rfl

noncomputable def Stage (r : O→Request μ) : O→Set (M μ) :=
  wellFounded_lt.fix (step μ r)

lemma Stage_eq (r : O→Request μ) (i : O) :
    Stage μ r i = step μ r i (fun j _ => Stage μ r j) := wellFounded_lt.fix_eq _ _

lemma stage_lt (r : O→Request μ) {i j : O} (h : i < j) : Stage μ r i⊆Stage μ r j := by
  rw [Stage_eq μ r j]
  apply Subset.trans ?_ (step_extends μ r j _)
  exact subset_iUnion (fun j : {j : O // j < _} => Stage μ r j.val) ⟨i,h⟩

lemma stage_mono (r : O→Request μ) : Monotone (Stage μ r) :=
  fun _ _ h => (lt_or_eq_of_le h).elim (stage_lt μ r) (fun h => h ▸ Subset.rfl)

lemma before_good (r : O→Request μ) (i : O) (hprev : ∀ j < i,
    (Stage μ r j).Countable ∧ FIP μ (Stage μ r j)) :
    (Before μ i (fun j _ => Stage μ r j)).Countable ∧ FIP μ (Before μ i (fun j _ => Stage μ r j)) := by
  let : Countable {j : O // j < i} := O_initial_countable i
  constructor
  · exact countable_iUnion (fun j => (hprev j.val j.property).1)
  · exact FIP_chain μ (fun j : {j : O // j < i} => Stage μ r j.val)
      (fun _ _ h => stage_mono μ r h) (fun j => (hprev j.val j.property).2)

lemma stage_good (r : O→Request μ) (i : O) : (Stage μ r i).Countable ∧ FIP μ (Stage μ r i) := by
  refine wellFounded_lt.induction (C := fun i : O => (Stage μ r i).Countable ∧ FIP μ (Stage μ r i)) i ?_
  intro i ih
  have hb := before_good μ r i ih
  rw [Stage_eq]
  unfold step
  rw [dite_eq_left hb]
  exact ⟨(extend_exists μ hb.1 hb.2 _ _ _).choose_spec.1,
    (extend_exists μ hb.1 hb.2 _ _ _).choose_spec.2.1⟩

lemma stage_processed (r : O→Request μ) (i : O) :
    ((r i).1∈Stage μ r i ∨ complM μ (r i).1∈Stage μ r i) ∧
    (LossConverges μ (r i).2.1 (r i).2.2 →
      FIP μ (PairFamily μ (Before μ i (fun j _ => Stage μ r j)) (r i).2.1 (r i).2.2) →
        ∃ n : ℕ→ℕ, StrictMono n ∧ interM μ (fun j => (r i).2.1 (n j))∈Stage μ r i) := by
  have hb := before_good μ r i (fun j _ => stage_good μ r j)
  rw [Stage_eq]
  unfold step
  rw [dite_eq_left hb]
  exact (extend_exists μ hb.1 hb.2 _ _ _).choose_spec.2.2.2

def Gen (G : Set (M μ)) : Set (M μ) :=
  {a | ∃ s : Finset (M μ), (↑s : Set (M μ))⊆G ∧ fm μ s ≤ᵐ[μ] (a : Set X)}

lemma Gen_contains {G : Set (M μ)} {a : M μ} (ha : a∈G) : a∈Gen μ G := by
  classical
  refine ⟨{a},by simpa,Eventually.of_forall (fun x hx => ?_)⟩
  exact (mem_fm μ).mp hx a (Finset.mem_singleton_self _)

lemma Gen_top (G : Set (M μ)) : topM μ∈Gen μ G :=
  ⟨∅,by simp,Eventually.of_forall (fun _ _ => mem_univ _)⟩

lemma Gen_upwards {G : Set (M μ)} {a b : M μ} (ha : a∈Gen μ G)
    (h : (a : Set X) ≤ᵐ[μ] (b : Set X)) : b∈Gen μ G := by
  obtain ⟨s,hs,hle⟩ := ha
  exact ⟨s,hs,hle.trans h⟩

lemma Gen_inf {G : Set (M μ)} {a b : M μ} (ha : a∈Gen μ G) (hb : b∈Gen μ G) :
    infM μ a b∈Gen μ G := by
  classical
  obtain ⟨s,hs,hle⟩ := ha
  obtain ⟨t,ht,hle'⟩ := hb
  refine ⟨s∪t,by simpa using union_subset hs ht,?_⟩
  rw [fm_union]
  exact ae_subset_inter hle hle'

lemma Gen_pos {G : Set (M μ)} (hG : FIP μ G) {a : M μ} (ha : a∈Gen μ G) :
    0 < μ (a : Set X) := by
  obtain ⟨s,hs,hle⟩ := ha
  exact (hG s hs).trans_le (measure_mono_ae hle)

lemma Gen_FIP {G : Set (M μ)} (hG : FIP μ G) : FIP μ (Gen μ G) := by
  classical
  intro s hs
  have H : ∃ t : Finset (M μ), (↑t : Set (M μ))⊆G ∧ fm μ t ≤ᵐ[μ] fm μ s := by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅,by simp,Eventually.of_forall (fun _ hx => hx)⟩
    | insert a s ha ih =>
      obtain ⟨t,ht,hle⟩ := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
      obtain ⟨c,hc,hale⟩ := hs (Finset.mem_insert_self _ _)
      refine ⟨c∪t,by simpa using union_subset hc ht,?_⟩
      rw [fm_union,fm_insert]
      exact ae_subset_inter hale hle
  obtain ⟨t,ht,hle⟩ := H
  exact (hG t ht).trans_le (measure_mono_ae hle)

def RepUltrafilter (U : Set (M μ)) : Prop :=
  topM μ∈U ∧ botM μ∉U ∧
  (∀ a b : M μ, a∈U → (a : Set X) ≤ᵐ[μ] (b : Set X) → b∈U) ∧
  (∀ a b : M μ, a∈U → b∈U → infM μ a b∈U) ∧
  (∀ a : M μ,a∈U ∨ complM μ a∈U)

def SequenceProperty (U : Set (M μ)) : Prop :=
  ∀ (a : ℕ→M μ) (b : M μ), (∀ i,a i∈U) → b∈U → LossConverges μ a b →
    ∃ n : ℕ→ℕ, StrictMono n ∧ interM μ (fun j => a (n j))∈U

lemma ultrafilter_from_enum (r : O→Request μ) (hr : Function.Surjective r) :
    ∃ U : Set (M μ), RepUltrafilter μ U ∧ SequenceProperty μ U := by
  classical
  let G := ⋃ i,Stage μ r i
  let U := Gen μ G
  have hG : FIP μ G := FIP_chain μ (Stage μ r) (stage_mono μ r) (fun i => (stage_good μ r i).2)
  have hS (i : O) : Stage μ r i⊆U := fun x hx => Gen_contains μ (mem_iUnion.mpr ⟨i,hx⟩)
  refine ⟨U,⟨Gen_top μ G,?_,fun _ _ => Gen_upwards μ,fun _ _ => Gen_inf μ,?_⟩,?_⟩
  · intro h
    have hp := Gen_pos μ hG h
    change 0 < μ (∅ : Set X) at hp
    simp at hp
  · intro a
    obtain ⟨i,hi⟩ := hr (a,(fun _ => a),a)
    have H := (stage_processed μ r i).1
    rw [hi] at H
    exact H.elim (fun h => Or.inl (hS i h)) (fun h => Or.inr (hS i h))
  · intro a b ha hb hc
    obtain ⟨i,hi⟩ := hr (b,a,b)
    have H := (stage_processed μ r i).2
    rw [hi] at H
    have hsub : PairFamily μ (Before μ i (fun j _ => Stage μ r j)) a b⊆U := by
      rintro x ((hx | hx) | hx)
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact hS j.val hj
      · exact hx ▸ hb
      · obtain ⟨j,rfl⟩ := hx
        exact ha j
    obtain ⟨n,hn,hq⟩ := H hc (FIP_mono μ (Gen_FIP μ hG) hsub)
    exact ⟨n,hn,hS i hq⟩

lemma measured_card [CountablyGenerated X] : Cardinal.mk (M μ)≤Cardinal.continuum := by
  have hc := Cardinal.le_aleph0_iff_set_countable.mpr (countable_countableGeneratingSet (α := X))
  have h := cardinal_measurableSet_le_continuum (hc.trans Cardinal.aleph0_le_continuum)
  rw [generateFrom_countableGeneratingSet] at h
  exact h

lemma request_card [CountablyGenerated X] : Cardinal.mk (Request μ)≤Cardinal.continuum := by
  have hM := measured_card μ
  have hSeq : Cardinal.mk (ℕ→M μ)≤Cardinal.continuum := by
    rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat,← Cardinal.continuum_power_aleph0]
    exact Cardinal.power_le_power_right hM
  have hPair : Cardinal.mk ((ℕ→M μ)×M μ)≤Cardinal.continuum := by
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' hSeq hM).trans_eq Cardinal.continuum_mul_self
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' hM hPair).trans_eq Cardinal.continuum_mul_self

lemma CH_rep_ultrafilter [CountablyGenerated X]
    (hCH : Cardinal.continuum=(Cardinal.aleph 1 : Cardinal.{0})) :
    ∃ U : Set (M μ), RepUltrafilter μ U ∧ SequenceProperty μ U := by
  have hle : Cardinal.mk (Request μ)≤Cardinal.mk O := (request_card μ).trans (hCH.trans O_card.symm).le
  obtain ⟨e⟩ := (Cardinal.le_def (Request μ) O).mp hle
  let : Nonempty (Request μ) := ⟨topM μ,(fun _ => topM μ),topM μ⟩
  exact ultrafilter_from_enum μ (Function.invFun e) (Function.leftInverse_invFun e.injective).surjective


/-- This separation quotient is exactly the algebra of measurable sets modulo
null symmetric difference, not an abstract Boolean algebra hypothesis. -/
abbrev B := SeparationQuotient (M μ)
abbrev mkB : M μ→B μ := SeparationQuotient.mk

lemma mkB_eq_iff (a b : M μ) :
    mkB μ a=mkB μ b ↔ (a : Set X) =ᵐ[μ] (b : Set X) := by
  rw [SeparationQuotient.mk_eq_mk,EMetric.inseparable_iff,MeasuredSets.edist_def,measure_symmDiff_eq_zero_iff]

def qLe : B μ→B μ→Prop :=
  SeparationQuotient.lift₂ (fun a b : M μ => (a : Set X) ≤ᵐ[μ] (b : Set X)) (by
    intro a b c d hac hbd
    have hA := (mkB_eq_iff μ a c).mp (SeparationQuotient.mk_eq_mk.mpr hac)
    have hB := (mkB_eq_iff μ b d).mp (SeparationQuotient.mk_eq_mk.mpr hbd)
    apply propext
    constructor
    · intro h
      filter_upwards [hA,hB,h] with x hx hy hz
      simpa [← hx,← hy] using hz
    · intro h
      filter_upwards [hA,hB,h] with x hx hy hz
      simpa [hx,hy] using hz)

def qInf : B μ→B μ→B μ :=
  SeparationQuotient.lift₂ (fun a b : M μ => mkB μ (infM μ a b)) (by
    intro a b c d hac hbd
    apply (mkB_eq_iff μ _ _).mpr
    exact ae_eq_set_inter
      ((mkB_eq_iff μ a c).mp (SeparationQuotient.mk_eq_mk.mpr hac))
      ((mkB_eq_iff μ b d).mp (SeparationQuotient.mk_eq_mk.mpr hbd)))

def qCompl : B μ→B μ :=
  SeparationQuotient.lift (fun a : M μ => mkB μ (complM μ a)) (by
    intro a b hab
    apply (mkB_eq_iff μ _ _).mpr
    exact ae_eq_set_compl_compl.mpr ((mkB_eq_iff μ a b).mp (SeparationQuotient.mk_eq_mk.mpr hab)))

def qTop : B μ := mkB μ (topM μ)
def qBot : B μ := mkB μ (botM μ)

lemma qLe_mk (a b : M μ) : qLe μ (mkB μ a) (mkB μ b) ↔ (a : Set X) ≤ᵐ[μ] (b : Set X) := Iff.rfl
lemma qInf_mk (a b : M μ) : qInf μ (mkB μ a) (mkB μ b)=mkB μ (infM μ a b) := rfl
lemma qCompl_mk (a : M μ) : qCompl μ (mkB μ a)=mkB μ (complM μ a) := rfl

/-- The usual ultrafilter axioms in the actual quotient Boolean operations. -/
def QuotUltrafilter (U : Set (B μ)) : Prop :=
  qTop μ∈U ∧ qBot μ∉U ∧
  (∀ a b : B μ,a∈U → qLe μ a b → b∈U) ∧
  (∀ a b : B μ,a∈U → b∈U → qInf μ a b∈U) ∧
  (∀ a : B μ,a∈U ∨ qCompl μ a∈U)

lemma image_mk_mem_iff {U : Set (M μ)} (hU : RepUltrafilter μ U) (a : M μ) :
    mkB μ a∈mkB μ '' U ↔ a∈U := by
  constructor
  · rintro ⟨b,hb,hab⟩
    have h := (mkB_eq_iff μ b a).mp hab
    apply hU.2.2.1 b a hb
    filter_upwards [h] with x hx hxb
    exact hx.mp hxb
  · exact mem_image_of_mem _

lemma quotient_UF {U : Set (M μ)} (hU : RepUltrafilter μ U) :
    QuotUltrafilter μ (mkB μ '' U) := by
  have hp := image_mk_mem_iff μ hU
  refine ⟨(hp _).mpr hU.1,fun h => hU.2.1 ((hp _).mp h),?_,?_,?_⟩
  · intro a b ha hle
    obtain ⟨a,rfl⟩ := SeparationQuotient.surjective_mk a
    obtain ⟨b,rfl⟩ := SeparationQuotient.surjective_mk b
    exact (hp b).mpr (hU.2.2.1 a b ((hp a).mp ha) ((qLe_mk μ a b).mp hle))
  · intro a b ha hb
    obtain ⟨a,rfl⟩ := SeparationQuotient.surjective_mk a
    obtain ⟨b,rfl⟩ := SeparationQuotient.surjective_mk b
    rw [qInf_mk]
    exact (hp _).mpr (hU.2.2.2.1 a b ((hp _).mp ha) ((hp _).mp hb))
  · intro a
    obtain ⟨a,rfl⟩ := SeparationQuotient.surjective_mk a
    rw [qCompl_mk]
    exact (hU.2.2.2.2 a).elim (fun h => Or.inl ((hp _).mpr h)) (fun h => Or.inr ((hp _).mpr h))

lemma q_separable [CountablyGenerated X] : TopologicalSpace.SeparableSpace (B μ) := by
  obtain ⟨D,hD,hDense⟩ := exists_countable_measureDense μ
  let : Countable D := hD
  let f : D→B μ := fun d => mkB μ ⟨d.val,hDense.measurable _ d.property⟩
  refine ⟨range f,countable_range f,?_⟩
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨s,rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨t,ht,hst⟩ := hDense.approx (s : Set X) s.2 (measure_ne_top _ _) ε hε
  let d : D := ⟨t,ht⟩
  refine ⟨f d,?_,⟨d,rfl⟩⟩
  rw [Metric.mem_ball]
  change dist (mkB μ ⟨t,hDense.measurable _ ht⟩) (mkB μ s)<ε
  change μ.real (t∆(s : Set X))<ε
  rw [Measure.real,show t∆(s : Set X)=(s : Set X)∆t from symmDiff_comm _ _]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hst |>.trans_le (by rw [ENNReal.toReal_ofReal hε.le])

def BoundedIn (U Y : Set (B μ)) : Prop :=
  ∃ q∈U,∀ y∈Y,qLe μ q y

lemma uncountable_has_bound [CountablyGenerated X] {U : Set (M μ)}
    (hU : RepUltrafilter μ U) (hP : SequenceProperty μ U)
    {S : Set (B μ)} (hS : ¬S.Countable) (hsub : S⊆mkB μ '' U) :
    ∃ Y : Set (B μ), Y.Infinite ∧ Y⊆S ∧ BoundedIn μ (mkB μ '' U) Y := by
  classical
  let : TopologicalSpace.SeparableSpace (B μ) := q_separable μ
  have H : ∃ b∈S, AccPt b (𝓟 S) := by
    by_contra! hn
    have hd : DiscreteTopology S := discreteTopology_of_noAccPts hn
    have hl : IsLindelof S := IsLindelof.of_coe
    exact hS (hl.countable hd)
  obtain ⟨b,hb,hacc⟩ := H
  have hbc : b∈closure (S\{b}) :=
    (accPt_principal_iff_clusterPt.mp hacc).mem_closure
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp hbc
  obtain ⟨b',hb'⟩ := SeparationQuotient.surjective_mk b
  have hh : ∀ j, ∃ a' : M μ, mkB μ a'=a j := fun j => SeparationQuotient.surjective_mk (a j)
  choose a' ha' using hh
  have ht' : Tendsto a' atTop (𝓝 b') := by
    apply EMetric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(EMetric.tendsto_nhds.mp ht) ε hε] with j hj
    rw [← SeparationQuotient.edist_mk]
    change edist (mkB μ (a' j)) (mkB μ b')<ε
    rw [ha' j,show mkB μ b'=b from hb']
    exact hj
  have hmem (j : ℕ) : a' j∈U := (image_mk_mem_iff μ hU _).mp (ha' j ▸ hsub (ha j).1)
  have hbm : b'∈U := (image_mk_mem_iff μ hU _).mp (by rw [show mkB μ b'=b from hb']; exact hsub hb)
  obtain ⟨n,hn,hq⟩ := hP a' b' hmem hbm (lossConverges_of_tendsto μ ht')
  let q := mkB μ (interM μ (fun j => a' (n j)))
  let Y := range (a ∘ n)
  refine ⟨Y,?_,?_,q,mem_image_of_mem _ hq,?_⟩
  · by_contra! hf
    have hYclosed : IsClosed Y := hf.isClosed
    have hconv : Tendsto (a ∘ n) atTop (𝓝 b) := ht.comp hn.tendsto_atTop
    obtain ⟨j,hj⟩ := hYclosed.mem_of_tendsto hconv (Eventually.of_forall (fun j => ⟨j,rfl⟩))
    exact (ha (n j)).2 hj
  · rintro y ⟨j,rfl⟩
    exact (ha (n j)).1
  · rintro y ⟨j,rfl⟩
    change qLe μ q (a (n j))
    rw [← ha' (n j)]
    apply (qLe_mk μ _ _).mpr
    exact Eventually.of_forall (fun x hx => mem_iInter.mp hx j)

def TukeyMaximal (U : Set (B μ)) : Prop :=
  ∃ f : Finset (B μ)→B μ, (∀ s,f s∈U) ∧
    ∀ A : Set (Finset (B μ)), (¬∃ t : Finset (B μ),∀ s∈A,s⊆t) →
      ¬ BoundedIn μ U (f '' A)

lemma not_tukey_of_bounds {U : Set (B μ)} (hB : ¬Countable (B μ))
    (h : ∀ S : Set (B μ), ¬S.Countable → S⊆U →
      ∃ Y : Set (B μ), Y.Infinite ∧ Y⊆S ∧ BoundedIn μ U Y) :
    ¬ TukeyMaximal μ U := by
  classical
  rintro ⟨f,hf,hT⟩
  let g : B μ→B μ := fun x => f {x}
  have hInf (I : Set (B μ)) (hI : I.Infinite) : ¬ BoundedIn μ U (g '' I) := by
    let A : Set (Finset (B μ)) := (fun x => {x}) '' I
    have hA : ¬∃ t : Finset (B μ),∀ s∈A,s⊆t := by
      rintro ⟨t,ht⟩
      apply hI
      apply t.finite_toSet.subset
      intro x hx
      exact ht {x} (mem_image_of_mem _ hx) (Finset.mem_singleton_self _)
    have he : f '' A = g '' I := image_image _ _ _
    rw [← he]
    exact hT A hA
  have hR : ¬ (range g).Countable := by
    intro hc
    let g' : B μ → range g := fun x => ⟨g x,⟨x,rfl⟩⟩
    let : Countable (range g) := hc
    apply hB
    apply Countable.of_preimage_singleton (f := g')
    intro y
    have H : (g' ⁻¹' {y}).Finite := by
      by_contra! hi
      apply hInf _ hi
      obtain ⟨x,hx⟩ := y.property
      refine ⟨y.val,hx ▸ hf {x},?_⟩
      rintro z ⟨w,hw,rfl⟩
      have he : g w=y.val := congrArg Subtype.val (show g' w=y from hw)
      obtain ⟨a,ha⟩ := SeparationQuotient.surjective_mk y.val
      rw [he,← ha]
      exact (qLe_mk μ a a).mpr (Eventually.of_forall (fun _ hx => hx))
    exact H.countable
  obtain ⟨Y,hYi,hYR,hbound⟩ := h (range g) hR (by rintro _ ⟨x,rfl⟩; exact hf _)
  have he : g '' (g ⁻¹' Y)=Y := image_preimage_eq_of_subset hYR
  have hi : (g ⁻¹' Y).Infinite := by
    by_contra! hfin
    exact hYi (he ▸ hfin.image g)
  apply hInf _ hi
  rwa [he]

theorem CH_measure_quotient_nonmaximal [CountablyGenerated X] (hB : ¬Countable (B μ))
    (hCH : Cardinal.continuum=(Cardinal.aleph 1 : Cardinal.{0})) :
    ∃ U : Set (B μ), QuotUltrafilter μ U ∧ ¬TukeyMaximal μ U := by
  obtain ⟨U,hU,hP⟩ := CH_rep_ultrafilter μ hCH
  exact ⟨mkB μ '' U,quotient_UF μ hU,not_tukey_of_bounds μ hB (fun _ hS hsub => uncountable_has_bound μ hU hP hS hsub)⟩


end Generic

open ProbabilityTheory

abbrev Cantor := ℕ→Bool
def half : unitInterval := ⟨(1/2 : ℝ),by norm_num,by norm_num⟩
def fairCoin : Measure Bool := bernoulliMeasure true false half
local instance : IsProbabilityMeasure fairCoin := inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false half))

/-- The standard fair-coin countably infinite product probability. -/
def randomMeasure : Measure Cantor := Measure.infinitePi (fun _ : ℕ => fairCoin)
local instance : IsProbabilityMeasure randomMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => fairCoin)))

lemma fairCoin_singleton (b : Bool) : fairCoin {b}=1/2 := by
  have hp : unitInterval.toNNReal half = (2:ℝ≥0)⁻¹ := by
    apply Subtype.ext
    change (1/2:ℝ) = (2:ℝ)⁻¹
    norm_num
  have hq : unitInterval.toNNReal (unitInterval.symm half) = (2:ℝ≥0)⁻¹ := by
    apply Subtype.ext
    change 1 - (1/2:ℝ) = (2:ℝ)⁻¹
    norm_num
  cases b
  · rw [fairCoin,bernoulliMeasure_apply_of_notMem_of_mem half (measurableSet_singleton _) (by simp) (by simp),hq,ENNReal.coe_inv_two]
    norm_num
  · rw [fairCoin,bernoulliMeasure_apply_of_mem_of_notMem half (measurableSet_singleton _) (by simp) (by simp),hp,ENNReal.coe_inv_two]
    norm_num

def cell (n : ℕ) : Set Cantor :=
  Set.pi (↑(Finset.range (n+1)) : Set ℕ) (fun i => {if i=n then true else false})

lemma cell_measurable (n : ℕ) : MeasurableSet (cell n) :=
  (measurableSet_pi (countable_coe_iff.mp inferInstance)).mpr
    (Or.inl (fun _ _ => measurableSet_singleton _))

lemma cell_mass (n : ℕ) : randomMeasure (cell n)=(1/2)^(n+1) := by
  unfold cell randomMeasure
  rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp [fairCoin_singleton]

lemma cell_pos (n : ℕ) : 0<randomMeasure (cell n) := by
  rw [cell_mass]
  exact ENNReal.pow_pos (by norm_num) _

lemma cell_disjoint {i j : ℕ} (h : i≠j) : Disjoint (cell i) (cell j) := by
  apply disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne h with hij | hij
  · have h1 := (mem_pi.mp hi) i (by simp)
    have h2 := (mem_pi.mp hj) i (by simp; omega)
    simp [h] at h1 h2
    rw [h1] at h2
    contradiction
  · have h1 := (mem_pi.mp hi) j (by simp; omega)
    have h2 := (mem_pi.mp hj) j (by simp)
    simp [h.symm] at h1 h2
    rw [h2] at h1
    contradiction

def codedSet (x : Cantor) : M randomMeasure :=
  ⟨⋃ n,if x n then cell n else ∅,MeasurableSet.iUnion (fun n => by split <;> simp [cell_measurable])⟩

lemma cell_subset_coded {x : Cantor} {n : ℕ} (h : x n=true) :
    cell n⊆(codedSet x : Set Cantor) := by
  intro y hy
  change y∈⋃ n,if x n then cell n else ∅
  exact mem_iUnion.mpr ⟨n,by simp [h,hy]⟩

lemma cell_not_coded {x : Cantor} {n : ℕ} (h : x n=false) :
    Disjoint (cell n) (codedSet x : Set Cantor) := by
  apply disjoint_left.mpr
  intro y hy hy'
  change y∈⋃ m,if x m then cell m else ∅ at hy'
  obtain ⟨m,hm⟩ := mem_iUnion.mp hy'
  by_cases hnm : n=m
  · subst m
    simp [h] at hm
  · have hm' : y∈cell m := by split at hm <;> simp_all
    exact (disjoint_left.mp (cell_disjoint hnm)) hy hm'

lemma random_quotient_uncountable : ¬Countable (B randomMeasure) := by
  classical
  have hInj : Function.Injective (fun x : Cantor => mkB randomMeasure (codedSet x)) := by
    intro x y hxy
    have hnull := measure_symmDiff_eq_zero_iff.mpr ((mkB_eq_iff randomMeasure _ _).mp hxy)
    funext n
    by_contra h
    have hcell : cell n⊆((codedSet x : Set Cantor)∆(codedSet y : Set Cantor)) := by
      intro z hz
      cases hx : x n <;> cases hy : y n
      · exact False.elim (h (hx.trans hy.symm))
      · exact Or.inr ⟨cell_subset_coded hy hz,fun h' => disjoint_left.mp (cell_not_coded hx) hz h'⟩
      · exact Or.inl ⟨cell_subset_coded hx hz,fun h' => disjoint_left.mp (cell_not_coded hy) hz h'⟩
      · exact False.elim (h (hx.trans hy.symm))
    have hz := measure_mono (μ := randomMeasure) hcell
    rw [hnull] at hz
    exact (not_lt_of_ge hz) (cell_pos n)
  intro h
  let : Countable (B randomMeasure) := h
  have hc : Countable Cantor := hInj.countable
  have hcard : Cardinal.mk Cantor=Cardinal.continuum := by
    rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat,Cardinal.mk_bool,Cardinal.two_power_aleph0]
  have hle := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [hcard] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

/-- Brendle–Parente Question 5.3: CH gives a non-Tukey-maximal ultrafilter
on the genuine random algebra of Borel sets of the fair-coin Cantor cube
modulo null symmetric difference. -/
theorem BrendleParente_Q5_3 (hCH : Cardinal.continuum=(Cardinal.aleph 1 : Cardinal.{0})) :
    ∃ U : Set (B randomMeasure), QuotUltrafilter randomMeasure U ∧ ¬TukeyMaximal randomMeasure U :=
  CH_measure_quotient_nonmaximal randomMeasure random_quotient_uncountable hCH

#print axioms BrendleParente_Q5_3

end
end MeasureAlgebraCHNonmaximal
