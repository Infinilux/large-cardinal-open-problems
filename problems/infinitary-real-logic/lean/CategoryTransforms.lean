import QuantitativeDiagramSeparation
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
Category Vaught transforms. We work on all of Baire space rather than
its comeager set of surjections; their category essential bounds agree.
A countably complete residual filter gives the exact essential bounds
as eventual inequalities. The nontrivial lower/upper exchange is
proved from the Baire property for Borel functions.
-/
namespace QuantitativeRepresentation

open Set Function Filter
open scoped Topology
noncomputable section

abbrev Cyl (n : ℕ) (u : Baire) : Set Baire := {g | ∀ i<n, g i=u i}

lemma cyl_isOpen (n : ℕ) (u : Baire) : IsOpen (Cyl n u) := by
  exact PiNat.isOpen_cylinder _ _ _

lemma cyl_self (n : ℕ) (u : Baire) : u∈Cyl n u := fun _ _ => rfl

lemma cyl_basis {U : Set Baire} (hU : IsOpen U) {u : Baire} (hu : u∈U) :
    ∃ n, Cyl n u⊆U := by
  obtain ⟨v,⟨w,n,rfl⟩,hu',hv⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open hu hU
  exact ⟨n,fun x hx => hv (fun i hi => (hx i hi).trans (hu' i hi))⟩

def cat (n : ℕ) (u : Baire) : Filter Baire := residual _ ⊓ 𝓟 (Cyl n u)

instance cat_countable (n : ℕ) (u : Baire) : CountableInterFilter (cat n u) := by
  unfold cat; infer_instance

instance cat_neBot (n : ℕ) (u : Baire) : NeBot (cat n u) := by
  apply inf_principal_neBot_iff.2
  intro A hA
  exact (inter_comm _ _) ▸ (dense_of_mem_residual hA).inter_open_nonempty _ (cyl_isOpen _ _) ⟨u,cyl_self _ _⟩

lemma cat_mono {n m : ℕ} {u v : Baire} (hn : n≤m) (hv : v∈Cyl n u) :
    cat m v≤cat n u := by
  unfold cat
  apply inf_le_inf_left
  exact principal_mono.2 fun g hg i hi => (hg i (lt_of_lt_of_le hi hn)).trans (hv i hi)

lemma cat_eq_of_cyl {n : ℕ} {u v : Baire} (h : v∈Cyl n u) : cat n u=cat n v := by
  exact le_antisymm (cat_mono le_rfl (fun i hi => (h i hi).symm)) (cat_mono le_rfl h)

lemma cyl_eq_prefWord (n : ℕ) (u : Baire) : Cyl n u=cylinder (prefWord u n) := by
  ext g
  constructor
  · intro hg i
    have h := hg i.val (by simpa using i.isLt)
    simpa using h
  · intro hg i hi
    have h := hg ⟨i,by simpa using hi⟩
    simpa using h

instance measurableBaire : MeasurableSpace Baire := borel _
instance borelBaire : BorelSpace Baire := ⟨rfl⟩

def EssSup {α : Type*} (F : Filter α) (h : α→ℝ) : ℝ :=
  sInf {a : ℝ | ∀ᶠ x in F, h x≤a}

def EssInf {α : Type*} (F : Filter α) (h : α→ℝ) : ℝ :=
  -EssSup F (fun x => -h x)

private lemma upper_nonempty {α : Type*} (F : Filter α) {h : α→ℝ} {B : ℝ}
    (hb : ∀ x, |h x|≤B) : ({a : ℝ | ∀ᶠ x in F, h x≤a}).Nonempty :=
  ⟨B,Eventually.of_forall fun x => (abs_le.1 (hb x)).2⟩

private lemma upper_bdd {α : Type*} (F : Filter α) [NeBot F] {h : α→ℝ} {B : ℝ}
    (hb : ∀ x, |h x|≤B) : BddBelow {a : ℝ | ∀ᶠ x in F, h x≤a} := by
  refine ⟨-B,?_⟩
  intro a ha
  obtain ⟨x,hx⟩ := (show ∀ᶠ x in F, h x≤a from ha).exists
  exact (abs_le.1 (hb x)).1.trans hx

lemma EssSup_le {α : Type*} {F : Filter α} [NeBot F] {h : α→ℝ} {B t : ℝ}
    (hb : ∀ x, |h x|≤B) (ht : ∀ᶠ x in F, h x≤t) : EssSup F h≤t :=
  csInf_le (upper_bdd F hb) ht

lemma EssSup_bounded {α : Type*} (F : Filter α) [NeBot F] {h : α→ℝ} {B : ℝ}
    (hb : ∀ x, |h x|≤B) : |EssSup F h|≤B :=
  abs_le.2 ⟨le_csInf (upper_nonempty F hb) (fun t ht => by
    obtain ⟨x,hx⟩ := (show ∀ᶠ x in F, h x≤t from ht).exists
    exact (abs_le.1 (hb x)).1.trans hx),
    EssSup_le hb (Eventually.of_forall fun x => (abs_le.1 (hb x)).2)⟩

lemma eventually_le_EssSup {α : Type*} (F : Filter α) [NeBot F] [CountableInterFilter F]
    {h : α→ℝ} {B : ℝ} (hb : ∀ x, |h x|≤B) :
    ∀ᶠ x in F, h x≤EssSup F h := by
  classical
  have hq : ∀ q : ℚ, ∀ᶠ x in F, EssSup F h<q → h x≤q := by
    intro q
    by_cases hlt : EssSup F h<q
    · obtain ⟨a,ha,haq⟩ := exists_lt_of_csInf_lt (upper_nonempty F hb) hlt
      exact (show ∀ᶠ x in F, h x≤a from ha).mono fun x hx _ => hx.trans haq.le
    · exact Eventually.of_forall fun _ h => False.elim (hlt h)
  filter_upwards [eventually_countable_forall.2 hq] with x hx
  by_contra hn
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (lt_of_not_ge hn)
  exact hq2.not_ge (hx q hq1)

lemma EssInf_bounded {α : Type*} (F : Filter α) [NeBot F] {h : α→ℝ} {B : ℝ}
    (hb : ∀ x, |h x|≤B) : |EssInf F h|≤B := by
  rw [EssInf,abs_neg]
  exact EssSup_bounded F fun x => by simpa using hb x

lemma eventually_EssInf_le {α : Type*} (F : Filter α) [NeBot F] [CountableInterFilter F]
    {h : α→ℝ} {B : ℝ} (hb : ∀ x, |h x|≤B) :
    ∀ᶠ x in F, EssInf F h≤h x := by
  have hh := eventually_le_EssSup F (h := fun x => -h x) (B := B) (fun x => by simpa using hb x)
  exact hh.mono fun x hx => by unfold EssInf; linarith

lemma le_EssInf {α : Type*} {F : Filter α} [NeBot F] {h : α→ℝ} {B t : ℝ}
    (hb : ∀ x, |h x|≤B) (ht : ∀ᶠ x in F, t≤h x) : t≤EssInf F h := by
  unfold EssInf
  have hh := EssSup_le (h := fun x => -h x) (B := B) (fun x => by simpa using hb x)
    (ht.mono fun x hx => neg_le_neg hx)
  linarith

lemma EssSup_congr {α} {F : Filter α} {h g : α→ℝ} (he : h=ᶠ[F]g) :
    EssSup F h=EssSup F g := by
  unfold EssSup
  congr 1
  ext t
  constructor <;> intro ht
  · filter_upwards [he,ht] with x hx ht; exact hx.symm ▸ ht
  · filter_upwards [he,ht] with x hx ht; exact hx ▸ ht

lemma EssInf_congr {α} {F : Filter α} {h g : α→ℝ} (he : h=ᶠ[F]g) :
    EssInf F h=EssInf F g := congrArg Neg.neg (EssSup_congr (he.mono fun _ hx => congrArg Neg.neg hx))

lemma EssSup_const {α} (F : Filter α) [NeBot F] (t : ℝ) : EssSup F (fun _ => t)=t := by
  unfold EssSup
  have hh : {a : ℝ | ∀ᶠ _x : α in F, t≤a}=Ici t := by ext a; simp
  rw [hh,csInf_Ici]

lemma EssInf_const {α} (F : Filter α) [NeBot F] (t : ℝ) : EssInf F (fun _ => t)=t := by
  simp [EssInf,EssSup_const]

lemma EssSup_iSup {α : Type*} (F : Filter α) [NeBot F] [CountableInterFilter F]
    {fs : ℕ→α→ℝ} {B : ℝ} (hb : ∀ n x, |fs n x|≤B) :
    EssSup F (fun x => ⨆ n, fs n x) = ⨆ n, EssSup F (fs n) := by
  have hbound : ∀ x, |⨆ n, fs n x|≤B :=
    fun x => abs_le.2 (bounded_iSup _ fun n => abs_le.1 (hb n x))
  have hboundE : ∀ n, |EssSup F (fs n)|≤B := fun n => EssSup_bounded F (hb n)
  have hEbb : BddAbove (range fun n => EssSup F (fs n)) :=
    ⟨B,by rintro _ ⟨n,rfl⟩; exact (abs_le.1 (hboundE n)).2⟩
  apply le_antisymm
  · apply EssSup_le hbound
    filter_upwards [eventually_countable_forall.2 (fun n => eventually_le_EssSup F (hb n))] with x hx
    exact ciSup_le fun n => (hx n).trans (le_ciSup hEbb n)
  · apply ciSup_le
    intro n
    apply EssSup_le (hb n)
    filter_upwards [eventually_le_EssSup F hbound] with x hx
    exact (le_ciSup (⟨B,by rintro _ ⟨n,rfl⟩; exact (abs_le.1 (hb n x)).2⟩ :
      BddAbove (range fun n => fs n x)) n).trans hx

lemma EssInf_iInf {α : Type*} (F : Filter α) [NeBot F] [CountableInterFilter F]
    {fs : ℕ→α→ℝ} {B : ℝ} (hb : ∀ n x, |fs n x|≤B) :
    EssInf F (fun x => ⨅ n, fs n x) = ⨅ n, EssInf F (fs n) := by
  have hbound : ∀ x, |⨅ n, fs n x|≤B :=
    fun x => abs_le.2 (bounded_iInf _ fun n => abs_le.1 (hb n x))
  have hboundE : ∀ n, |EssInf F (fs n)|≤B := fun n => EssInf_bounded F (hb n)
  have hEbb : BddBelow (range fun n => EssInf F (fs n)) :=
    ⟨-B,by rintro _ ⟨n,rfl⟩; exact (abs_le.1 (hboundE n)).1⟩
  apply le_antisymm
  · apply le_ciInf
    intro n
    apply le_EssInf (hb n)
    filter_upwards [eventually_EssInf_le F hbound] with x hx
    exact hx.trans (ciInf_le (⟨-B,by rintro _ ⟨n,rfl⟩; exact (abs_le.1 (hb n x)).1⟩ :
      BddBelow (range fun n => fs n x)) n)
  · apply le_EssInf hbound
    filter_upwards [eventually_countable_forall.2 (fun n => eventually_EssInf_le F (hb n))] with x hx
    exact le_ciInf fun n => (ciInf_le hEbb n).trans (hx n)

/-- On a basic cylinder, the essential infimum is the infimum over
longer cylinders of their essential suprema. No measure is substituted
for the category filter. -/
theorem cat_EssInf_exchange (h : Baire→ℝ) (hm : Measurable h) {B : ℝ}
    (hb : ∀ x, |h x|≤B) (n : ℕ) (u : Baire) :
    EssInf (cat n u) h =
      ⨅ k : ℕ, ⨅ v : Cyl n u, EssSup (cat (n+k) v.val) h := by
  classical
  let e := EssInf (cat n u) h
  have hsub : ∀ k (v : Cyl n u), cat (n+k) v.val≤cat n u :=
    fun k v => cat_mono (Nat.le_add_right _ _) v.property
  have hl : ∀ k (v : Cyl n u), e≤EssSup (cat (n+k) v.val) h := by
    intro k v
    have hg := (eventually_EssInf_le (cat n u) hb).filter_mono (hsub k v)
    have hs := eventually_le_EssSup (cat (n+k) v.val) hb
    obtain ⟨g,hg,hs⟩ := (hg.and hs).exists
    exact hg.trans hs
  have hB : ∀ k, ∀ v : Cyl n u, |EssSup (cat (n+k) v.val) h|≤B := fun k v => EssSup_bounded _ hb
  have : Nonempty (Cyl n u) := ⟨⟨u,cyl_self _ _⟩⟩
  have hbb1 : ∀ k, BddBelow (range fun v : Cyl n u => EssSup (cat (n+k) v.val) h) :=
    fun k => ⟨-B,by rintro _ ⟨v,rfl⟩; exact (abs_le.1 (hB k v)).1⟩
  have hbb2 : BddBelow (range fun k : ℕ => ⨅ v : Cyl n u, EssSup (cat (n+k) v.val) h) :=
    ⟨-B,by rintro _ ⟨k,rfl⟩; exact le_ciInf fun v => (abs_le.1 (hB k v)).1⟩
  apply le_antisymm
  · exact le_ciInf fun k => le_ciInf fun v => hl k v
  · by_contra hn
    have hlt : e < (⨅ k : ℕ, ⨅ v : Cyl n u, EssSup (cat (n+k) v.val) h) := lt_of_not_ge hn
    obtain ⟨q,hq1,hq2⟩ := exists_between hlt
    have hnot : ¬ ∀ᶠ x in cat n u, q≤h x := by
      intro ht
      exact hq1.not_ge (le_EssInf hb ht)
    let A := {x | h x<q}
    obtain ⟨O,hO,hAO⟩ := (measurableSet_lt hm measurable_const).residualEq_isOpen
    have hAO' : A =ᶠ[residual Baire] O := hAO
    have hnO : (O∩Cyl n u).Nonempty := by
      by_contra hnO
      have he : ∀ᶠ x in residual Baire, x∈Cyl n u → q≤h x := by
        filter_upwards [hAO'.mem_iff] with x hx hxU
        apply le_of_not_gt
        intro hxA
        exact hnO ⟨x,hx.1 (show x∈A from hxA),hxU⟩
      exact hnot (eventually_inf_principal.2 he)
    obtain ⟨v,hvO,hvU⟩ := hnO
    obtain ⟨m,hm⟩ := cyl_basis (hO.inter (cyl_isOpen _ _)) ⟨hvO,hvU⟩
    let k := m
    have hsub' : Cyl (n+k) v⊆O := fun g hg => (hm (fun i hi => hg i (by dsimp [k]; omega))).1
    have he : ∀ᶠ x in cat (n+k) v, h x≤q := by
      apply eventually_inf_principal.2
      filter_upwards [hAO'.mem_iff] with x hx hxC
      exact le_of_lt (show x∈A from hx.2 (hsub' hxC))
    have hess := EssSup_le hb he
    have hh1 := ciInf_le hbb2 k
    have hh2 := ciInf_le (hbb1 k) (⟨v,hvU⟩ : Cyl n u)
    exact hq2.not_ge (hh1.trans (hh2.trans hess))

lemma neg_iInf_eq_iSup {α : Type*} [Nonempty α] (f : α→ℝ) {B : ℝ}
    (hb : ∀ a, |f a|≤B) : -(⨅ a,f a)=⨆ a,-f a := by
  have hl : BddBelow (range f) := ⟨-B,by rintro _ ⟨a,rfl⟩; exact (abs_le.1 (hb a)).1⟩
  have hu : BddAbove (range fun a => -f a) := ⟨B,by
    rintro _ ⟨a,rfl⟩; linarith [(abs_le.1 (hb a)).1]⟩
  apply le_antisymm
  · have hh : -(⨆ a,-f a)≤⨅ a,f a := le_ciInf fun a => by
      have hh := le_ciSup hu a
      linarith
    linarith
  · exact ciSup_le fun a => neg_le_neg (ciInf_le hl a)

theorem cat_EssSup_exchange (h : Baire→ℝ) (hm : Measurable h) {B : ℝ}
    (hb : ∀ x, |h x|≤B) (n : ℕ) (u : Baire) :
    EssSup (cat n u) h =
      ⨆ k : ℕ, ⨆ v : Cyl n u, EssInf (cat (n+k) v.val) h := by
  have : Nonempty (Cyl n u) := ⟨⟨u,cyl_self _ _⟩⟩
  have hh := cat_EssInf_exchange (fun x => -h x) hm.neg
    (B := B) (fun x => by simpa using hb x) n u
  have hf : ∀ k (v : Cyl n u), |EssSup (cat (n+k) v.val) (fun x => -h x)|≤B :=
    fun k v => EssSup_bounded _ (fun x => by simpa using hb x)
  have hb' : ∀ k, |⨅ v : Cyl n u, EssSup (cat (n+k) v.val) (fun x => -h x)|≤B :=
    fun k => abs_le.2 (bounded_iInf _ fun v => abs_le.1 (hf k v))
  have he : EssInf (cat n u) (fun x => -h x) = -EssSup (cat n u) h := by
    simp [EssInf]
  rw [he] at hh
  have hneg := congrArg Neg.neg hh
  rw [neg_neg,neg_iInf_eq_iSup _ hb'] at hneg
  simp only [neg_iInf_eq_iSup _ (hf _)] at hneg
  exact hneg

lemma surjections_residual : ∀ᶠ g : Baire in residual Baire, Surjective g := by
  apply eventually_countable_forall.2
  intro j
  let A : Set Baire := {g | ∃ k, g k=j}
  have hOpen : IsOpen A := by
    have he : A = ⋃ k : ℕ, {g | g k=j} := by ext; simp [A]
    rw [he]
    apply isOpen_iUnion
    intro k
    change IsOpen ((fun g : Baire => g k) ⁻¹' ({j} : Set ℕ))
    exact (isOpen_discrete _).preimage (continuous_apply k)
  have hDense : Dense A := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨u,hu⟩ := hne
    obtain ⟨n,hn⟩ := cyl_basis hU hu
    let g := Function.update u n j
    have hg : g∈Cyl n u := fun i hi => Function.update_of_ne hi.ne _ _
    exact ⟨g,hn hg,n,Function.update_self _ _ _⟩
  exact residual_of_dense_open hOpen hDense

lemma eventually_mem_cyl (n : ℕ) (u : Baire) : ∀ᶠ g in cat n u, g∈Cyl n u :=
  by
  exact (inf_le_right : cat n u≤𝓟 (Cyl n u)) (mem_principal_self _)

lemma local_EssSup (h : Baire→ℝ) {B : ℝ} (hb : ∀ g, |h g|≤B)
    (n : ℕ) (u : Baire) (m : ℕ)
    (hloc : ∀ v g : Baire, g∈Cyl m v→h g=h v) :
    EssSup (cat n u) h=⨆ v : Cyl n u,h v.val := by
  have : Nonempty (Cyl n u) := ⟨⟨u,cyl_self _ _⟩⟩
  have hB : BddAbove (range fun v : Cyl n u => h v.val) :=
    ⟨B,by rintro _ ⟨v,rfl⟩; exact (abs_le.1 (hb v.val)).2⟩
  apply le_antisymm
  · apply EssSup_le hb
    filter_upwards [eventually_mem_cyl n u] with v hv
    exact le_ciSup hB ⟨v,hv⟩
  · apply ciSup_le
    intro v
    let N := max n m
    have ht : cat N v.val≤cat n u := cat_mono (le_max_left _ _) v.property
    have he : ∀ᶠ g in cat N v.val, h g=h v.val := by
      filter_upwards [eventually_mem_cyl N v.val] with g hg
      exact hloc _ _ (fun i hi => hg i (lt_of_lt_of_le hi (le_max_right _ _)))
    have hbnd := (eventually_le_EssSup (cat n u) hb).filter_mono ht
    obtain ⟨g,hg,hg'⟩ := (he.and hbnd).exists
    exact hg ▸ hg'

lemma local_EssInf (h : Baire→ℝ) {B : ℝ} (hb : ∀ g, |h g|≤B)
    (n : ℕ) (u : Baire) (m : ℕ)
    (hloc : ∀ v g : Baire, g∈Cyl m v→h g=h v) :
    EssInf (cat n u) h=⨅ v : Cyl n u,h v.val := by
  have : Nonempty (Cyl n u) := ⟨⟨u,cyl_self _ _⟩⟩
  have hB : BddBelow (range fun v : Cyl n u => h v.val) :=
    ⟨-B,by rintro _ ⟨v,rfl⟩; exact (abs_le.1 (hb v.val)).1⟩
  apply le_antisymm
  · apply le_ciInf
    intro v
    let N := max n m
    have ht : cat N v.val≤cat n u := cat_mono (le_max_left _ _) v.property
    have he : ∀ᶠ g in cat N v.val, h g=h v.val := by
      filter_upwards [eventually_mem_cyl N v.val] with g hg
      exact hloc _ _ (fun i hi => hg i (lt_of_lt_of_le hi (le_max_right _ _)))
    have hbnd := (eventually_EssInf_le (cat n u) hb).filter_mono ht
    obtain ⟨g,hg,hg'⟩ := (he.and hbnd).exists
    exact hg ▸ hg'
  · apply le_EssInf hb
    filter_upwards [eventually_mem_cyl n u] with v hv
    exact ciInf_le hB ⟨v,hv⟩

#print axioms cat_EssInf_exchange
#print axioms cat_EssSup_exchange
#print axioms surjections_residual

end
end QuantitativeRepresentation
