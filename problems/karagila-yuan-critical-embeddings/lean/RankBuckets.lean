import ActualNameBridge
import Mathlib.SetTheory.Ordinal.Family

namespace UniformSupportChoice.ActualNameBridge

open KYForcingNames
open scoped Ordinal

universe u v
variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]

/-- The ordinal rank of the tree of a raw forcing name, ignoring
edge labels but not changing the branch indices. -/
noncomputable def rawRank : RawName P → Ordinal.{u}
  | ⟨J, _, c⟩ => ⨆ j : J, rawRank (c j) + 1

theorem rawRank_bisim : ∀ {a b : RawName P}, a.Bisim b → rawRank a = rawRank b
  | ⟨J, _, c⟩, ⟨K, _, d⟩, h => by
    obtain ⟨hl,hr⟩ := RawName.bisim_iff.mp h
    change (⨆ j : J, rawRank (c j) + 1) = ⨆ k : K, rawRank (d k) + 1
    apply le_antisymm
    · refine Ordinal.iSup_le (fun j => ?_)
      obtain ⟨k,_,he⟩ := hl j
      rw [rawRank_bisim (a := c j) (b := d k) he]
      exact Ordinal.le_iSup (fun t : K => rawRank (d t) + 1) k
    · refine Ordinal.iSup_le (fun k => ?_)
      obtain ⟨j,_,he⟩ := hr k
      rw [← rawRank_bisim (a := c j) (b := d k) he]
      exact Ordinal.le_iSup (fun t : J => rawRank (c t) + 1) j

noncomputable def nameRank (a : Name P) : Ordinal.{u} :=
  Quotient.lift rawRank (fun _ _ h => rawRank_bisim h) a

@[simp] theorem nameRank_mk (a : RawName P) : nameRank (Name.mk a) = rawRank a := rfl

theorem rawRank_relabel (f : P → P) : ∀ a : RawName P, rawRank (RawName.relabel f a) = rawRank a
  | ⟨J,l,c⟩ => by
    change (⨆ j : J, rawRank (RawName.relabel f (c j)) + 1) = ⨆ j : J, rawRank (c j) + 1
    congr 1
    funext j
    rw [rawRank_relabel f (c j)]

theorem nameRank_smul (g : G) (a : Name P) : nameRank (g • a) = nameRank a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    exact rawRank_relabel (g • ·) a

theorem nameRank_lt_of_child {a b : Name P} (h : Name.Child a b) :
    nameRank a < nameRank b := by
  induction b using Quotient.inductionOn with
  | _ b =>
    rcases b with ⟨J,l,c⟩
    obtain ⟨p,j,hej⟩ := h
    have ha : Name.mk (c j) = a := congrArg Prod.snd hej
    rw [← ha]
    change rawRank (c j) < ⨆ j : J, rawRank (c j) + 1
    exact (lt_add_one _).trans_le (Ordinal.le_iSup (fun j : J => rawRank (c j) + 1) j)

def rankLevel (P : Type u) (ρ : Ordinal.{u}) : Set (Name P) :=
  {a | nameRank a ≤ ρ}

def belowRank (P : Type u) (ρ : Ordinal.{u}) : Set (Name P) :=
  {a | nameRank a < ρ}

theorem belowRank_eq_iUnion (ρ : Ordinal.{u}) :
    belowRank P ρ = ⋃ o : Set.Iio ρ, rankLevel P o.val := by
  ext a
  simp only [Set.mem_iUnion]
  constructor
  · intro ha
    exact ⟨⟨nameRank a,Set.mem_Iio.mpr ha⟩,(show nameRank a ≤ nameRank a from le_rfl)⟩
  · rintro ⟨o,ho⟩
    exact (show nameRank a ≤ o.val from ho).trans_lt o.property

/-- Every bounded level is small in the universe of its branch indices.
Immediate entries inject this level into the powerset over a small
set of earlier names; no set of all forcing names is used. -/
theorem rankLevel_small (ρ : Ordinal.{u}) : Small.{u} (rankLevel P ρ) := by
  refine wellFounded_lt.induction (C := fun o : Ordinal.{u} => Small.{u} (rankLevel P o)) ρ ?_
  intro ρ ih
  let _ (o : Set.Iio ρ) : Small.{u} (rankLevel P o.val) := ih o.val (Set.mem_Iio.mp o.property)
  let _ : Small.{u} (belowRank P ρ) := by
    rw [belowRank_eq_iUnion]
    infer_instance
  let f : rankLevel P ρ → Set (P × belowRank P ρ) :=
    fun a => {q | (q.1,q.2.val) ∈ Name.entries a.val}
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Name.eq_iff_entries.mpr
    ext ⟨p,c⟩
    constructor
    · intro hpc
      have hc : c ∈ belowRank P ρ := (nameRank_lt_of_child ⟨p,hpc⟩).trans_le a.property
      have hz : (p,⟨c,hc⟩) ∈ f a := hpc
      have hz' := h ▸ hz
      exact hz'
    · intro hpc
      have hc : c ∈ belowRank P ρ := (nameRank_lt_of_child ⟨p,hpc⟩).trans_le b.property
      have hz : (p,⟨c,hc⟩) ∈ f b := hpc
      have hz' := h.symm ▸ hz
      exact hz'
  exact small_of_injective hf

theorem belowRank_small (ρ : Ordinal.{u}) : Small.{u} (belowRank P ρ) := by
  let _ : Small.{u} (rankLevel P ρ) := rankLevel_small ρ
  exact small_subset (s := rankLevel P ρ) (fun _ h => (show _ < ρ from h).le)

theorem rank_bucket_small (H : ℕ → Subgroup G) (ρ : Ordinal.{u}) (n : ℕ) :
    Small.{u} (bucket H child (fun a : Name P => nameRank a < ρ) n) := by
  let _ : Small.{u} (belowRank P ρ) := belowRank_small ρ
  exact small_subset (s := belowRank P ρ) (fun _ h => h.1)

theorem nameRank_le_of_descendant {a b : Name P} (h : Relation.ReflTransGen child a b) :
    nameRank b ≤ nameRank a := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact (nameRank_lt_of_child hbc).le.trans ih

/-- The family name gives a single cutoff: one more than its own rank.
Smallness and the supply of bounded representatives are both derived.
Only the representation of a member by a descendant and the forcing
clauses for the relevant formulas remain to be instantiated. -/
theorem actual_u_choice_of_family {H : ℕ → Subgroup G} {Γ : Set P} {top : P}
    {U : Set (Set I)} (ht : top ∈ Γ) (htop : ∀ g : G, g • top = top)
    (hH : Antitone H) (hU : InternalU H Γ U)
    (idx : I → ZFSet.{u}) (hidx : Function.Injective idx)
    {D : I → Set ZFSet.{u}} {family : Name P}
    (hfamily : Name.HS (acceptable H) family)
    (hD : ∀ i, (D i).Nonempty)
    (hdesc : ∀ i v, v ∈ D i → ∃ a, Relation.ReflTransGen child family a ∧ Name.val Γ a = v)
    {m : ℕ}
    (F : FormulaInterface H child (fun a => nameRank a < nameRank family + 1)
      Γ (Name.val Γ) D m) :
    ∃ S N : Name P, Name.HS (acceptable H) S ∧ Name.HS (acceptable H) N ∧
      {i | idx i ∈ Name.val Γ S} ∈ U ∧
      (∀ i, idx i ∈ Name.val Γ S ↔ ∃ v, ZFSet.pair (idx i) v ∈ Name.val Γ N) ∧
      (∀ i v w, ZFSet.pair (idx i) v ∈ Name.val Γ N →
        ZFSet.pair (idx i) w ∈ Name.val Γ N → v = w) ∧
      (∀ i v, ZFSet.pair (idx i) v ∈ Name.val Γ N → v ∈ D i) := by
  apply actual_u_choice ht htop hH hU idx hidx (rank_bucket_small H (nameRank family + 1)) _ F
  intro i
  obtain ⟨v,hv⟩ := hD i
  obtain ⟨a,ha,hval⟩ := hdesc i v hv
  refine ⟨a,(nameRank_le_of_descendant ha).trans_lt (lt_add_one _),?_,hval.symm ▸ hv⟩
  apply (hs_child_iff a).mp
  intro b hb
  exact (hs_child_iff family).mpr hfamily b (ha.trans hb)


/-- Chase a finite membership chain through actual evaluations, recovering
a descendant forcing name for its final value. -/
theorem val_descendant_of_mem_chain (Γ : Set P) {t : Name P} {v : ZFSet.{u}}
    (h : Relation.ReflTransGen (fun a b : ZFSet.{u} => b ∈ a) (Name.val Γ t) v) :
    ∃ a, Relation.ReflTransGen child t a ∧ Name.val Γ a = v := by
  induction h with
  | refl => exact ⟨t,.refl,rfl⟩
  | @tail w v hw hv ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨p,_,b,hb,hv'⟩ := (Name.mem_val_iff Γ a v).mp (he.symm ▸ hv)
    exact ⟨b,ha.tail ⟨p,hb⟩,hv'⟩

theorem val_family_member_descendant (Γ : Set P) {t : Name P} {i s v : ZFSet.{u}}
    (hrow : ZFSet.pair i s ∈ Name.val Γ t) (hv : v ∈ s) :
    ∃ a, Relation.ReflTransGen child t a ∧ Name.val Γ a = v := by
  have hpair : ({i,s} : ZFSet.{u}) ∈ ZFSet.pair i s := by
    unfold ZFSet.pair
    exact ZFSet.mem_pair.mpr (Or.inr rfl)
  have hset : s ∈ ({i,s} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inr rfl)
  apply val_descendant_of_mem_chain Γ
  exact (((Relation.ReflTransGen.single hrow).tail hpair).tail hset).tail hv

/-- In a standard Kuratowski-coded family, the required bounded name
witnesses follow from the actual family graph, without a separate
descendant-representation hypothesis. -/
theorem actual_u_choice_of_graph_name {H : ℕ → Subgroup G} {Γ : Set P} {top : P}
    {U : Set (Set I)} (ht : top ∈ Γ) (htop : ∀ g : G, g • top = top)
    (hH : Antitone H) (hU : InternalU H Γ U)
    (idx : I → ZFSet.{u}) (hidx : Function.Injective idx)
    {D : I → ZFSet.{u}} {family : Name P}
    (hfamily : Name.HS (acceptable H) family)
    (hD : ∀ i, ∃ v, v ∈ D i)
    (hrows : ∀ i, ZFSet.pair (idx i) (D i) ∈ Name.val Γ family)
    {m : ℕ}
    (F : FormulaInterface H child (fun a => nameRank a < nameRank family + 1)
      Γ (Name.val Γ) (fun i => {v | v ∈ D i}) m) :
    ∃ S N : Name P, Name.HS (acceptable H) S ∧ Name.HS (acceptable H) N ∧
      {i | idx i ∈ Name.val Γ S} ∈ U ∧
      (∀ i, idx i ∈ Name.val Γ S ↔ ∃ v, ZFSet.pair (idx i) v ∈ Name.val Γ N) ∧
      (∀ i v w, ZFSet.pair (idx i) v ∈ Name.val Γ N →
        ZFSet.pair (idx i) w ∈ Name.val Γ N → v = w) ∧
      (∀ i v, ZFSet.pair (idx i) v ∈ Name.val Γ N → v ∈ D i) :=
  actual_u_choice_of_family ht htop hH hU idx hidx hfamily hD
    (fun i _ hv => val_family_member_descendant Γ (hrows i) hv) F

#print axioms UniformSupportChoice.ActualNameBridge.actual_u_choice_of_graph_name

#print axioms UniformSupportChoice.ActualNameBridge.nameRank_smul
#print axioms UniformSupportChoice.ActualNameBridge.rank_bucket_small
#print axioms UniformSupportChoice.ActualNameBridge.actual_u_choice_of_family

end UniformSupportChoice.ActualNameBridge

