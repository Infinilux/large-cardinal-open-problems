
import KYCohenNames
import KYFinalRankSelector

/-! Actual globally indexed family and canonical per-block coordinate
choices for the Easton/Cohen system of §§4–5. -/
namespace KYFinalRank

open KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel Cardinal KYEastonCohen KYCohenNames
open scoped Classical

universe u

section Indexed

variable {A P G : Type u} [Group G] [MulAction G P]

noncomputable def indexEntries (p₀ : P) (idx : A → ZFSet.{u}) (a : A → Name P) : Set (P × Name P) :=
  Set.range fun i => (p₀,kpairName p₀ (Name.check p₀ (idx i)) (a i))

instance indexEntries_small (p₀ : P) (idx : A → ZFSet.{u}) (a : A → Name P) :
    Small.{u} (indexEntries p₀ idx a) := by
  unfold indexEntries
  infer_instance

noncomputable def indexName (p₀ : P) (idx : A → ZFSet.{u}) (a : A → Name P) : Name P :=
  Name.ofEntries (indexEntries p₀ idx a)

theorem indexName_val {p₀ : P} {Γ : Set P} (ht : p₀ ∈ Γ)
    (idx : A → ZFSet.{u}) (a : A → Name P) (v : ZFSet.{u}) :
    v ∈ Name.val Γ (indexName p₀ idx a) ↔
      ∃ i, v=ZFSet.pair (idx i) (Name.val Γ (a i)) := by
  rw [Name.mem_val_iff]
  simp only [indexName,Name.entries_ofEntries,indexEntries]
  constructor
  · rintro ⟨p,_,y,⟨i,he⟩,hy⟩
    have eq : kpairName p₀ (Name.check p₀ (idx i)) (a i) = y := congrArg Prod.snd he
    refine ⟨i,?_⟩
    rw [←hy,←eq,val_kpairName ht,Name.val_check ht]
  · rintro ⟨i,rfl⟩
    exact ⟨p₀,ht,_,⟨i,rfl⟩,by rw [val_kpairName ht,Name.val_check ht]⟩

theorem indexName_smul (g : G) (p₀ : P) (hTop : g • p₀=p₀)
    (idx : A → ZFSet.{u}) (a : A → Name P) :
    g • indexName p₀ idx a = indexName p₀ idx (fun i => g • a i) := by
  apply Name.eq_iff_entries.mpr
  rw [Name.entries_smul]
  simp only [indexName,Name.entries_ofEntries,indexEntries]
  have step (i : A) :
      (g • p₀,g • kpairName p₀ (Name.check p₀ (idx i)) (a i)) =
        (p₀,kpairName p₀ (Name.check p₀ (idx i)) (g • a i)) :=
    Prod.ext hTop (by rw [smul_kpairName g _ hTop,Name.smul_check _ _ hTop])
  ext z
  constructor
  · rintro ⟨_,⟨i,rfl⟩,he⟩
    exact ⟨i,(step i).symm.trans he⟩
  · rintro ⟨i,he⟩
    exact ⟨_,⟨i,rfl⟩,(step i).trans he⟩

theorem indexName_hs (H : ℕ → Subgroup G) (hH : Antitone H)
    (p₀ : P) (hTop : ∀ g : G, g • p₀=p₀)
    (idx : A → ZFSet.{u}) (a : A → Name P) (m : ℕ)
    (hFixed : ∀ i, FixedAt H m (a i))
    (hHS : ∀ i, Name.HS (acceptable H) (a i)) :
    Name.HS (acceptable H) (indexName p₀ idx a) := by
  refine (Name.hs_iff _ _).mpr ⟨⟨m,?_⟩,?_⟩
  · intro g hg
    change g • indexName p₀ idx a = _
    rw [indexName_smul _ _ (hTop g),show (fun i => g • a i)=a from funext (fun i => hFixed i g hg)]
  · rintro y ⟨p,hy⟩
    rw [indexName,Name.entries_ofEntries] at hy
    obtain ⟨i,he⟩ := hy
    have he' : kpairName p₀ (Name.check p₀ (idx i)) (a i)=y := congrArg Prod.snd he
    exact he' ▸ kpairName_hs hH p₀ hTop (check_hs p₀ hTop (idx i)) (hHS i)

theorem indexName_functional {p₀ : P} {Γ : Set P} (ht : p₀∈Γ)
    {idx : A → ZFSet.{u}} (hi : Function.Injective idx) (a : A → Name P) :
    Functional (Name.val Γ (indexName p₀ idx a)) := by
  intro i x y hx hy
  obtain ⟨j,hj⟩ := (indexName_val ht idx a _).mp hx
  obtain ⟨k,hk⟩ := (indexName_val ht idx a _).mp hy
  obtain ⟨hj₁,hj₂⟩ := ZFSet.pair_injective hj
  obtain ⟨hk₁,hk₂⟩ := ZFSet.pair_injective hk
  rw [hj₂,hk₂,hi (hj₁.symm.trans hk₁)]

end Indexed

theorem natCode_eq_natSet (n : ℕ) : KYCohenNames.natCode n = natSet.{u} n := by
  induction n with
  | zero => exact (Ordinal.toZFSet_zero).symm
  | succ n ih =>
    change insert (KYCohenNames.natCode n) (KYCohenNames.natCode n) =
      (↑(n+1) : Ordinal.{u}).toZFSet
    change KYCohenNames.natCode n = (n : Ordinal.{u}).toZFSet at ih
    rw [Nat.cast_succ,Ordinal.toZFSet_add_one,ih]

section Concrete

variable {A : Type u}
variable {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs

noncomputable def stageCode (stage : A → Ordinal.{u}) (a : A) : ZFSet.{u} :=
  (stage a).toZFSet

noncomputable def coordinateSet (stage : A → Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range (stageCode stage)

noncomputable def globalFamily (p₀ : ℙ) (code : ∀ a, D a → ZFSet.{u}) : Name ℙ :=
  indexName p₀ (stageCode stage) (fun a => familyName p₀ a (code a))

noncomputable def canonicalPick (p₀ : ℙ) (code : ∀ a, D a → ZFSet.{u})
    (sel : ∀ a, I a) (n : ℕ) : Name ℙ :=
  indexName p₀ (stageCode stage) (fun a => rowName p₀ a n (sel a) (code a))

theorem smul_canonicalPick (g : Rows I) (p₀ : ℙ) (hTop : g • p₀=p₀)
    (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a) (n : ℕ) :
    g • canonicalPick p₀ code sel n = canonicalPick p₀ code (fun a => g a n (sel a)) n := by
  rw [canonicalPick,indexName_smul _ _ hTop,canonicalPick]
  congr 1
  funext a
  exact smul_rowName g p₀ hTop a n (sel a) (code a)

theorem globalFamily_hs (L : Subgroup (Rows I)) (p₀ : ℙ)
    (hTop : ∀ g : Rows I, g • p₀=p₀) (code : ∀ a, D a → ZFSet.{u}) :
    Name.HS (acceptable (blockFix I L)) (globalFamily p₀ code) := by
  exact indexName_hs (blockFix I L) (blockFix_antitone I L) p₀ (fun g => hTop g.val)
    _ _ 0 (fun a g _ => smul_familyName g.val p₀ (hTop g.val) a (code a))
    (fun a => familyName_hs L p₀ hTop a (code a))

theorem canonicalPick_hs (L : Subgroup (Rows I)) (p₀ : ℙ)
    (hTop : ∀ g : Rows I, g • p₀=p₀) (code : ∀ a, D a → ZFSet.{u})
    (sel : ∀ a, I a) (n : ℕ) : Name.HS (acceptable (blockFix I L)) (canonicalPick p₀ code sel n) := by
  refine indexName_hs (blockFix I L) (blockFix_antitone I L) p₀ (fun g => hTop g.val)
    _ _ (n+1) ?_ (fun a => rowName_hs L p₀ hTop a n (sel a) (code a))
  intro a g hg
  change (g.val : Rows I) • rowName p₀ a n (sel a) (code a)=_
  rw [smul_rowName g.val p₀ (hTop g.val)]
  have hh := (blockFix_mem I L).mp hg a n (Nat.lt_succ_self n)
  rw [hh]
  rfl

theorem localFamily_rowsOn {p₀ : ℙ} {Γ : Set ℙ} (ht : p₀∈Γ) (a : A)
    (code : D a → ZFSet.{u}) :
    RowsOn ωSet (Name.val Γ (familyName p₀ a code)) := by
  constructor
  · intro i x hi
    obtain ⟨n,hn⟩ := (val_family_iff ht).mp hi
    exact (mem_ωSet i).mpr ⟨n,(ZFSet.pair_injective hn).1.trans (natCode_eq_natSet n)⟩
  · intro i x y hx hy
    obtain ⟨n,hn⟩ := (val_family_iff ht).mp hx
    obtain ⟨m,hm⟩ := (val_family_iff ht).mp hy
    obtain ⟨hei,hx'⟩ := ZFSet.pair_injective hn
    obtain ⟨hej,hy'⟩ := ZFSet.pair_injective hm
    have he : n=m := natSet_inj
      ((natCode_eq_natSet n).symm.trans ((hei.symm.trans hej).trans (natCode_eq_natSet m)))
    simpa only [he] using hx'.trans (he.symm ▸ hy'.symm)

theorem canonical_source_selects {p₀ : ℙ} {Γ : Set ℙ} (ht : p₀∈Γ)
    (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a) (n : ℕ) :
    SelectsAtEveryCoord (coordinateSet stage) (Name.val Γ (globalFamily p₀ code))
      (Name.val Γ (canonicalPick p₀ code sel n)) (natSet n) := by
  intro i hi
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hi
  refine ⟨Name.val Γ (familyName p₀ a (code a)), Name.val Γ (blockName p₀ a n (code a)),
    Name.val Γ (rowName p₀ a n (sel a) (code a)),?_,?_,?_,?_⟩
  · exact (indexName_val ht _ _ _).mpr ⟨a,rfl⟩
  · exact (val_family_iff ht).mpr ⟨n,by rw [natCode_eq_natSet]⟩
  · exact (indexName_val ht _ _ _).mpr ⟨a,rfl⟩
  · exact (val_block_iff ht).mpr ⟨sel a,rfl⟩

theorem stageCoord_rank_le {κ : Ordinal.{u}} (hs : ∀ a, stage a<κ) :
    (coordinateSet stage).rank ≤ κ := by
  apply ZFSet.rank_le_iff.mpr
  intro x hx
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hx
  simpa only [stageCode,Ordinal.rank_toZFSet] using hs a

theorem row_value_rank_le {p₀ : ℙ} {Γ : Set ℙ} (ht : p₀∈Γ) {a : A} {n : ℕ} {i : I a}
    (code : D a → ZFSet.{u}) (γ : Ordinal.{u}) (hc : ∀ d, (code d).rank < γ) :
    (Name.val Γ (rowName p₀ a n i code)).rank ≤ γ := by
  apply ZFSet.rank_le_iff.mpr
  intro x hx
  obtain ⟨p,_,y,hy,he⟩ := (Name.mem_val_iff _ _ _).mp hx
  obtain ⟨d,_,rfl⟩ := mem_entries_rowName.mp hy
  rw [Name.val_check ht] at he
  exact he ▸ hc d

theorem localFamily_rank_lt {p₀ : ℙ} {Γ : Set ℙ} (ht : p₀∈Γ)
    {κ γ : Ordinal.{u}} (hκ : KYRankGraph.SuccClosed κ) (hγ : γ<κ) (hω : Ordinal.omega0 ≤ γ)
    (a : A) (code : D a → ZFSet.{u}) (hc : ∀ d, (code d).rank < γ) :
    (Name.val Γ (familyName p₀ a code)).rank < κ := by
  apply KYRankGraph.rank_localGraph_lt hκ (hκ hγ)
  intro x hx
  obtain ⟨n,rfl⟩ := (val_family_iff ht).mp hx
  refine ⟨natCode n,Name.val Γ (blockName p₀ a n code),?_,?_,rfl⟩
  · rw [natCode_eq_natSet,natSet,Ordinal.rank_toZFSet]
    exact ((Ordinal.natCast_lt_omega0 n).le.trans hω).trans (Order.le_succ _)
  · apply ZFSet.rank_le_iff.mpr
    intro y hy
    obtain ⟨i,rfl⟩ := (val_block_iff ht).mp hy
    exact (row_value_rank_le ht code γ hc).trans_lt (Order.lt_succ _)

theorem globalFamily_rank_le {p₀ : ℙ} {Γ : Set ℙ} (ht : p₀∈Γ) {κ : Ordinal.{u}}
    (hκ : KYRankGraph.SuccClosed κ) (hs : ∀ a, stage a<κ)
    (code : ∀ a, D a → ZFSet.{u}) (γ : A → Ordinal.{u})
    (hγ : ∀ a, γ a<κ) (hω : ∀ a, Ordinal.omega0≤γ a)
    (hc : ∀ a d, (code a d).rank<γ a) :
    (Name.val Γ (globalFamily p₀ code)).rank ≤ κ := by
  apply KYRankGraph.rank_graph_le hκ
  intro x hx
  obtain ⟨a,rfl⟩ := (indexName_val ht _ _ _).mp hx
  exact ⟨stageCode stage a,Name.val Γ (familyName p₀ a (code a)),
    by simpa only [stageCode,Ordinal.rank_toZFSet] using hs a,
    localFamily_rank_lt ht hκ (hγ a) (hω a) a (code a) (hc a),rfl⟩

theorem canonicalPick_rank_le {p₀ : ℙ} {Γ : Set ℙ} (ht : p₀∈Γ) {κ : Ordinal.{u}}
    (hκ : KYRankGraph.SuccClosed κ) (hs : ∀ a, stage a<κ)
    (code : ∀ a, D a → ZFSet.{u}) (γ : A → Ordinal.{u})
    (hγ : ∀ a, γ a<κ) (hc : ∀ a d, (code a d).rank<γ a)
    (sel : ∀ a, I a) (n : ℕ) :
    (Name.val Γ (canonicalPick p₀ code sel n)).rank ≤ κ := by
  apply KYRankGraph.rank_graph_le hκ
  intro x hx
  obtain ⟨a,rfl⟩ := (indexName_val ht _ _ _).mp hx
  exact ⟨stageCode stage a,Name.val Γ (rowName p₀ a n (sel a) (code a)),
    by simpa only [stageCode,Ordinal.rank_toZFSet] using hs a,
    (row_value_rank_le ht (code a) (γ a) (hc a)).trans_lt (hγ a),rfl⟩

theorem translated_agreement_above_support {p₀ : ℙ} {Γ : Set ℙ} (ht : p₀∈Γ)
    (hTop : ∀ g : Rows I, g • p₀=p₀) {κ : Ordinal.{u}} (hκ : KYRankGraph.SuccClosed κ)
    (hs : ∀ a, stage a<κ) (hκcut : κ∈cutoffs)
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (g : allowedRows I ν stage cutoffs hν hcut)
    (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a) (n : ℕ) :
    ∃ β<κ, AgreeTail (Name.val Γ (canonicalPick p₀ code sel n))
      (Name.val Γ (g.val • canonicalPick p₀ code sel n))
      (coordinateSet stage) β.toZFSet := by
  obtain ⟨b,hb,hbound⟩ := g.property.2 κ hκcut
  refine ⟨Order.succ b,hκ hb,?_⟩
  intro i hi hbi
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hi
  have hge : Order.succ b ≤ stage a := by
    rcases hbi with hlt|he
    · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt).le
    · exact (Ordinal.toZFSet_injective he).le
  have hg : g.val a n = (1 : Equiv.Perm (I a)) := by
    by_contra hm
    exact (not_lt_of_ge (hbound ⟨n,hm⟩ (hs a))) ((Order.lt_succ b).trans_le hge)
  let y := Name.val Γ (rowName p₀ a n (sel a) (code a))
  refine ⟨y,(indexName_val ht _ _ _).mpr ⟨a,rfl⟩,?_⟩
  rw [smul_canonicalPick g.val p₀ (hTop g.val)]
  exact (indexName_val ht _ _ _).mpr ⟨a,by simp [y,hg]⟩

end Concrete

#print axioms KYFinalRank.canonical_source_selects
#print axioms KYFinalRank.globalFamily_rank_le
#print axioms KYFinalRank.translated_agreement_above_support
end KYFinalRank

