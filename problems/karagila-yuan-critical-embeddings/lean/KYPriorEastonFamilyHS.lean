import KYPriorEastonRowAction

set_option maxHeartbeats 850000
set_option Elab.async false

/-! Exact literal support and evaluation of the actual prior-ground
ω-indexed family of rows. -/
namespace KYGroundModel.PriorEastonFamilyHS

open KYForcingNames GroundDischarge GroundHS
open PriorEastonConditions PriorEastonForcingCodes PriorEastonAtomicRows
open PriorEastonAction PriorEastonRowAction PriorEastonFamilyAdmission
open PriorEastonRows (RowValue)
open PriorEastonSupport (FixesBelow)
open PriorEastonAssembly (zero one bits)
open CriticalSentenceParts (GraphFunction)
open UniformSupportChoice.ActualNameBridge (kpairName smul_kpairName val_kpairName kpairName_hs)
open scoped Classical
noncomputable section
universe u v
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val

theorem blockName_val (top : ℙ) (a n α : T) {F : Set ℙ}
    (ht : top∈F) (x : ZFSet.{u}) :
    x∈Name.val F (blockName C M top a n α) ↔
      ∃ i : T, i.val∈α.val ∧ x=Name.val F (rowName C M top a n i α) := by
  rw [Name.mem_val_iff]
  constructor
  · rintro ⟨p,hp,z,hz,hv⟩
    obtain ⟨_,i,hi,rfl⟩ := (blockName_entries C M top a n α p z).mp hz
    exact ⟨i,hi,hv.symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨top,ht,rowName C M top a n i α,
      (blockName_entries C M top a n α _ _).mpr ⟨rfl,i,hi,rfl⟩,rfl⟩

theorem familyName_val (top : ℙ) (a α Ω : T) {F : Set ℙ}
    (ht : top∈F) (x : ZFSet.{u}) :
    x∈Name.val F (familyName C M top a α Ω) ↔
      ∃ n : T, n.val∈Ω.val ∧ x=ZFSet.pair n.val (Name.val F (blockName C M top a n α)) := by
  rw [Name.mem_val_iff]
  constructor
  · rintro ⟨p,hp,z,hz,hv⟩
    obtain ⟨_,n,hn,rfl⟩ := (familyName_entries C M top a α Ω p z).mp hz
    exact ⟨n,hn,hv.symm.trans ((val_kpairName ht _ _).trans
      (congrArg (fun i => ZFSet.pair i (Name.val F (blockName C M top a n α))) (Name.val_check ht _)))⟩
  · rintro ⟨n,hn,hx⟩
    refine ⟨top,ht,kpairName top (Name.check top n.val) (blockName C M top a n α),
      (familyName_entries C M top a α Ω _ _).mpr ⟨rfl,n,hn,rfl⟩,?_⟩
    rw [val_kpairName ht,Name.val_check ht,hx]

variable {G : Type v} [Group G] [MulAction G (Typed Q.val)]
variable {A W L R K : GroundType C}

theorem smul_blockName
    (S : LiteralAction C M G (Q:=Q) A W L R)
    (hL : GraphFunction L.val A.val K.val)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A W L (bits C M) R)
    (g : G) (top : ℙ) (htop : g • top=top)
    {a n α : T} (ha : a.val∈A.val) (hn : n.val∈W.val)
    (hLα : ZFSet.pair a.val α.val∈L.val) :
    g • blockName C M top a n α=blockName C M top a n α := by
  have rows := (S.rows g).permutation a ha n hn α hLα
  apply Name.eq_iff_entries.mpr
  rw [Name.entries_smul]
  ext ⟨p,x⟩
  constructor
  · rintro ⟨⟨q,y⟩,h,he⟩
    obtain ⟨rfl,i,hi,rfl⟩ := (blockName_entries C M top a n α q y).mp h
    obtain ⟨j,hj,hr⟩ := rows.total i hi
    have hp := congrArg Prod.fst he
    have hx := congrArg Prod.snd he
    exact (blockName_entries C M _ _ _ _ _ _).mpr ⟨hp.symm.trans htop,j,hj,
      hx.symm.trans (smul_literal_rowName C M S hL pool g _ htop ha hn hLα hi hj hr)⟩
  · intro h
    obtain ⟨rfl,j,hj,rfl⟩ := (blockName_entries C M top a n α p x).mp h
    obtain ⟨i,hi,hr⟩ := rows.onto j hj
    exact ⟨(p,rowName C M p a n i α),(blockName_entries C M _ _ _ _ _ _).mpr ⟨rfl,i,hi,rfl⟩,
      Prod.ext htop (smul_literal_rowName C M S hL pool g _ htop ha hn hLα hi hj hr)⟩

theorem smul_familyName
    (S : LiteralAction C M G (Q:=Q) A W L R)
    (hL : GraphFunction L.val A.val K.val)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A W L (bits C M) R)
    (g : G) (top : ℙ) (htop : g • top=top)
    {a α : T} (ha : a.val∈A.val) (hLα : ZFSet.pair a.val α.val∈L.val) :
    g • familyName C M top a α W=familyName C M top a α W := by
  have same (n : T) (hn : n.val∈W.val) :
      g • kpairName top (Name.check top n.val) (blockName C M top a n α)=
        kpairName top (Name.check top n.val) (blockName C M top a n α) := by
    rw [smul_kpairName g top htop,Name.smul_check g top htop,
      smul_blockName C M S hL pool g top htop ha hn hLα]
  apply Name.eq_iff_entries.mpr
  rw [Name.entries_smul]
  ext ⟨p,x⟩
  constructor
  · rintro ⟨⟨q,y⟩,h,he⟩
    obtain ⟨rfl,n,hn,rfl⟩ := (familyName_entries C M top a α W q y).mp h
    exact (familyName_entries C M _ _ _ _ _ _).mpr
      ⟨(congrArg Prod.fst he).symm.trans htop,n,hn,(congrArg Prod.snd he).symm.trans (same n hn)⟩
  · intro h
    obtain ⟨rfl,n,hn,rfl⟩ := (familyName_entries C M top a α W p x).mp h
    exact ⟨_,(familyName_entries C M _ _ _ _ _ _).mpr ⟨rfl,n,hn,rfl⟩,
      Prod.ext htop (same n hn)⟩

theorem familyName_hs
    (S : LiteralAction C M G (Q:=Q) A W L R)
    (hL : GraphFunction L.val A.val K.val)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A W L (bits C M) R)
    (H : ℕ → Subgroup G) (hH : Antitone H)
    (prefixSupport : ∀ n : T, n.val∈W.val → ∃ m : ℕ, ∃ k : T, n.val∈k.val ∧
      ∀ g∈H m, FixesBelow C (S.codeOf g) k)
    (top : ℙ) (htop : ∀ g : G, g • top=top)
    {a α : T} (ha : a.val∈A.val) (hLα : ZFSet.pair a.val α.val∈L.val) :
    Name.HS (KYGroundModel.Generated H) (familyName C M top a α W) := by
  have rowHS (n i : T) (hn : n.val∈W.val) (hi : i.val∈α.val) :
      Name.HS (KYGroundModel.Generated H) (rowName C M top a n i α) := by
    refine (Name.hs_iff _ _).mpr ⟨KYGroundModel.symmetric_iff.mpr ?_,?_⟩
    · obtain ⟨m,k,hk,hFix⟩ := prefixSupport n hn
      refine ⟨m,fun g hg => smul_literal_rowName C M S hL pool g top (htop g) ha hn hLα hi hi
        (.inr ⟨rfl,?_⟩)⟩
      rintro ⟨d,hd⟩
      exact hFix g hg ⟨a,n,i,d,zero C M,hk,hd⟩
    · rintro x ⟨p,hp⟩
      obtain ⟨d,_,_,rfl⟩ := (rowName_entries C M).mp hp
      exact KYGroundModel.check_hs H top htop d
  have blockHS (n : T) (hn : n.val∈W.val) :
      Name.HS (KYGroundModel.Generated H) (blockName C M top a n α) := by
    refine (Name.hs_iff _ _).mpr ⟨KYGroundModel.symmetric_iff.mpr
      ⟨0,fun g _ => smul_blockName C M S hL pool g top (htop g) ha hn hLα⟩,?_⟩
    rintro x ⟨p,hp⟩
    obtain ⟨_,i,hi,rfl⟩ := (blockName_entries C M top a n α p x).mp hp
    exact rowHS n i hn hi
  refine (Name.hs_iff _ _).mpr ⟨KYGroundModel.symmetric_iff.mpr
    ⟨0,fun g _ => smul_familyName C M S hL pool g top (htop g) ha hLα⟩,?_⟩
  rintro x ⟨p,hp⟩
  obtain ⟨_,n,hn,rfl⟩ := (familyName_entries C M top a α W p x).mp hp
  exact kpairName_hs hH top htop (KYGroundModel.check_hs H top htop n.val) (blockHS n hn)

#print axioms familyName_val
#print axioms familyName_hs

end
end KYGroundModel.PriorEastonFamilyHS
