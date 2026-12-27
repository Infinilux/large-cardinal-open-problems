import KYPriorGlobalNames
import KYPriorEastonFamilyHS

set_option maxHeartbeats 950000
set_option Elab.async false

/-! Actual same-model hereditary symmetry and exact semantic lookup
for the global stage graph and the finite-index zero-row selectors. -/
namespace KYGroundModel.PriorGlobalSupport

open KYForcingNames GroundDischarge GroundHS GroundOrbit
open PriorEastonConditions PriorEastonForcingCodes
open PriorEastonRowAction PriorEastonFamilyAdmission PriorEastonFamilyHS PriorEastonAtomicRows
open PriorEastonSupport (FixesBelow natTag)
open PriorEastonOpposingBits (stage_local_facts)
open PriorEastonAssembly (StageData zero one bits)
open PriorGlobalNames
open CriticalSentenceParts (GraphFunction)
open UniformSupportChoice.ActualNameBridge (kpairName smul_kpairName kpairName_hs)
open KYFinalRank (ωSet natSet mem_ωSet)
open scoped Classical
noncomputable section
universe u v
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val
variable {A Ω K L R : GroundType C}

theorem indexed_pair_iff (selector : Bool) (hL : GraphFunction L.val A.val K.val)
    (top : ℙ) (Ω n i : T) {F : Set ℙ} (htop : top∈F) (a : T) (y : ZFSet.{u}) :
    ZFSet.pair a.val y∈Name.val F (indexedName C M selector hL top Ω n i) ↔
      ∃ ha : a.val∈A.val,
        y=Name.val F (childName C M selector top a n i (boundAt C hL a ha) Ω) := by
  rw [indexedName_val C M selector hL top Ω n i htop]
  constructor
  · rintro ⟨b,hb,he⟩
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_injective he
    have hab : a=b := Subtype.ext h₁
    subst b
    exact ⟨hb,h₂⟩
  · rintro ⟨ha,rfl⟩
    exact ⟨a,ha,rfl⟩

theorem globalFamily_pair_iff (hL : GraphFunction L.val A.val K.val)
    (top : ℙ) (Ω : T) {F : Set ℙ} (htop : top∈F) (a : T) (y : ZFSet.{u}) :
    ZFSet.pair a.val y∈Name.val F (globalFamilyName C M hL top Ω) ↔
      ∃ ha : a.val∈A.val, y=Name.val F (familyName C M top a (boundAt C hL a ha) Ω) :=
  indexed_pair_iff C M false hL top Ω (zero C M) (zero C M) htop a y

theorem selector_pair_iff (hL : GraphFunction L.val A.val K.val)
    (top : ℙ) (Ω n : T) {F : Set ℙ} (htop : top∈F) (a : T) (y : ZFSet.{u}) :
    ZFSet.pair a.val y∈Name.val F (selectorName C M hL top Ω n) ↔
      ∃ ha : a.val∈A.val, y=Name.val F (rowName C M top a n (zero C M) (boundAt C hL a ha)) :=
  indexed_pair_iff C M true hL top Ω n (zero C M) htop a y

/-- The selector really chooses a member of the block in the value of
the same global family's stage row. -/
theorem selector_actual_value
    (hΩ : Ω.val=ωSet) (stages : StageData C Ω K A L R)
    (top : ℙ) {F : Set ℙ} (htop : top∈F) (a n : T)
    (ha : a.val∈A.val) (hn : n.val∈Ω.val) :
    ∃ c b y : ZFSet.{u},
      ZFSet.pair a.val c∈Name.val F (globalFamilyName C M stages.graph top Ω) ∧
      ZFSet.pair n.val b∈c ∧
      ZFSet.pair a.val y∈Name.val F (selectorName C M stages.graph top Ω n) ∧ y∈b := by
  let α := boundAt C stages.graph a ha
  let b := Name.val F (blockName C M top a n α)
  let y := Name.val F (rowName C M top a n (zero C M) α)
  let c := Name.val F (familyName C M top a α Ω)
  have hz : (zero C M).val∈α.val :=
    (stage_local_facts C M hΩ stages).1 a α (boundAt_edge C stages.graph a ha)
  exact ⟨c,b,y,(globalFamily_pair_iff C M stages.graph top Ω htop a c).mpr ⟨ha,rfl⟩,
    (familyName_val C M top a α Ω htop _).mpr ⟨n,hn,rfl⟩,
    (selector_pair_iff C M stages.graph top Ω n htop a y).mpr ⟨ha,rfl⟩,
    (blockName_val C M top a n α htop y).mpr ⟨zero C M,hz,rfl⟩⟩

variable {G : Type v} [Group G] [MulAction G (Typed Q.val)]

theorem indexed_smul (selector : Bool) (hL : GraphFunction L.val A.val K.val)
    (g : G) (top : ℙ) (htop : g • top=top) (Ω n i : T)
    (children : ∀ a : T, ∀ ha : a.val∈A.val,
      g • childName C M selector top a n i (boundAt C hL a ha) Ω =
        childName C M selector top a n i (boundAt C hL a ha) Ω) :
    g • indexedName C M selector hL top Ω n i=indexedName C M selector hL top Ω n i := by
  have same (a : T) (ha : a.val∈A.val) :
      g • kpairName top (Name.check top a.val) (childName C M selector top a n i (boundAt C hL a ha) Ω)=
        kpairName top (Name.check top a.val) (childName C M selector top a n i (boundAt C hL a ha) Ω) := by
    rw [smul_kpairName g top htop,Name.smul_check g top htop,children a ha]
  apply Name.eq_iff_entries.mpr
  rw [Name.entries_smul]
  ext ⟨p,x⟩
  constructor
  · rintro ⟨⟨q,y⟩,h,he⟩
    obtain ⟨rfl,a,ha,rfl⟩ := (indexedName_entries C M selector hL top Ω n i q y).mp h
    exact (indexedName_entries C M selector hL _ Ω n i _ _).mpr
      ⟨(congrArg Prod.fst he).symm.trans htop,a,ha,(congrArg Prod.snd he).symm.trans (same a ha)⟩
  · intro h
    obtain ⟨rfl,a,ha,rfl⟩ := (indexedName_entries C M selector hL top Ω n i p x).mp h
    exact ⟨_,(indexedName_entries C M selector hL _ Ω n i _ _).mpr ⟨rfl,a,ha,rfl⟩,
      Prod.ext htop (same a ha)⟩

theorem indexed_hs (selector : Bool) (hL : GraphFunction L.val A.val K.val)
    (H : ℕ → Subgroup G) (hH : Antitone H) (top : ℙ)
    (htop : ∀ g : G, g • top=top) (Ω n i : T)
    (fixed : ∃ m : ℕ, ∀ g∈H m, ∀ a : T, ∀ ha : a.val∈A.val,
      g • childName C M selector top a n i (boundAt C hL a ha) Ω =
        childName C M selector top a n i (boundAt C hL a ha) Ω)
    (childHS : ∀ a : T, ∀ ha : a.val∈A.val, Name.HS (Generated H)
      (childName C M selector top a n i (boundAt C hL a ha) Ω)) :
    Name.HS (Generated H) (indexedName C M selector hL top Ω n i) := by
  obtain ⟨m,hm⟩ := fixed
  refine (Name.hs_iff _ _).mpr ⟨symmetric_iff.mpr
    ⟨m,fun g hg => indexed_smul C M selector hL g top (htop g) Ω n i (hm g hg)⟩,?_⟩
  rintro x ⟨p,hp⟩
  obtain ⟨_,a,ha,rfl⟩ := (indexedName_entries C M selector hL top Ω n i p x).mp hp
  exact kpairName_hs hH top htop (check_hs H top htop a.val) (childHS a ha)

theorem native_prefix_exists (hΩ : Ω.val=ωSet)
    (S : LiteralAction C M G (Q:=Q) A Ω L R)
    (H : ℕ → Subgroup G)
    (prefixExact : ∀ m (g : G), g∈H m ↔ FixesBelow C (S.codeOf g) (natTag C hΩ m))
    (n : T) (hn : n.val∈Ω.val) : ∃ m : ℕ, ∃ k : T, n.val∈k.val ∧
      ∀ g∈H m, FixesBelow C (S.codeOf g) k := by
  obtain ⟨m,hm⟩ := (mem_ωSet n.val).mp (hΩ ▸ hn)
  refine ⟨m+1,natTag C hΩ (m+1),?_,fun g hg => (prefixExact _ _).mp hg⟩
  change n.val∈natSet (m+1)
  rw [hm,natSet_succ]
  exact ZFSet.mem_insert_iff.mpr (.inl rfl)

theorem globalFamily_hs (hΩ : Ω.val=ωSet) (stages : StageData C Ω K A L R)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R)
    (S : LiteralAction C M G (Q:=Q) A Ω L R)
    (H : ℕ → Subgroup G) (hH : Antitone H)
    (prefixExact : ∀ m (g : G), g∈H m ↔ FixesBelow C (S.codeOf g) (natTag C hΩ m))
    (top : ℙ) (htop : ∀ g : G, g • top=top) :
    Name.HS (Generated H) (globalFamilyName C M stages.graph top Ω) := by
  apply indexed_hs C M false stages.graph H hH top htop Ω (zero C M) (zero C M)
  · exact ⟨0,fun g _ a ha => smul_familyName C M S stages.graph pool g top (htop g)
      ha (boundAt_edge C stages.graph a ha)⟩
  · exact fun a ha => familyName_hs C M S stages.graph pool H hH
      (native_prefix_exists C M hΩ S H prefixExact) top htop ha (boundAt_edge C stages.graph a ha)

theorem selector_hs (hΩ : Ω.val=ωSet) (stages : StageData C Ω K A L R)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R)
    (S : LiteralAction C M G (Q:=Q) A Ω L R)
    (H : ℕ → Subgroup G) (hH : Antitone H)
    (prefixExact : ∀ m (g : G), g∈H m ↔ FixesBelow C (S.codeOf g) (natTag C hΩ m))
    (top : ℙ) (htop : ∀ g : G, g • top=top) (n : T) (hn : n.val∈Ω.val) :
    Name.HS (Generated H) (selectorName C M stages.graph top Ω n) := by
  obtain ⟨m,k,hk,hFix⟩ := native_prefix_exists C M hΩ S H prefixExact n hn
  have fix (g : G) (hg : g∈H m) (a : T) (ha : a.val∈A.val) :
      g • rowName C M top a n (zero C M) (boundAt C stages.graph a ha) =
        rowName C M top a n (zero C M) (boundAt C stages.graph a ha) := by
    have hα := boundAt_edge C stages.graph a ha
    have hz := (stage_local_facts C M hΩ stages).1 a _ hα
    exact smul_literal_rowName C M S stages.graph pool g top (htop g) ha hn hα hz hz
      (.inr ⟨rfl,fun ⟨d,hd⟩ => hFix g hg ⟨a,n,zero C M,d,zero C M,hk,hd⟩⟩)
  apply indexed_hs C M true stages.graph H hH top htop Ω n (zero C M)
  · exact ⟨m,fix⟩
  · intro a ha
    change Name.HS (Generated H) (rowName C M top a n (zero C M) (boundAt C stages.graph a ha))
    refine (Name.hs_iff _ _).mpr ⟨symmetric_iff.mpr ⟨m,fun g hg => fix g hg a ha⟩,?_⟩
    rintro x ⟨p,hp⟩
    obtain ⟨d,_,_,rfl⟩ := (rowName_entries C M).mp hp
    exact check_hs H top htop d

theorem actual_global_and_selector_in_W
    (hΩ : Ω.val=ωSet) (stages : StageData C Ω K A L R)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R)
    (S : LiteralAction C M G (Q:=Q) A Ω L R)
    (H : ℕ → Subgroup G) (hH : Antitone H)
    (prefixExact : ∀ m (g : G), g∈H m ↔ FixesBelow C (S.codeOf g) (natTag C hΩ m))
    (top : ℙ) (htop : ∀ g : G, g • top=top) (F : Set ℙ) :
    InW (codeGround C Q).arena (Generated H) F
      (Name.val F (globalFamilyName C M stages.graph top Ω)) ∧
    ∀ n : T, n.val∈Ω.val → InW (codeGround C Q).arena (Generated H) F
      (Name.val F (selectorName C M stages.graph top Ω n)) := by
  exact ⟨⟨_,indexedName_admitted C M false stages.graph top Ω _ _,
    globalFamily_hs C M hΩ stages pool S H hH prefixExact top htop,rfl⟩,
    fun n hn => ⟨_,indexedName_admitted C M true stages.graph top Ω n _,
      selector_hs C M hΩ stages pool S H hH prefixExact top htop n hn,rfl⟩⟩

#print axioms selector_actual_value
#print axioms actual_global_and_selector_in_W

end
end KYGroundModel.PriorGlobalSupport
