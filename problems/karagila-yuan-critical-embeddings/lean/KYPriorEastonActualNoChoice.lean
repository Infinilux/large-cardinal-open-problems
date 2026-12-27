import KYPriorEastonFamilyHS
import KYCohenNoChoice
import KYGroundGenericity

set_option maxHeartbeats 1000000
set_option Elab.async false

/-! Exact Section 4 no-choice in the typed prior-ground symmetric model.
No ambient cardinal arithmetic and no auxiliary obstruction generic
requirements occur. -/
namespace KYGroundModel.PriorEastonActualNoChoice

open KYForcingNames KYForcingNames.Atomic KYForcingNames.FirstOrder
open GroundDischarge GroundHS GroundOrbit
open PriorEastonConditions PriorEastonForcingCodes PriorEastonAtomicRows
open PriorEastonRowAction PriorEastonFamilyAdmission PriorEastonFamilyHS PriorEastonRowAdmission
open PriorEastonSupport (FixesBelow natTag)
open PriorEastonAssembly (zero one bits StageData)
open KYFinalRank (ωSet natSet mem_ωSet)
open KYCohenNames.ChoiceTruth
open UniformSupportChoice.ActualNameBridge
open scoped Classical
noncomputable section
universe u v
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val

private theorem family_children {N : Set (Name ℙ)}
    (closed : ∀ ⦃x y⦄, x∈N → Name.Child y x → y∈N)
    (top : ℙ) (a α Ω : T)
    (hfam : familyName C M top a α Ω∈N) (n : T) (hn : n.val∈Ω.val) :
    Name.check top n.val∈N ∧ blockName C M top a n α∈N ∧
      ∀ i : T, i.val∈α.val → rowName C M top a n i α∈N := by
  let t := Name.check top n.val
  let B := blockName C M top a n α
  have pair_mem : kpairName top t B∈N :=
    closed hfam ⟨top,(familyName_entries C M top a α Ω _ _).mpr ⟨rfl,n,hn,rfl⟩⟩
  have double_mem : pairSetName top t B∈N :=
    closed pair_mem ⟨top,entries_pairSetName_iff.mpr ⟨rfl,.inr rfl⟩⟩
  refine ⟨closed double_mem ⟨top,entries_pairSetName_iff.mpr ⟨rfl,.inl rfl⟩⟩,
    closed double_mem ⟨top,entries_pairSetName_iff.mpr ⟨rfl,.inr rfl⟩⟩,?_⟩
  intro i hi
  exact closed (closed double_mem ⟨top,entries_pairSetName_iff.mpr ⟨rfl,.inr rfl⟩⟩)
    ⟨top,(blockName_entries C M top a n α _ _).mpr ⟨rfl,i,hi,rfl⟩⟩

variable {G : Type v} [Group G] [MulAction G (Typed Q.val)]
variable {A Ω L R K : GroundType C}

theorem actual_noChoice_truthOnly
    (hΩ : Ω.val=ωSet) (hK : K.val.IsOrdinal) (stages : StageData C Ω K A L R)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R)
    (S : LiteralAction C M G (Q:=Q) A Ω L R)
    (H : ℕ → Subgroup G) (hH : Antitone H)
    (blockFix_exact : ∀ m (g : G), g∈H m ↔ FixesBelow C (S.codeOf g) (natTag C hΩ m))
    (top : ℙ) (hTop : ∀ p, p≤top) (fixedTop : ∀ g : G, g • top=top)
    (a α : T) (ha : a.val∈A.val) (hLα : ZFSet.pair a.val α.val∈L.val)
    (F : Set ℙ)
    (generic : let W := admittedHS (codeGround C Q).arena (Generated H)
      GenericOver (FirstOrder.obligations W W) F) :
    ¬ ∃ z, InW (codeGround C Q).arena (Generated H) F z ∧
      KYRankGraph.ChoiceFor (Name.val F (familyName C M top a α Ω)) z := by
  let C' := codeGround C Q
  have M' : GroundModelZF C' := M
  let V := C'.arena
  let W := admittedHS V (Generated H)
  let fam := familyName C M top a α Ω
  have hTopF : top∈F := by
    obtain ⟨p,hp⟩ := generic.nonempty
    exact generic.up hp (hTop p)
  have prefixSupport (n : T) (hn : n.val∈Ω.val) : ∃ m : ℕ, ∃ k : T, n.val∈k.val ∧
      ∀ g∈H m, FixesBelow C (S.codeOf g) k := by
    obtain ⟨m,hm⟩ := (mem_ωSet n.val).mp (hΩ ▸ hn)
    refine ⟨m+1,natTag C hΩ (m+1),?_,fun g hg => (blockFix_exact _ _).mp hg⟩
    change n.val∈natSet (m+1)
    rw [hm,natSet_succ]
    exact ZFSet.mem_insert_iff.mpr (.inl rfl)
  have closed : ∀ ⦃x y⦄, x∈W → Name.Child y x → y∈W :=
    fun _ _ hx hy => admittedHS_child hx hy
  have groundPair : ∀ {x y}, V.admits x → V.admits y → V.admits (pairSetName top x y) :=
    fun hx hy => pairSetName_admitted C' M' (nativeRootCoding C Q) top hx hy
  have hW : PairClosed W top :=
    fun _ _ hx hy => ⟨groundPair hx.1 hy.1,pairSetName_hs hH top fixedTop hx.2 hy.2⟩
  have hTrans : TransitiveValues (values W F) := by
    intro x y hx hy
    obtain ⟨n,hn,hv⟩ := hy
    exact (inW_iff_image V (Generated H) F x).mp
      (transitive (show InW V (Generated H) F y from ⟨n,hn.1,hn.2,hv⟩) hx)
  have genA : GenericOver (Atomic.obligations W) F := generic.mono Set.subset_union_left
  have hfam : fam∈W :=
    ⟨familyName_admitted C M top a α Ω,
     familyName_hs C M S stages.graph pool H hH prefixSupport top fixedTop ha hLα⟩
  rintro ⟨z,⟨f,hgf,hsf,hvf⟩,hChoice⟩
  subst z
  have hf : f∈W := ⟨hgf,hsf⟩
  let ρ : Fin 1 → Name ℙ := fun _ => f
  have hρ : EnvIn W ρ := fun _ => hf
  have hSat : Sat (values W F) (singleF 0) (Name.val F ∘ ρ) :=
    sat_singleF_of_functional hTrans _ 0 ⟨f,hf,rfl⟩ hChoice.2.2
  obtain ⟨p,hp,hpSingle⟩ := (truth_childClosed W F generic closed _ _ hρ).mpr hSat
  obtain ⟨m,hm⟩ := KYGroundModel.symmetric_iff.mp ((Name.hs_iff _ _).mp hsf).1
  let n := natTag C hΩ m
  have hn : n.val∈Ω.val := hΩ.symm ▸ (mem_ωSet _).mpr ⟨m,rfl⟩
  have sup : ∀ g, FixesBelow C (S.codeOf g) n → g • f=f :=
    fun g hg => hm g ((blockFix_exact m g).mpr hg)
  apply no_supported_row_choice C M hΩ hK stages pool S top hTop fixedTop p f a α n ha hLα hn sup
  · intro q hqp i j hi hj hfi hfj
    obtain ⟨hnm,_,hRows⟩ := family_children C M closed top a α Ω hfam n hn
    exact force_single_graph W top hTop hW p f hpSingle q hqp _ _ _ hnm
      (hRows i hi) (hRows j hj) hfi hfj
  · have hBlock : ZFSet.pair n.val (Name.val F (blockName C M top a n α)) ∈ Name.val F fam :=
      (familyName_val C M top a α Ω hTopF _).mpr ⟨n,hn,rfl⟩
    obtain ⟨y,hy,hyf⟩ := hChoice.2.1 _ _ hBlock
    obtain ⟨i,hi,hei⟩ := (blockName_val C M top a n α hTopF y).mp hy
    obtain ⟨hnm,_,hRows⟩ := family_children C M closed top a α Ω hfam n hn
    let k := kpairName top (Name.check top n.val) (rowName C M top a n i α)
    have hk := kpair_closed hW hnm (hRows i hi)
    have hkv : Name.val F k∈Name.val F f := by
      dsimp only [k]
      rw [val_kpairName hTopF,Name.val_check hTopF,←hei]
      exact hyf
    obtain ⟨q,hq,hqMem⟩ := ((atomic_truth W F genA closed k f hk hf).2.1).mpr hkv
    obtain ⟨r,_,hrp,hrq⟩ := generic.directed hp hq
    exact ⟨r,hrp,i,hi,memForce_mono hrq hqMem⟩

/-- An externally supplied *ordinary* generic over the actual prior model
meets all truth-lemma obligations once the native ground action and support
tables are connected. No additional denser generic is assumed. -/
theorem actual_noChoice_externalF
    (hΩ : Ω.val=ωSet) (hK : K.val.IsOrdinal) (stages : StageData C Ω K A L R)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R)
    (S : LiteralAction C M G (Q:=Q) A Ω L R)
    (H : ℕ → Subgroup G) (hH : Antitone H)
    (blockFix_exact : ∀ m (g : G), g∈H m ↔ FixesBelow C (S.codeOf g) (natTag C hΩ m))
    (Ctx : GroundForcing.Context (codeGround C Q) (code (Q:=Q.val)) H)
    (top : ℙ) (hTop : ∀ p, p≤top) (fixedTop : ∀ g : G, g • top=top)
    (a α : T) (ha : a.val∈A.val) (hLα : ZFSet.pair a.val α.val∈L.val)
    (F : Set ℙ) (extF : ExternalF C Q F) :
    ¬ ∃ z, InW (codeGround C Q).arena (Generated H) F z ∧
      KYRankGraph.ChoiceFor (Name.val F (familyName C M top a α Ω)) z := by
  have ordinary := GroundForcing.genericOver_of_ground_globalMeeting
    (code (Q:=Q.val)) code_injective C.ground C.transitive
    (show GroundModelZF (codeGround C Q) from M) H Ctx F extF.nonempty
    (fun hp hle => extF.up hp hle) (fun hp hq => extF.directed hp hq) (by
      intro E hE dense
      obtain ⟨D,hD,hTrace⟩ := hE
      obtain ⟨q,hq,hqD⟩ := extF.meet ⟨D,hD⟩ (fun p => by
        obtain ⟨r,hr,hR⟩ := dense p
        exact ⟨r,hr,(hTrace r).mpr hR⟩)
      exact ⟨q,hq,(hTrace q).mp hqD⟩)
  exact actual_noChoice_truthOnly C M hΩ hK stages pool S H hH blockFix_exact
    top hTop fixedTop a α ha hLα F ordinary


#print axioms actual_noChoice_truthOnly
#print axioms actual_noChoice_externalF

end
end KYGroundModel.PriorEastonActualNoChoice
