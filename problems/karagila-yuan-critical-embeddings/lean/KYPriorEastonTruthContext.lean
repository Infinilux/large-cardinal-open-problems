import KYPriorEastonActualNoChoice

set_option maxHeartbeats 700000
set_option Elab.async false

/-! Ground support, action, and order tables supply the exact truth
compiler Context for the literal prior-ground forcing. -/
namespace KYGroundModel.PriorEastonTruthContext

open KYForcingNames GroundDischarge GroundHS GroundNameAction GroundAtomic GroundForcing
open PriorEastonConditions PriorEastonForcingCodes PriorEastonRowAction
open PriorEastonSupport PriorEastonAction
open PriorEastonAssembly (zero one bits StageData empty_condition)
open KYFinalRank (ωSet mem_ωSet)
open PriorEastonFamilyAdmission PriorEastonActualNoChoice PriorEastonFamilyHS
open GroundOrbit (natSet_succ)
open scoped Classical
noncomputable section
universe u v
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val
variable {G : Type v} [Group G] [MulAction G (Typed Q.val)]
variable {A Ω L R : GroundType C}

theorem exists_native_context (hΩ : Ω.val=ωSet)
    (S : LiteralAction C M G (Q:=Q) A Ω L R)
    (H : ℕ → Subgroup G) (G₀ : T)
    (hG : ∀ z : T, z.val∈G₀.val ↔ ∃ g : G, S.codeOf g=z)
    (blockFix_exact : ∀ m (g : G), g∈H m ↔ FixesBelow C (S.codeOf g) (natTag C hΩ m)) :
    Nonempty (Context (codeGround C Q) (code (Q:=Q.val)) H) := by
  let C' := codeGround C Q
  obtain ⟨D⟩ := typedPosetCodes C (M:=M) Q
  obtain ⟨I,hI⟩ := incidence_table C (M:=M) G₀ Ω
  obtain ⟨A₀,hA⟩ := actionTable C (M:=M) G₀ Q (zero C M)
  have hQ : D.conditions=Q := by
    apply PriorEastonTransport.exact_set_unique C
    intro q
    constructor
    · intro hq
      obtain ⟨p,hp⟩ := D.exactCode q.val hq
      exact hp ▸ code_mem p
    · intro hq
      obtain ⟨p,hp⟩ := code_surjective hq
      exact hp ▸ D.complete p
  let supports : SupportCodes C' H :=
    { groupCode := S.codeOf
      indexCode := natTag C hΩ
      groups := G₀
      indices := Ω
      incidence := I
      group_mem := fun g => (hG _).mpr ⟨g,rfl⟩
      group_exact := fun c hc => (hG c).mp hc
      index_mem := fun m => hΩ.symm ▸ (mem_ωSet _).mpr ⟨m,rfl⟩
      index_exact := fun c hc => by
        obtain ⟨m,hm⟩ := (mem_ωSet c.val).mp (hΩ ▸ hc)
        exact ⟨m,Subtype.ext hm.symm⟩
      incidence_correct := fun m g => by
        let k := natTag C hΩ m
        let z : T := ⟨_,GroundOrbit.rawPair_ground C M k.property (S.codeOf g).property⟩
        change z.val∈I.val ↔ g∈H m
        rw [hI z,blockFix_exact]
        constructor
        · rintro ⟨k',g',hEq,_,_,hfix⟩
          obtain ⟨hk,hg⟩ := ZFSet.pair_injective hEq
          change FixesBelow C (S.codeOf g) k
          rw [show k=k' from Subtype.ext hk,show S.codeOf g=g' from Subtype.ext hg]
          exact hfix
        · exact fun h => ⟨k,S.codeOf g,rfl,hΩ.symm ▸ (mem_ωSet _).mpr ⟨m,rfl⟩,
            (hG _).mpr ⟨g,rfl⟩,h⟩ }
  let actions : UniformActionCodes C' (code (Q:=Q.val)) H supports :=
    { conditions := Q
      actions := A₀
      complete := code_mem
      exactCode := fun z hz => code_surjective hz
      actionCorrect := fun g p q => by
        let p' := asGround C p
        let q' := asGround C q
        let z : T := ⟨actionTag (S.codeOf g).val p'.val q'.val,GroundOrbit.rawPair_ground C M
          (S.codeOf g).property (GroundOrbit.rawPair_ground C M p'.property q'.property)⟩
        change z.val∈A₀.val ↔ g • p=q
        rw [hA z]
        constructor
        · rintro ⟨g',p'',q'',he,_,_,_,himg⟩
          obtain ⟨hg,h⟩ := ZFSet.pair_injective he
          obtain ⟨hp,hq⟩ := ZFSet.pair_injective h
          have hg' : S.codeOf g=g' := Subtype.ext hg
          have hp' : p'=p'' := Subtype.ext hp
          have hq' : q'=q'' := Subtype.ext hq
          have hImage : Image C (S.codeOf g) (zero C M) p' q' :=
            hg'.symm ▸ hp'.symm ▸ hq'.symm ▸ himg
          have hcode : code (g • p)=code q :=
            congrArg (fun t : T => t.val) (image_unique C (S.image g p) hImage)
          exact code_injective hcode
        · intro h
          have hm := S.image g p
          rw [h] at hm
          exact ⟨S.codeOf g,p',q',rfl,(hG _).mpr ⟨g,rfl⟩,code_mem p,code_mem q,hm⟩ }
  exact ⟨⟨D,supports,actions,hQ.symm⟩⟩

variable {K : GroundType C}

theorem exists_native_top (hΩ : Ω.val=ωSet) (stages : StageData C Ω K A L R)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R)
    (S : LiteralAction C M G (Q:=Q) A Ω L R) :
    ∃ p₀ : ℙ, code p₀=∅ ∧ (∀ p, p≤p₀) ∧ ∀ g : G, g • p₀=p₀ := by
  obtain ⟨p₀,he⟩ := code_surjective ((pool (zero C M)).mpr (empty_condition C M hΩ stages))
  have fixed (g : G) : g • p₀=p₀ := by
    apply code_injective
    rw [he]
    apply ZFSet.ext
    intro z
    refine ⟨fun hz => ?_,fun h => (ZFSet.notMem_empty _ h).elim⟩
    obtain ⟨x,hx,_⟩ := (S.image g p₀ ⟨z,C.transitive hz (asGround C (g • p₀)).property⟩).mp hz
    change x.val∈code p₀ at hx
    rw [he] at hx
    exact (ZFSet.notMem_empty _ hx).elim
  exact ⟨p₀,he,fun p => by
    change code p₀⊆code p
    rw [he]
    exact fun x hx => (ZFSet.notMem_empty x hx).elim,fixed⟩


theorem actual_family_in_W
    (hΩ : Ω.val=ωSet) {K : T}
    (stages : StageData C Ω K A L R)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R)
    (S : LiteralAction C M G (Q:=Q) A Ω L R)
    (H : ℕ → Subgroup G) (hH : Antitone H)
    (blockFix_exact : ∀ m (g : G), g∈H m ↔ FixesBelow C (S.codeOf g) (natTag C hΩ m))
    (p₀ : ℙ) (fixedTop : ∀ g : G, g • p₀=p₀)
    (a α : T) (ha : a.val∈A.val) (hLα : ZFSet.pair a.val α.val∈L.val) (F : Set ℙ) :
    InW (codeGround C Q).arena (Generated H) F (Name.val F (familyName C M p₀ a α Ω)) := by
  refine ⟨_,familyName_admitted C M p₀ a α Ω,
    familyName_hs C M S stages.graph pool H hH ?_ p₀ fixedTop ha hLα,rfl⟩
  intro n hn
  obtain ⟨m,hm⟩ := (mem_ωSet n.val).mp (hΩ ▸ hn)
  refine ⟨m+1,natTag C hΩ (m+1),?_,fun g hg => (blockFix_exact _ _).mp hg⟩
  change n.val∈KYFinalRank.natSet (m+1)
  rw [hm,natSet_succ]
  exact ZFSet.mem_insert_iff.mpr (.inl rfl)

/-- No choice in the actual prior-ground ω-family under ordinary
ground genericity. The top and the entire truth compiler context are
derived, not supplied. Only the actual group laws/realizer remain
to be instantiated by the native sparse row group. -/
theorem actual_noChoice_native_top (hΩ : Ω.val=ωSet) (hK : K.val.IsOrdinal)
    (stages : StageData C Ω K A L R)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R)
    (S : LiteralAction C M G (Q:=Q) A Ω L R)
    (H : ℕ → Subgroup G) (hH : Antitone H) (G₀ : T)
    (hG : ∀ z : T, z.val∈G₀.val ↔ ∃ g : G, S.codeOf g=z)
    (blockFix_exact : ∀ m (g : G), g∈H m ↔ FixesBelow C (S.codeOf g) (natTag C hΩ m))
    (a α : T) (ha : a.val∈A.val) (hLα : ZFSet.pair a.val α.val∈L.val)
    (F : Set ℙ) (extF : ExternalF C Q F) : ∃ p₀ : ℙ, code p₀=∅ ∧
    InW (codeGround C Q).arena (Generated H) F (Name.val F (familyName C M p₀ a α Ω)) ∧
    ¬ ∃ z, InW (codeGround C Q).arena (Generated H) F z ∧
      KYRankGraph.ChoiceFor (Name.val F (familyName C M p₀ a α Ω)) z := by
  obtain ⟨Ctx⟩ := exists_native_context C M hΩ S H G₀ hG blockFix_exact
  obtain ⟨p₀,he,hTop,fixedTop⟩ := exists_native_top C M hΩ stages pool S
  exact ⟨p₀,he,actual_family_in_W C M hΩ stages pool S H hH blockFix_exact p₀ fixedTop a α ha hLα F,
    actual_noChoice_externalF C M hΩ hK stages pool S H hH blockFix_exact
    Ctx p₀ hTop fixedTop a α ha hLα F extF⟩


#print axioms exists_native_context
#print axioms actual_family_in_W
#print axioms actual_noChoice_native_top

end
end KYGroundModel.PriorEastonTruthContext
