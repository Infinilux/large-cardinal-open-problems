import KYCodedPositive

/-! An auditable witness of the actual W-admissible quotient lineage,
retained as a conclusion of the positive rank embedding. -/
namespace KYGroundModel.Positive

open KYForcingNames
open KaragilaYuan.InternalLos
open UniformSupportChoice.ActualNameBridge
open KYFinalRank KYGroundModel.BoundedUltrapower
open scoped FirstOrder Classical

universe u v
variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}
variable {N : Ambient.Target.{u}}

local notation "W₀" => WType V (acceptable H) F
local notation "X" => (actualW V H F)
local notation "D₀" => groundData O

/-- The quotient representatives have the same W's admitted graphs
by the definition of groundData. Membership in the actual measure set
U exactly agrees with the large predicate of this quotient on subsets
of K. The collapse preserves membership and has transitive image;
the rank embedding is its restriction of the constant diagonal. -/
def UltrapowerLineage (idx : I → ZFSet.{u}) (K U : W₀) (κ : Cardinal.{u})
    (target : W₀) (j : rankPart X κ.ord ↪ₑ[memLanguage] (target.val : Set ZFSet.{u})) : Prop :=
  ∃ O : WCodeOperations V H F idx,
    ∃ C : BaseClosure (groundData O) WMem, ∃ U' : InternalU (groundData O),
      UChoice U' ∧
      (∀ a : W₀, WMem a U ↔ U'.Large (fun i => idx i ∈ a.val) ∧ a.val ⊆ K.val) ∧
      ∃ c : InternalUltrapower C U' → ZFSet.{u},
        Function.Injective c ∧
        (∀ x y, c x ∈ c y ↔ ultraMem C U' x y) ∧
        (∀ y z, z ∈ c y → ∃ x, c x = z) ∧
        (∃ d : W₀, (∀ a : W₀, WMem a d ↔ ZFSet.rank a.val < Order.succ κ.ord) ∧
          target.val = c (classOf C U' (IFun.constant (groundData O) d))) ∧
        (∀ a : rankPart X κ.ord,
          (j a).val = c (classOf C U' (IFun.constant (groundData O) ⟨a.val,a.property.1⟩)))

/-- The representatives are exactly the functions whose graph is a set of W,
rather than all ambient functions. The graph equation has both directions. -/
theorem admissible_representative_iff (f : I → W₀) :
    (groundData O).GraphOK (fun i x => x = f i) ↔
      ∃ A : W₀, ∀ i x, ZFSet.pair (idx i) x.val ∈ A.val ↔ x = f i := by
  change (∃ A : W₀, (fun i x => x = f i) =
    (fun i x => ZFSet.pair (idx i) x.val ∈ A.val)) ↔ _
  constructor
  · rintro ⟨A,hA⟩
    exact ⟨A,fun i a => Iff.of_eq (congrFun (congrFun hA i) a).symm⟩
  · rintro ⟨A,hA⟩
    exact ⟨A,funext fun i => funext fun x => propext (hA i x).symm⟩

/-- Explicit proper ultrafilter laws on the actual set-coded subsets of K
in this W. The light-weight WIndexedUltra interface only needs decision and
nonemptiness; this record also keeps the intersection and monotonicity laws. -/
structure ActualInternalUltrafilter (K U : W₀) : Prop where
  onIndex : ∀ A : W₀, WMem A U → A.val ⊆ K.val
  whole : WMem K U
  nonempty : ∀ A : W₀, A.val = ∅ → ¬ WMem A U
  upwards : ∀ A B : W₀, A.val ⊆ B.val → B.val ⊆ K.val → WMem A U → WMem B U
  intersection : ∀ A B D : W₀, D.val = A.val ∩ B.val → WMem A U → WMem B U → WMem D U
  complement : ∀ A B : W₀, A.val ⊆ K.val →
    (∀ z, z ∈ B.val ↔ z ∈ K.val ∧ z ∉ A.val) → (WMem B U ↔ ¬ WMem A U)

theorem actualInternalUltrafilter_of_same
    (U' : InternalU (groundData O)) (K U : W₀)
    (inK : ∀ i, idx i ∈ K.val)
    (same : ∀ a : W₀, WMem a U ↔ U'.Large (fun i => idx i ∈ a.val) ∧ a.val ⊆ K.val) :
    ActualInternalUltrafilter K U := by
  refine ⟨fun A h => ((same A).1 h).2, ?_, ?_, ?_, ?_, ?_⟩
  · have he : (fun i => idx i ∈ K.val) = (fun _ => True) :=
      funext fun i => propext ⟨fun _ => trivial,fun _ => inK i⟩
    exact (same K).2 ⟨he.symm ▸ U'.whole,fun _ hz => hz⟩
  · intro A he h
    have he' : (fun i => idx i ∈ A.val) = (fun _ => False) := by
      rw [he]
      exact funext fun _ => propext (iff_false_intro (ZFSet.notMem_empty _))
    exact U'.proper (he' ▸ ((same A).1 h).1)
  · intro A B hab hk h
    exact (same B).2 ⟨U'.upwards ⟨A,rfl⟩ ⟨B,rfl⟩ (fun _ hp => hab hp) ((same A).1 h).1,hk⟩
  · intro A B D hD ha hb
    obtain ⟨ha',haK⟩ := (same A).1 ha
    obtain ⟨hb',_⟩ := (same B).1 hb
    have he : (fun i => idx i ∈ D.val) = (fun i => idx i ∈ A.val ∧ idx i ∈ B.val) := by
      rw [hD]
      exact funext fun _ => propext ZFSet.mem_inter
    refine (same D).2 ⟨he.symm ▸ U'.intersection ⟨A,rfl⟩ ⟨B,rfl⟩ ha' hb',?_⟩
    rw [hD]
    exact fun _ hp => haK (ZFSet.mem_inter.1 hp).1
  · intro A B hAK hB
    have he : (fun i => idx i ∈ B.val) = (fun i => ¬ idx i ∈ A.val) :=
      funext fun i => propext ((hB _).trans (and_iff_right (inK i)))
    have hBK : B.val ⊆ K.val := fun z hz => ((hB z).1 hz).1
    rw [same B,same A,he,and_iff_left hBK,and_iff_left hAK]
    exact U'.complement ⟨A,rfl⟩

set_option maxHeartbeats 650000 in
theorem actual_mathlib_coded_from_seed_with_lineage
    (hPairs : Pairs X) (hSep : Sep X) (hRep : Repl X) (hRec : SetRecursion X)
    (products : ∀ a b : W₀, ∃ p : W₀, p.val = ZFSet.prod a.val b.val)
    (powers : ∀ a : W₀, ∃ p : W₀, ∀ g : W₀, WMem g p ↔ g.val ⊆ a.val)
    (U t a₀ dom : W₀) (h₀ : WMem a₀ t) (ht : t.val.IsTransitive) (hdom : WMem dom t)
    (C : BaseClosure D₀ WMem) (U' : InternalU D₀) (J : LiftCoding D₀ WMem N)
    (derived : J.Derived U') (uc : UChoice U')
    (same : ∀ s : W₀, WMem s U ↔ U'.Large (fun i => idx i ∈ s.val) ∧ s.val ⊆ J.indexSet.val)
    (indexVal : ∀ i, (J.indexCode i).val = idx i)
    {κ : Cardinal.{u}} (hK : J.indexSet.val = κ.ord.toZFSet)
    (rankSpec : ∀ x : W₀, WMem x dom ↔ ZFSet.rank x.val < Order.succ κ.ord)
    (identityOK : (groundData O).GraphOK (fun i x => x = J.indexCode i))
    (fixLift : ∀ x : W₀, WMem x J.indexSet → Ambient.toZFSet (J.j x).val = x.val)
    (seedValue : Ambient.toZFSet J.seed.val = κ.ord.toZFSet) :
    ∃ target graph : W₀, TransitivePart (target.val : Set ZFSet.{u}) ∧
      ∃ j : rankPart X κ.ord ↪ₑ[memLanguage] (target.val : Set ZFSet.{u}),
        (∀ z, z ∈ graph.val ↔ ∃ a : rankPart X κ.ord, z = ZFSet.pair a.val (j a).val) ∧
        (∀ (b : rankPart X κ.ord) (β : Ordinal.{u}), β < κ.ord →
          b.val = β.toZFSet → (j b).val = b.val) ∧
        (∀ b : rankPart X κ.ord, b.val = κ.ord.toZFSet →
          (j b).val.IsOrdinal ∧ κ.ord.toZFSet ∈ (j b).val ∧ (j b).val ≠ b.val) ∧
        UltrapowerLineage idx J.indexSet U κ target j := by
  let K := J.indexSet
  have hx : Ambient.Extensional (WMem (V := V) (S := acceptable H) (F := F)) :=
    fun a b h => extensionality a b h
  obtain ⟨collapse,hc,hm,htr⟩ := ultrapower_transitive_collapse C U' J derived uc a₀ hx
  let c := Ambient.toZFSet ∘ collapse
  have ci : Function.Injective c := fun _ _ h => hc (Ambient.toZFSet_injective h)
  have cM (x y : InternalUltrapower C U') : c x ∈ c y ↔ ultraMem C U' x y :=
    (Ambient.mem_toZFSet_iff _ _).trans (hm x y).symm
  have cT (y : InternalUltrapower C U') (z : ZFSet.{u}) : z ∈ c y → ∃ x, c x = z := by
    obtain ⟨a,rfl⟩ := Ambient.toZFSet_surjective z
    intro hz
    obtain ⟨x,hx'⟩ := htr y a ((Ambient.mem_toZFSet_iff _ _).1 hz)
    exact ⟨x,congrArg Ambient.toZFSet hx'⟩
  have cRec (x : InternalUltrapower C U') (z : ZFSet.{u}) :
      z ∈ c x ↔ ∃ y, ultraMem C U' y x ∧ c y = z := by
    constructor
    · intro hz
      obtain ⟨y,rfl⟩ := cT x z hz
      exact ⟨y,(cM y x).1 hz,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact (cM y x).2 hy
  have idxs (i : ZFSet.{u}) : i ∈ K.val ↔ ∃ j, idx j = i := by
    constructor
    · intro hi
      obtain ⟨j,hj⟩ := (J.indexes ⟨i,transitive K.property hi⟩).1 hi
      exact ⟨j,(indexVal j).symm.trans (congrArg Subtype.val hj)⟩
    · rintro ⟨j,rfl⟩
      exact indexVal j ▸ (J.indexes _).2 ⟨j,rfl⟩
  obtain ⟨target,graph,hTarget,hGraph⟩ := coded_restriction_from_set_recursion
    hPairs hSep hRep hRec products powers K t a₀ U dom h₀ ht hdom idxs C U' same
    (ultrapower_wellFounded C U' J derived) (ultrapower_extensional C U' uc a₀ hx) c cRec
  let D := actualOrdinalCodes κ K hK
  have idxEnd : K = D.endpoint := Subtype.ext hK
  have hFix (i : OrdIndex κ) : Ambient.toZFSet (J.j (D.code i)).val = i.val.toZFSet :=
    (fixLift _ (show WMem (D.code i) K from idxEnd.symm ▸ D.mem_endpoint i)).trans (D.code_value i)
  obtain ⟨T,hT,e,ec,elem,efix,eord,emove⟩ :=
    chosen_collapse_elementary C U' J derived uc a₀ D identityOK hFix seedValue idxEnd c ci cM cT
  have etarget : (e dom).val = target.val := (ec dom).trans hTarget.symm
  have domTrans : realize WMem transitiveOneFormula (fun _ => dom) := by
    apply (realize_transitiveOne WMem dom).2
    intro y z hy hz
    exact (rankSpec z).2 ((ZFSet.rank_lt_of_mem hz).trans ((rankSpec y).1 hy))
  have targetTrans : target.val.IsTransitive := by
    rw [← etarget]
    have h := (realize_transitiveOne _ (e dom)).1
      ((elem transitiveOneFormula (fun _ => dom)).2 domTrans)
    intro y hy z hz
    exact h ⟨y,hT (e dom).property hy⟩ ⟨z,hT (hT (e dom).property hy) hz⟩ hy hz
  obtain ⟨r,rEq,rElem⟩ := restrictedEmbedding_actualSet hT e elem dom
  let r' (x : {a : W₀ // WMem a dom}) : {b : ZFSet.{u} // b ∈ target.val} :=
    ⟨(r x).val, etarget ▸ (r x).property⟩
  let domEquiv (a : rankPart X κ.ord) : {x : W₀ // WMem x dom} :=
    ⟨⟨a.val,a.property.1⟩,(rankSpec _).2 (Order.lt_succ_iff.mpr a.property.2)⟩
  have dbij : Function.Bijective domEquiv := by
    constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun z : {x : W₀ // WMem x dom} => z.val.val) h)
    · rintro ⟨a,ha⟩
      exact ⟨⟨a.val,a.property,Order.lt_succ_iff.mp ((rankSpec a).1 ha)⟩,rfl⟩
  let m (a : rankPart X κ.ord) : (target.val : Set ZFSet.{u}) := r' (domEquiv a)
  have mElem {n} (φ : Formula n) (ρ : Fin n → rankPart X κ.ord) :
      realize PartMem φ (m ∘ ρ) ↔ realize PartMem φ ρ := by
    have rbij : Function.Bijective
        (fun b : {x : ZFSet.{u} // x ∈ (e dom).val} =>
          (⟨b.val,etarget ▸ b.property⟩ : {x : ZFSet.{u} // x ∈ target.val})) := by
      constructor
      · intro a b h
        exact Subtype.ext (congrArg (fun z : {x : ZFSet.{u} // x ∈ target.val} => z.val) h)
      · rintro ⟨a,ha⟩
        exact ⟨⟨a,etarget.symm ▸ ha⟩,rfl⟩
    exact (realize_of_bijective_mem_map _ rbij (fun _ _ => Iff.rfl) φ _).trans
      ((rElem φ (domEquiv ∘ ρ)).trans
        (realize_of_bijective_mem_map domEquiv dbij (fun _ _ => Iff.rfl) φ ρ))
  let j := MembershipLanguage.elementaryEmbedding m (fun φ ρ => mElem φ ρ)
  have jEq (a : rankPart X κ.ord) : (j a).val = (e (domEquiv a).val).val :=
    rEq (domEquiv a)
  refine ⟨target,graph,(fun _ _ hb ha => targetTrans _ ha hb),j,?_,?_,?_,?_⟩
  · intro z
    rw [hGraph]
    constructor
    · rintro ⟨a,ha,he⟩
      let b : rankPart X κ.ord := ⟨a.val,a.property,Order.lt_succ_iff.mp ((rankSpec a).1 ha)⟩
      have hb : (j b).val = c (classOf C U' (IFun.constant D₀ a)) :=
        (jEq b).trans (ec a)
      exact ⟨b,hb.symm ▸ he⟩
    · rintro ⟨b,he⟩
      have hb := (jEq b).trans (ec (domEquiv b).val)
      exact ⟨(domEquiv b).val,(domEquiv b).property,hb ▸ he⟩
  · intro b β hβ hb
    let i : OrdIndex κ := ⟨β,hβ⟩
    have he : (domEquiv b).val = D.code i := Subtype.ext (hb.trans (D.code_value i).symm)
    rw [jEq,he,efix i,hb]
  · intro b hb
    have he : (domEquiv b).val = D.endpoint := Subtype.ext hb
    have hw : (j b).val = (e D.endpoint).val := (jEq b).trans (congrArg (Subtype.val ∘ e) he)
    have hin : κ.ord.toZFSet ∈ (j b).val := hw.symm ▸ emove
    exact ⟨hw.symm ▸ eord,hin,fun hm => ZFSet.mem_irrefl _ ((hm.trans hb) ▸ hin)⟩

  · refine ⟨O,C,U',uc,same,c,ci,cM,cT,⟨dom,rankSpec,hTarget⟩,?_⟩
    intro a
    exact (jEq a).trans (ec (domEquiv a).val)

#print axioms actual_mathlib_coded_from_seed_with_lineage
end KYGroundModel.Positive
