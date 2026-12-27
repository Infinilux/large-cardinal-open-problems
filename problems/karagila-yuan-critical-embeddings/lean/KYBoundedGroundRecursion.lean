import KYGroundHSFormula

/-! Genuine ground-table construction from bounded Separation and Power.
No input assumes a final table or a ground recursion theorem. -/

namespace KYGroundModel.GroundTables

open KYForcingNames
open GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open scoped Classical

universe u
variable {P : Type u}

/-- A set-bounded truth table with well-founded lower dependencies.
Rows inspect only cells on lower nodes. -/
structure Rule where
  nodes : ZFSet.{u}
  keys : ZFSet.{u}
  lower : ZFSet.{u} → ZFSet.{u} → Prop
  wf : WellFounded lower
  bit : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop
  localRule : ∀ a ∈ nodes, ∀ i ∈ keys, ∀ T U,
    (∀ b ∈ nodes, lower b a → ∀ j ∈ keys,
      ZFSet.pair b j ∈ T ↔ ZFSet.pair b j ∈ U) →
    (bit a T i ↔ bit a U i)

structure Good (R : Rule.{u}) (D T : ZFSet.{u}) : Prop where
  domain : D ⊆ R.nodes
  bounded : T ⊆ ZFSet.prod D R.keys
  down : ∀ a ∈ D, ∀ b ∈ R.nodes, R.lower b a → b ∈ D
  exactBit : ∀ a ∈ D, ∀ i ∈ R.keys, ZFSet.pair a i ∈ T ↔ R.bit a T i

theorem good_agree (R : Rule.{u}) {D T E U : ZFSet.{u}}
    (h : Good R D T) (k : Good R E U) (a : ZFSet.{u}) :
    a ∈ D → a ∈ E → ∀ i ∈ R.keys, ZFSet.pair a i ∈ T ↔ ZFSet.pair a i ∈ U := by
  refine R.wf.induction (C := fun a ↦ a ∈ D → a ∈ E → ∀ i ∈ R.keys,
    ZFSet.pair a i ∈ T ↔ ZFSet.pair a i ∈ U) a ?_
  intro a ih ha he i hi
  exact (h.exactBit a ha i hi).trans
    ((R.localRule a (h.domain ha) i hi T U
      (fun b hb hba j hj ↦ ih b hba (h.down a ha b hb hba) (k.down a he b hb hba) j hj)).trans
      (k.exactBit a he i hi).symm)

private def proj (second : Bool) (d t : ZFSet.{u}) := if second then t else d

private def projMemberAt {n : ℕ} (second : Bool) (x set : Fin n) : Formula n :=
  .ex (.and (.mem 0 set.succ)
    (.ex (.ex (.and (pairAt 2 1 0) (.mem x.succ.succ.succ (if second then 0 else 1))))))

private theorem realize_projMemberAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (second : Bool) (x set : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (projMemberAt second x set) ρ ↔
      ∃ d t, ZFSet.pair d t ∈ (ρ set).1 ∧ (ρ x).1 ∈ proj second d t := by
  have hs :
      realize GroundMem (projMemberAt second x set) ρ ↔
        ∃ c : GroundType C, c.1 ∈ (ρ set).1 ∧ ∃ d t : GroundType C,
          c.1 = ZFSet.pair d.1 t.1 ∧ (ρ x).1 ∈ proj second d.1 t.1 := by
    cases second <;> simp only [projMemberAt, realize, ground_realize_pairAt C M, Bool.false_eq_true,
      ↓reduceIte, proj]
    · rfl
    · rfl
  rw [hs]
  constructor
  · rintro ⟨c, hc, d, t, he, hx⟩
    exact ⟨d.1, t.1, he ▸ hc, hx⟩
  · rintro ⟨d, t, hp, hx⟩
    obtain ⟨hd, ht⟩ := pair_components_ground C (ρ set).2 hp
    exact ⟨⟨_, C.transitive hp (ρ set).2⟩, hp, ⟨d, hd⟩, ⟨t, ht⟩, rfl, hx⟩

/-- Project and union all domains or all truth sets of an actual ground
collection, restricting to a specified ground bound. -/
private def projected (second : Bool) (A B : ZFSet.{u}) : ZFSet.{u} :=
  B.sep (fun x ↦ ∃ d t, ZFSet.pair d t ∈ A ∧ x ∈ proj second d t)

private theorem projected_ground (C : CodedGround P) (M : GroundModelZF C)
    (second : Bool) {A B : ZFSet.{u}} (hA : A ∈ C.ground) (hB : B ∈ C.ground) :
    projected second A B ∈ C.ground := by
  apply sep_ground_of_definable C M hB
  refine ⟨1, projMemberAt second (0 : Fin 2) (Fin.succ (0 : Fin 1)), (fun _ ↦ ⟨A, hA⟩), ?_⟩
  intro z _
  exact (realize_projMemberAt C M second (0 : Fin 2) (Fin.succ (0 : Fin 1)) (extend z (fun _ ↦ ⟨A, hA⟩))).symm

private theorem union_ground (C : CodedGround P) (M : GroundModelZF C)
    {a b : ZFSet.{u}} (ha : a ∈ C.ground) (hb : b ∈ C.ground) : a ∪ b ∈ C.ground := by
  rw [← ZFSet.sUnion_pair]
  exact sUnion_ground C M (pair_ground C M ha hb)

/-- Definability obligations for the two explicit bounded syntactic
predicates, neither of which assumes there exists a total table. -/
structure GroundRules (C : CodedGround P) (R : Rule.{u}) where
  nodesGround : R.nodes ∈ C.ground
  keysGround : R.keys ∈ C.ground
  goodTableDef : ∀ B ∈ C.ground,
    DefinableOn C B (fun z ↦ ∃ D T, z = ZFSet.pair D T ∧ Good R D T)
  newRowDef : ∀ a ∈ R.nodes, ∀ T ∈ C.ground,
    DefinableOn C (ZFSet.prod ({a} : ZFSet.{u}) R.keys)
      (fun z ↦ ∃ i ∈ R.keys, z = ZFSet.pair a i ∧ R.bit a T i)

/-- Internal power + exact bounded Separation construct a total ground
table. The proof takes the ground collection of all correct partial tables
and uses external well-foundedness to show its union cannot miss a node. -/
theorem total_ground_table (C : CodedGround P) (M : GroundModelZF C) (R : Rule.{u})
    (definable : GroundRules C R) :
    ∃ T ∈ C.ground, Good R R.nodes T := by
  let K := ZFSet.prod R.nodes R.keys
  have hK : K ∈ C.ground := prod_ground C M definable.nodesGround definable.keysGround
  obtain ⟨U, hU, hUm⟩ := internal_power_ground C M definable.nodesGround
  obtain ⟨V, hV, hVm⟩ := internal_power_ground C M hK
  let B := ZFSet.prod U V
  have hB : B ∈ C.ground := prod_ground C M hU hV
  let A := B.sep (fun z ↦ ∃ D T, z = ZFSet.pair D T ∧ Good R D T)
  have hA : A ∈ C.ground := sep_ground_of_definable C M hB (definable.goodTableDef B hB)
  have hA_iff {D T : ZFSet.{u}} :
      ZFSet.pair D T ∈ A ↔ D ∈ C.ground ∧ T ∈ C.ground ∧ Good R D T := by
    constructor
    · intro hDT
      obtain ⟨hB', D', T', he, hh⟩ := ZFSet.mem_sep.mp hDT
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      obtain ⟨hd, ht⟩ := ZFSet.pair_mem_prod.mp hB'
      exact ⟨(hUm _).mp hd |>.1, (hVm _).mp ht |>.1, hh⟩
    · rintro ⟨hd,ht,h⟩
      have hTK : T ⊆ K := by
        intro z hz
        obtain ⟨b,hb,i,hi,rfl⟩ := ZFSet.mem_prod.mp (h.bounded hz)
        exact ZFSet.pair_mem_prod.mpr ⟨h.domain hb,hi⟩
      exact ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨(hUm _).mpr ⟨hd,h.domain⟩,(hVm _).mpr ⟨ht,hTK⟩⟩,
          D, T, rfl, h⟩
  let D := projected false A R.nodes
  let T := projected true A K
  have hDg : D ∈ C.ground := projected_ground C M false hA definable.nodesGround
  have hTg : T ∈ C.ground := projected_ground C M true hA hK
  have hD_iff {a : ZFSet.{u}} :
      a ∈ D ↔ ∃ d t, ZFSet.pair d t ∈ A ∧ a ∈ d := by
    constructor
    · exact fun h ↦ (ZFSet.mem_sep.mp h).2
    · rintro ⟨d,t,h,ha⟩
      exact ZFSet.mem_sep.mpr ⟨(hA_iff.mp h).2.2.domain ha,d,t,h,ha⟩
  have hT_iff {z : ZFSet.{u}} :
      z ∈ T ↔ ∃ d t, ZFSet.pair d t ∈ A ∧ z ∈ t := by
    constructor
    · exact fun h ↦ (ZFSet.mem_sep.mp h).2
    · rintro ⟨d,t,h,hz⟩
      let g := (hA_iff.mp h).2.2
      have hbound := g.bounded hz
      obtain ⟨b,hbd,i,hi,rfl⟩ := ZFSet.mem_prod.mp hbound
      exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨g.domain hbd,hi⟩,d,t,h,hz⟩
  have one_table_agree {d t a : ZFSet.{u}} (hdt : ZFSet.pair d t ∈ A) (ha : a ∈ d)
      (i : ZFSet.{u}) (hi : i ∈ R.keys) : ZFSet.pair a i ∈ T ↔ ZFSet.pair a i ∈ t := by
    constructor
    · intro h
      obtain ⟨e,u,heu,hu⟩ := hT_iff.mp h
      let k := (hA_iff.mp heu).2.2
      have hae := (ZFSet.pair_mem_prod.mp (k.bounded hu)).1
      exact (good_agree R k (hA_iff.mp hdt).2.2 a hae ha i hi).mp hu
    · exact fun h ↦ hT_iff.mpr ⟨d,t,hdt,h⟩
  have hGood : Good R D T := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro a ha
      exact (ZFSet.mem_sep.mp ha).1
    · intro z hz
      obtain ⟨d,t,hdt,ht⟩ := hT_iff.mp hz
      obtain ⟨a,ha,i,hi,rfl⟩ := ZFSet.mem_prod.mp ((hA_iff.mp hdt).2.2.bounded ht)
      exact ZFSet.pair_mem_prod.mpr ⟨hD_iff.mpr ⟨d,t,hdt,ha⟩,hi⟩
    · intro a ha b hb hba
      obtain ⟨d,t,hdt,ha'⟩ := hD_iff.mp ha
      exact hD_iff.mpr ⟨d,t,hdt,(hA_iff.mp hdt).2.2.down a ha' b hb hba⟩
    · intro a ha i hi
      obtain ⟨d,t,hdt,ha'⟩ := hD_iff.mp ha
      let g := (hA_iff.mp hdt).2.2
      exact (one_table_agree hdt ha' i hi).trans ((g.exactBit a ha' i hi).trans
        (R.localRule a (g.domain ha') i hi t T (fun b hb hba j hj ↦
          (one_table_agree hdt (g.down a ha' b hb hba) j hj).symm)))
  have hAll (a : ZFSet.{u}) : a ∈ R.nodes → a ∈ D := by
    refine R.wf.induction (C := fun a ↦ a ∈ R.nodes → a ∈ D) a ?_
    intro a ih ha
    by_contra hMissing
    have hag := C.transitive ha definable.nodesGround
    let rowBound := ZFSet.prod ({a} : ZFSet.{u}) R.keys
    have hrowBound : rowBound ∈ C.ground :=
      prod_ground C M (singleton_ground C M hag) definable.keysGround
    let row := rowBound.sep (fun z ↦ ∃ i ∈ R.keys, z = ZFSet.pair a i ∧ R.bit a T i)
    have hrowGround : row ∈ C.ground :=
      sep_ground_of_definable C M hrowBound (definable.newRowDef a ha T hTg)
    have hrow (i : ZFSet.{u}) (hi : i ∈ R.keys) :
        ZFSet.pair a i ∈ row ↔ R.bit a T i := by
      constructor
      · intro h
        obtain ⟨_,j,_,he,hj⟩ := ZFSet.mem_sep.mp h
        exact (ZFSet.pair_inj.mp he).2.symm ▸ hj
      · intro h
        exact ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl,hi⟩,i,hi,rfl,h⟩
    let D' := D ∪ ({a} : ZFSet.{u})
    let T' := T ∪ row
    have hD'g : D' ∈ C.ground := union_ground C M hDg (singleton_ground C M hag)
    have hT'g : T' ∈ C.ground := union_ground C M hTg hrowGround
    have old_bits {b : ZFSet.{u}} (hb : b ∈ D) (i : ZFSet.{u}) :
        ZFSet.pair b i ∈ T' ↔ ZFSet.pair b i ∈ T := by
      change _ ∈ T ∪ row ↔ _
      rw [ZFSet.mem_union]
      refine ⟨fun h ↦ ?_, .inl⟩
      rcases h with h | h
      · exact h
      · have he := ZFSet.mem_sep.mp h
        have hba := ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp he.1).1
        exact (hMissing (hba ▸ hb)).elim
    have new_bits (i : ZFSet.{u}) (hi : i ∈ R.keys) :
        ZFSet.pair a i ∈ T' ↔ R.bit a T i := by
      change _ ∈ T ∪ row ↔ _
      rw [ZFSet.mem_union, hrow i hi]
      refine ⟨fun h ↦ ?_, .inr⟩
      rcases h with h | h
      · exact (hMissing (ZFSet.pair_mem_prod.mp (hGood.bounded h)).1).elim
      · exact h
    have newGood : Good R D' T' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro b hb
        rcases ZFSet.mem_union.mp hb with hb | hb
        · exact hGood.domain hb
        · exact (ZFSet.mem_singleton.mp hb).symm ▸ ha
      · intro z hz
        rcases ZFSet.mem_union.mp hz with hz | hz
        · obtain ⟨b,hb,i,hi,rfl⟩ := ZFSet.mem_prod.mp (hGood.bounded hz)
          exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_union.mpr (.inl hb),hi⟩
        · obtain ⟨b,hb,i,hi,rfl⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp hz).1
          exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_union.mpr (.inr hb),hi⟩
      · intro b hb c hc hcb
        rcases ZFSet.mem_union.mp hb with hb | hb
        · exact ZFSet.mem_union.mpr (.inl (hGood.down b hb c hc hcb))
        · replace hb := ZFSet.mem_singleton.mp hb
          subst b
          exact ZFSet.mem_union.mpr (.inl (ih c hcb hc))
      · intro b hb i hi
        rcases ZFSet.mem_union.mp hb with hb | hb
        · exact (old_bits hb i).trans ((hGood.exactBit b hb i hi).trans
            (R.localRule b (hGood.domain hb) i hi T T'
              (fun c hc hcb j _ ↦ (old_bits (hGood.down b hb c hc hcb) j).symm)))
        · replace hb := ZFSet.mem_singleton.mp hb
          subst b
          exact (new_bits i hi).trans (R.localRule a ha i hi T T'
            (fun c hc hca j _ ↦ (old_bits (ih c hca hc) j).symm))
    exact hMissing (hD_iff.mpr
      ⟨D',T',hA_iff.mpr ⟨hD'g,hT'g,newGood⟩,ZFSet.mem_union.mpr (.inr (ZFSet.mem_singleton.mpr rfl))⟩)
  have he : D = R.nodes := ZFSet.ext fun a ↦ ⟨fun h ↦ hGood.domain h, hAll a⟩
  exact ⟨T, hTg, he ▸ hGood⟩

#print axioms good_agree
#print axioms total_ground_table

end KYGroundModel.GroundTables
