
import KYGroundPartialImages
import KYGroundCheckNames
import KYCanonicalGraphs

/-! An indexed graph-name constructor for a bounded ordinary ground
formula. The ground builds the explicit Kuratowski check-index/name
pairs, then uses its actual Replacement schema. -/
namespace KYGroundModel.GroundOrbit
open KYForcingNames GroundDischarge GroundCheck GroundHS
open KYFinalRank (indexName indexEntries)
open UniformSupportChoice.ActualNameBridge KaragilaYuan.InternalLos
open scoped Classical
universe u
variable {P : Type u}

private def pairEmitRename (n : ℕ) : Fin (n+2) → Fin (n+4) :=
  Fin.cases 0 (fun j => j.succ.succ.succ)

private theorem pairEmitRename_env {X : Type u} (n : ℕ) (x y z i : X) (ρ : Fin n → X) :
    extend x (extend y (extend z (extend i ρ))) ∘ pairEmitRename n =
      extend x (extend i ρ) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

private def checkEmitRename {n : ℕ} (q : Fin n) : Fin 3 → Fin (n+4) :=
  ![1,3,q.succ.succ.succ.succ]

private theorem checkEmitRename_env {X : Type u} {n : ℕ} (q : Fin n) (x y z i : X) (ρ : Fin n → X) :
    extend x (extend y (extend z (extend i ρ))) ∘ checkEmitRename q =
      extend y (extend i (extend (ρ q) Fin.elim0)) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro j; exact Fin.elim0 j

def pairedEntryOutput {n : ℕ} (q : Fin n) (φ : Formula (n+2)) : Formula (n+2) :=
  .ex (.ex (.and (relabel (pairEmitRename n) φ)
    (.and (relabel (checkEmitRename q) checkCodeFormula)
      (entryAt 2 q.succ.succ.succ.succ 1 0))))

theorem realize_pairedEntryOutput (C : CodedGround P) (M : GroundModelZF C)
    {n : ℕ} (q : Fin n) (φ : Formula (n+2)) (ρ : Fin n → GroundType C)
    (i t : GroundType C) :
    realize GroundMem (pairedEntryOutput q φ) (extend t (extend i ρ)) ↔
      ∃ a : GroundType C, realize GroundMem φ (extend a (extend i ρ)) ∧
        t.val=sequenceEntry (ρ q).val (checkCode (ρ q).val i.val) a.val := by
  simp only [pairedEntryOutput,realize,realize_relabel,pairEmitRename_env,checkEmitRename_env,
    realize_entryAt C M]
  constructor
  · rintro ⟨j,a,hrow,hcheck,he⟩
    have hj := (realize_checkCodeFormula C M (ρ q) i j).mp hcheck
    change t.val=sequenceEntry (ρ q).val j.val a.val at he
    exact ⟨a,hrow,by rwa [hj] at he⟩
  · rintro ⟨a,hrow,he⟩
    let j : GroundType C := ⟨_,checkCode_ground C M (ρ q) i⟩
    exact ⟨j,a,hrow,(realize_checkCodeFormula C M (ρ q) i j).mpr rfl,he⟩

theorem pairedImage_exists (C : CodedGround P) (M : GroundModelZF C)
    {n : ℕ} (q : Fin n) (φ : Formula (n+2)) (ρ : Fin n → GroundType C) (B : GroundType C)
    (unique : ∀ x : GroundType C, x.val∈B.val → ∀ a b : GroundType C,
      realize GroundMem φ (extend a (extend x ρ)) →
      realize GroundMem φ (extend b (extend x ρ)) → a=b) :
    ∃ T : GroundType C,
      realize GroundMem (imageOutput (pairedEntryOutput q φ)) (extend T (extend B ρ)) := by
  apply imageOutput_exists C M
  intro i hi y z hy hz
  obtain ⟨a,ha,hy⟩ := (realize_pairedEntryOutput C M q φ ρ i y).mp hy
  obtain ⟨b,hb,hz⟩ := (realize_pairedEntryOutput C M q φ ρ i z).mp hz
  exact Subtype.ext (hy.trans ((unique i hi a b ha hb).symm ▸ hz.symm))

theorem pairedImage_decodes (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (top : P) {n : ℕ} (q : Fin n) (φ : Formula (n+2)) (ρ : Fin n → GroundType C)
    (hq : (ρ q).val=C.condCode top)
    (B T : GroundType C)
    (hT : realize GroundMem (imageOutput (pairedEntryOutput q φ)) (extend T (extend B ρ)))
    {J : Type u} (idx : J → ZFSet.{u}) (val : J → Name P)
    (idx_exact : ∀ z : ZFSet.{u}, z∈B.val ↔ ∃ j, z=idx j)
    (total : ∀ i : GroundType C, i.val∈B.val → ∃ a, realize GroundMem φ (extend a (extend i ρ)))
    (child : ∀ (j : J) (i a : GroundType C), i.val=idx j →
      realize GroundMem φ (extend a (extend i ρ)) → C.decode a.val=some (val j)) :
    C.decode T.val=some (indexName top idx val) := by
  have hparts (t : GroundType C) := ((realize_imageOutput C (pairedEntryOutput q φ) ρ B T).mp hT t).trans
    (exists_congr fun i => Iff.rfl.and (realize_pairedEntryOutput C M q φ ρ i t))
  have raw (t : GroundType C) (ht : t.val∈T.val) :
      ∃ (j : J) (b : ZFSet.{u}), t.val=ZFSet.pair (C.condCode top) b ∧
        C.decode b=some (kpairName top (Name.check top (idx j)) (val j)) := by
    obtain ⟨i,hi,a,ha,he⟩ := (hparts t).mp ht
    obtain ⟨j,hj⟩ := (idx_exact _).mp hi
    have hc := checkCode_ground C M (ρ q) i
    have hdc : C.decode (checkCode (ρ q).val i.val)=some (Name.check top i.val) := by
      rw [hq]
      exact checkCode_decodes C M D top i
    exact ⟨j,_,by rw [he,hq]; rfl,decode_kpairRoot C M D top hc a.property
      (hj ▸ (hq ▸ hdc)) (child j i a hj ha)⟩
  apply decode_literal_root C D T.property
  · intro t ht
    obtain ⟨j,b,he,hb⟩ := raw ⟨t,C.transitive ht T.property⟩ ht
    exact ⟨top,b,_,he,hb⟩
  · intro p x
    rw [indexName,Name.entries_ofEntries,indexEntries]
    constructor
    · rintro ⟨j,he⟩
      have hp : top=p := congrArg Prod.fst he
      have hx : kpairName top (Name.check top (idx j)) (val j)=x := congrArg Prod.snd he
      have hi := (idx_exact _).mpr ⟨j,rfl⟩
      let i : GroundType C := ⟨idx j,C.transitive hi B.property⟩
      obtain ⟨a,ha⟩ := total i hi
      let v : GroundType C := ⟨_,checkCode_ground C M (ρ q) i⟩
      let t : GroundType C := ⟨_,rawPair_ground C M (ρ q).property
        (kpairRoot_ground C M (ρ q).property v.property a.property)⟩
      have ht := (hparts t).mpr ⟨i,hi,a,ha,rfl⟩
      change sequenceEntry (ρ q).val v.val a.val∈T.val at ht
      have hdc : C.decode v.val=some (Name.check top (idx j)) := by
        change C.decode (checkCode (ρ q).val i.val)=_
        rw [hq]
        exact checkCode_decodes C M D top i
      refine ⟨kpairRootCode (C.condCode top) v.val a.val,?_,hx ▸
        decode_kpairRoot C M D top v.property a.property hdc (child j i a rfl ha)⟩
      rw [hq,sequenceEntry] at ht
      exact hp ▸ ht
    · rintro ⟨b,hb,hdec⟩
      obtain ⟨j,b',he,hb'⟩ := raw ⟨_,C.transitive hb T.property⟩ hb
      change ZFSet.pair (C.condCode p) b=ZFSet.pair (C.condCode top) b' at he
      obtain ⟨hp,hb⟩ := ZFSet.pair_injective he
      exact ⟨j,Prod.ext (D.conditionInjective hp).symm (Option.some.inj (hb'.symm.trans (hb ▸ hdec)))⟩

#print axioms KYGroundModel.GroundOrbit.pairedImage_decodes
end KYGroundModel.GroundOrbit

