import KYSyntacticMostowskiPartial

/-! Collection of compatible owned partial collapse graphs and their
literal union inside the same (possibly ill-founded) model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1250000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def mostowskiWitnessF : Formula 4 :=
  .ex ((Formula.mem 2 0).and (partialMostowskiAt 3 4 0 1))

theorem realize_mostowskiWitnessF (D rel x F : A) :
    realize R mostowskiWitnessF (extend F (extend x ![D,rel])) ↔
      ∃ S, R x S ∧ PartialMostowski R M D rel S F := by
  simp only [mostowskiWitnessF,realize,realize_partialMostowskiAt R M]
  rfl

theorem owned_partialMostowski_union {D rel B : A}
    (hw : SetWF R D (ordEdge R M rel))
    (hB : ∀ F, R F B → ∃ S, PartialMostowski R M D rel S F) :
    ∃ S, PartialMostowski R M D rel S (sUnion R M B) ∧
      ∀ x, R x S ↔ R x D ∧ ∃ v, ordEdge R M (sUnion R M B) x v := by
  let U := sUnion R M B
  have read (x v : A) : ordEdge R M U x v ↔ ∃ F, R F B ∧ ordEdge R M F x v :=
    mem_sUnion R M _ _
  let φ : Formula 2 := .ex (pairMemAt 2 1 0)
  have hφ : Def R (fun x => ∃ v, ordEdge R M U x v) :=
    ⟨1,φ,![U],by intro x; simp only [φ,ordEdge,realize,realize_pairMemAt_any R M]; rfl⟩
  obtain ⟨S,hS⟩ := sepExists R M D hφ
  refine ⟨S,⟨fun x hx => ((hS x).1 hx).1,?_,fun x hx => ((hS x).1 hx).2,?_,?_,?_⟩,hS⟩
  · intro x y hx hy he
    obtain ⟨_,v,hv⟩ := (hS x).1 hx
    obtain ⟨F,hFB,hFv⟩ := (read x v).1 hv
    obtain ⟨SF,hF⟩ := hB F hFB
    have hyF := hF.closed x y (hF.source_mem R M hFv) hy he
    obtain ⟨w,hwF⟩ := hF.total y hyF
    exact (hS y).2 ⟨hy,w,(read y w).2 ⟨F,hFB,hwF⟩⟩
  · intro p hp
    obtain ⟨F,hFB,hFp⟩ := (mem_sUnion R M B p).1 hp
    obtain ⟨SF,hF⟩ := hB F hFB
    obtain ⟨x,v,hx,rfl⟩ := hF.entries p hFp
    exact ⟨x,v,(hS x).2 ⟨hF.subDom x hx,v,hp⟩,rfl⟩
  · intro x u v hu hv
    obtain ⟨F,hFB,huF⟩ := (read x u).1 hu
    obtain ⟨G,hGB,hvG⟩ := (read x v).1 hv
    obtain ⟨SF,hF⟩ := hB F hFB
    obtain ⟨SG,hG⟩ := hB G hGB
    exact partialMostowski_agree R M hw hF hG x (hF.subDom x (hF.source_mem R M huF)) u v huF hvG
  · intro x v hv b
    obtain ⟨F,hFB,hFv⟩ := (read x v).1 hv
    obtain ⟨SF,hF⟩ := hB F hFB
    rw [hF.recursion x v hFv b]
    constructor
    · rintro ⟨y,hy,hrel,hyb⟩
      exact ⟨y,hy,hrel,(read y b).2 ⟨F,hFB,hyb⟩⟩
    · rintro ⟨y,hy,hrel,hyb⟩
      obtain ⟨G,hGB,hybG⟩ := (read y b).1 hyb
      obtain ⟨SG,hG⟩ := hB G hGB
      have hyF := hF.closed x y (hF.source_mem R M hFv) hy hrel
      obtain ⟨c,hycF⟩ := hF.total y hyF
      have e := partialMostowski_agree R M hw hF hG y hy c b hycF hybG
      exact ⟨y,hy,hrel,e ▸ hycF⟩

theorem collect_partialMostowski_cover {D rel a : A}
    (hw : SetWF R D (ordEdge R M rel))
    (hLocal : ∀ x, R x a → ∃ F S, R x S ∧ PartialMostowski R M D rel S F) :
    ∃ S F, PartialMostowski R M D rel S F ∧ sub R a S := by
  obtain ⟨B,hB⟩ := internal_ZF_formula_collection R M mostowskiWitnessF ![D,rel] a
  let φ : Formula 3 := .ex (partialMostowskiAt 2 3 0 1)
  have hφ : Def R (fun F => ∃ S, PartialMostowski R M D rel S F) :=
    ⟨2,φ,![D,rel],by
      intro F
      simp only [φ,realize,realize_partialMostowskiAt R M]
      rfl⟩
  obtain ⟨C,hC⟩ := sepExists R M B hφ
  obtain ⟨S,hs,hS⟩ := owned_partialMostowski_union R M hw
    (fun F hF => ((hC F).1 hF).2)
  refine ⟨S,sUnion R M C,hs,fun x hx => ?_⟩
  have hWitness : ∃ F, realize R mostowskiWitnessF (extend F (extend x ![D,rel])) := by
    obtain ⟨F,S,hx',hF⟩ := hLocal x hx
    exact ⟨F,(realize_mostowskiWitnessF R M D rel x F).2 ⟨S,hx',hF⟩⟩
  obtain ⟨F,hFB,hW⟩ := hB x hx hWitness
  obtain ⟨T,hxT,hF⟩ := (realize_mostowskiWitnessF R M D rel x F).1 hW
  have hFC := (hC F).2 ⟨hFB,T,hF⟩
  obtain ⟨v,he⟩ := hF.total x hxT
  exact (hS x).2 ⟨hF.subDom x hxT,v,(mem_sUnion R M _ _).2 ⟨F,hFC,he⟩⟩

#print axioms owned_partialMostowski_union
#print axioms collect_partialMostowski_cover
end KaragilaYuan.SyntacticForcingModel.InternalZF
