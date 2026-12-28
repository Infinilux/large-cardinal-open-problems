import KYPortableSourceEastonSize
import KYOriginalExactSystem

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS InternalZF
open InternalSeed (FunctionCode)
open KYGroundModel.UltrapowerSentence (boundedAll)
open KYGroundModel.PortableMeasure (NamedChoice CompleteMeasure)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1650000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def NineBox (p β : A) : Prop := R p (finitePower R M 9 β)
private def nineBoxAt {n} (p β : Fin n) : Formula n :=
  .ex ((finitePowerAt 9 β.succ 0).and (.mem p.succ 0))

private theorem realize_nineBoxAt {n} (p β : Fin n) (ρ : Fin n → A) :
    realize R (nineBoxAt p β) ρ ↔ NineBox R M (ρ p) (ρ β) := by
  simp only [nineBoxAt,realize,realize_finitePowerAt R M,NineBox]
  constructor
  · rintro ⟨x,e,h⟩
    change x=finitePower R M 9 (ρ β) at e
    exact e ▸ h
  · intro h
    exact ⟨_,rfl,h⟩

def FirstNineBox (p β : A) : Prop :=
  NineBox R M p β ∧ ∀ γ, R γ β → ¬ NineBox R M p γ

private def firstNineBoxAt {n} (p β : Fin n) : Formula n :=
  (nineBoxAt p β).and (boundedAll β (.not (nineBoxAt p.succ 0)))

private theorem realize_firstNineBoxAt {n} (p β : Fin n) (ρ : Fin n → A) :
    realize R (firstNineBoxAt p β) ρ ↔ FirstNineBox R M (ρ p) (ρ β) := by
  simp only [firstNineBoxAt,realize,realize_model_boundedAll R,realize_nineBoxAt R M,FirstNineBox]
  rfl

theorem exists_first_nine_box {p K : A} (hK : CodedOrdinal R K)
    (hP : ∃ β, R β K ∧ NineBox R M p β) :
    ∃ β, R β K ∧ FirstNineBox R M p β := by
  let ψ : Def R (NineBox R M p) := ⟨1,nineBoxAt 1 0,![p],fun β =>
    realize_nineBoxAt R M 1 0 _⟩
  let B := sep R M K ψ
  have hB := mem_sep R M K ψ
  obtain ⟨β,hβ,hm⟩ := (Axioms.realize_axFoundation R).1 (M _ .foundation) B
    (hP.imp (fun β e => (hB β).2 e))
  obtain ⟨hβK,hT⟩ := (hB β).1 hβ
  exact ⟨β,hβK,hT,fun γ hγ hγT =>
    hm γ hγ ((hB γ).2 ⟨hK.1 γ β hγ hβK,hγT⟩)⟩

private def nineNineBoxEncodeAt {n} (K G Sq p k : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex
    ((Formula.mem 3 K.succ.succ.succ.succ).and
      ((firstNineBoxAt p.succ.succ.succ.succ 3).and
        ((pairMemAt G.succ.succ.succ.succ 3 2).and
          ((pairMemAt 2 p.succ.succ.succ.succ 1).and
            ((pairAt 0 3 1).and (pairMemAt Sq.succ.succ.succ.succ 0 k.succ.succ.succ.succ)))))))))

def NineBoxEncode (K G Sq p k : A) : Prop :=
  ∃ β I t, R β K ∧ FirstNineBox R M p β ∧ ordEdge R M G β I ∧ ordEdge R M I p t ∧
    ordEdge R M Sq (pair R M β t) k

private theorem realize_nineNineBoxEncodeAt {n} (K G Sq p k : Fin n) (ρ : Fin n → A) :
    realize R (nineNineBoxEncodeAt K G Sq p k) ρ ↔ NineBoxEncode R M (ρ K) (ρ G) (ρ Sq) (ρ p) (ρ k) := by
  simp only [nineNineBoxEncodeAt,realize,NineBoxEncode,ordEdge,realize_firstNineBoxAt R M,
    realize_pairMemAt_any R M,realize_pairAt_any R M]
  constructor
  · rintro ⟨β,I,t,c,hβ,hB,hG,hI,he,hSq⟩
    exact ⟨β,I,t,hβ,hB,hG,hI,he ▸ hSq⟩
  · rintro ⟨β,I,t,hβ,hB,hG,hI,hSq⟩
    exact ⟨β,I,t,_,hβ,hB,hG,hI,rfl,hSq⟩

theorem nineBox_family_small {K Q Sq : A} (AC : NamedChoice R M)
    (hK : CodedOrdinal R K) (hStrong : CodedStrongLimit R M K)
    (hSq : CodedInjection R M (product R M K K) K Sq)
    (hQ : ∀ p, R p Q → ∃ β, R β K ∧ NineBox R M p β) :
    ∃ E, CodedInjection R M Q K E := by
  obtain ⟨B,G,hG,hRead⟩ := exists_old_box_code_table R M AC hK hStrong
  let φ : Formula 4 := .ex (.ex ((pairAt 2 1 0).and (nineNineBoxEncodeAt 3 4 5 1 0)))
  have hφ : Def R (fun x => ∃ p k, x=pair R M p k ∧ NineBoxEncode R M K G Sq p k) := by
    refine ⟨3,φ,![K,G,Sq],fun x => ?_⟩
    simp only [φ,realize,realize_pairAt_any R M,realize_nineNineBoxEncodeAt R M]
    rfl
  obtain ⟨E,hE,hEnt⟩ := owned_graph_trace R M Q K _ hφ
  refine ⟨E,CodedInjection.of_trace R M hE hEnt ?_ ?_ ?_⟩
  · intro p hp
    obtain ⟨β,hβ,hFirst⟩ := exists_first_nine_box R M hK (hQ p hp)
    obtain ⟨I,_,eG⟩ := hG.total β hβ
    have hInj := hRead β I eG
    have hP := hFirst.1
    obtain ⟨t,ht,eI⟩ := hInj.total p hP
    obtain ⟨k,hk,eSq⟩ := hSq.total _ ((pair_mem_product R M K K β t).2 ⟨hβ,ht⟩)
    exact ⟨k,hk,β,I,t,hβ,hFirst,eG,eI,eSq⟩
  · rintro p k l _ _ _ ⟨β,I,t,hβ,hB,eG,eI,eSq⟩ ⟨γ,J,s,hγ,hB',eG',eI',eSq'⟩
    have e : β=γ := by
      rcases hK.2 β γ hβ hγ with e | e | e
      · exact e
      · exact (hB'.2 β e hB.1).elim
      · exact (hB.2 γ e hB'.1).elim
    subst γ
    have e' := hG.single _ _ _ eG eG'
    subst J
    have et := (hRead β I eG).single _ _ _ eI eI'
    exact hSq.single _ _ _ eSq (et.symm ▸ eSq')
  · rintro p q k _ _ _ ⟨β,I,t,hβ,hB,eG,eI,eSq⟩ ⟨γ,J,s,hγ,hB',eG',eI',eSq'⟩
    obtain ⟨eβ,et⟩ := pair_inj R M (hSq.one _ _ _ eSq eSq')
    subst γ
    subst s
    have e' := hG.single _ _ _ eG eG'
    subst J
    exact (hRead β I eG).one _ _ _ eI eI'


#print axioms nineBox_family_small
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.PortableMeasure (NamedChoice)
open scoped Classical
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem support_indices_small {K D Keys I Sq : A}
    (AC : NamedChoice R M) (hK : CodedOrdinal R K) (ne : ∃ b, R b K)
    (suc : ∀ b, R b K → R (InternalOmega.succ R M b) K)
    (hStrong : CodedStrongLimit R M K)
    (hSq : CodedInjection R M (product R M K K) K Sq)
    (stages : sub R D K) (hKeys : RowKeyPool R M D Keys)
    (hI : ∀ e, R e I → FiniteSupport R M Keys e) :
    ∃ G, CodedInjection R M I K G := by
  apply nineBox_family_small R M AC hK hStrong hSq
  intro e he
  have oldKey (p : A) (hp : R p Keys) : ∃ a i, p=pair R M a i ∧ R a K := by
    obtain ⟨a,i,ha,_,rfl⟩ := (hKeys p).1 hp
    exact ⟨a,i,rfl,stages a ha⟩
  obtain ⟨b,hb,hE⟩ := finite_support_bounded R M hK ne oldKey (hI e he)
  let β := InternalOmega.succ R M b
  have hβ : R β K := suc b hb
  have ob := CodedOrdinal.member R M hK hβ
  refine ⟨β,hβ,(mem_power R M _ e).2 (fun p hp => ?_)⟩
  obtain ⟨a,i,eq,hab⟩ := hE p hp
  obtain ⟨a',i',_,hia,e'⟩ := (hKeys p).1 ((hI e he).1 p hp)
  obtain ⟨ea,ei⟩ := pair_inj R M (eq.symm.trans e')
  subst p a' i'
  have ha : R a β := (InternalOmega.mem_succ R M b a).2 hab
  have hi : R i β := ob.1 i a hia ha
  exact pair_mem_doublePower R M (atom_mem_finitePower R M 6 ob.1 ha)
    (atom_mem_finitePower R M 6 ob.1 hi)

#print axioms support_indices_small
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
