import KYSyntacticPreparedEndpoint
import KYCor26CountableFamily
import KYCor26OrdinalProduct
import KYOriginal33BucketFinite

/-! An internally infinite Dedekind-finite set refutes countable choice.
One chosen list of each finite length is enough: the union of their
ranges has an actual ordinal enumeration, and cannot be finite. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos InternalOmega KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.PortableMeasure (Graph)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "Ω" => omega R M

def ListValue (J F k x : A) : Prop :=
  ∃ i j u f, u=pair R M i j ∧ ordEdge R M J u k ∧
    ordEdge R M F i f ∧ ordEdge R M f j x

def listValueAt {n} (J F k x : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex ((pairAt 1 3 2).and
    ((pairMemAt J.succ.succ.succ.succ 1 k.succ.succ.succ.succ).and
      ((pairMemAt F.succ.succ.succ.succ 3 0).and
        (pairMemAt 0 2 x.succ.succ.succ.succ)))))))

theorem realize_listValueAt {n} (J F k x : Fin n) (ρ : Fin n → A) :
    realize R (listValueAt J F k x) ρ ↔ ListValue R M (ρ J) (ρ F) (ρ k) (ρ x) := by
  simp only [listValueAt,ListValue,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
  rfl

theorem selected_lists_yield_omega_injection {B F t : A}
    (hF : Graph R M F Ω t)
    (lists : ∀ n f, ordEdge R M F n f → CodedInjection R M n B f) :
    ∃ G, CodedInjection R M Ω B G := by
  by_contra noΩ
  let oΩ := NativeTarski.coded_omega R M
  obtain ⟨D,J,oD,hJ⟩ := ordinal_index_product R M oΩ oΩ
  let L := ListValue R M J F
  let d : Def R (fun p => ∃ k x, p=pair R M k x ∧ L k x) :=
    ⟨2,.ex (.ex ((pairAt 2 1 0).and (listValueAt 3 4 1 0))),![J,F],fun p => by
      simp only [realize,realize_pairAt_any R M,realize_listValueAt R M]; rfl⟩
  obtain ⟨H,hH,_⟩ := owned_graph_trace R M D B L d
  have single (k x y : A) (hx : ordEdge R M H k x) (hy : ordEdge R M H k y) : x=y := by
    obtain ⟨_,_,i,j,u,g,eq,hJx,hFx,hgx⟩ := (hH k x).1 hx
    obtain ⟨_,_,i',j',u',g',eq',hJy,hFy,hgy⟩ := (hH k y).1 hy
    have eu := hJ.toCodedInjection.one _ _ _ hJx hJy
    obtain ⟨ei,ej⟩ := pair_inj R M (eq.symm.trans (eu.trans eq'))
    subst i' j'
    have eg := hF.single _ _ _ hFx hFy
    subst g'
    exact (lists i g hFx).single _ _ _ hgx hgy
  let ψ : Def R (fun x => ∃ k, R k D ∧ ordEdge R M H k x) :=
    ⟨2,UltrapowerSentence.boundedEx 1 (pairMemAt 3 0 1),![D,H],fun x => by
      simp only [realize_model_boundedEx R,realize_pairMemAt_any R M]; rfl⟩
  let Y := sep R M B ψ
  have hY (x : A) : R x Y ↔ R x B ∧ ∃ k, R k D ∧ ordEdge R M H k x :=
    mem_sep R M B ψ x
  have noY : ¬∃ G, CodedInjection R M Ω Y G := by
    rintro ⟨G,hG⟩
    exact noΩ ⟨G,hG.sub_codomain R M (fun x hx => ((hY x).1 hx).1)⟩
  obtain ⟨n,hn,G,hG⟩ := ordinal_bucket_finite_of_no_omega R M oD single
    (fun x hx => ((hY x).1 hx).2) noY
  let m := succ R M n
  have hm : R m Ω := (omega_inductive R M).2 n hn
  obtain ⟨f,_,hf⟩ := hF.total m hm
  have hf' := lists m f hf
  have hit (i x : A) (hi : R i m) (hx : R x B) (he : ordEdge R M f i x) : R x Y := by
    have hωi : R i Ω := oΩ.1 _ _ hi hm
    obtain ⟨k,hk,hjk⟩ := hJ.toCodedInjection.total _
      ((pair_mem_product R M _ _ _ _).2 ⟨hm,hωi⟩)
    exact (hY x).2 ⟨hx,k,hk,(hH k x).2 ⟨hk,hx,m,i,_,f,rfl,hjk,hf,he⟩⟩
  have intoY : CodedInjection R M m Y f := by
    refine ⟨?_,?_,hf'.single,hf'.one⟩
    · intro i hi
      obtain ⟨x,hx,he⟩ := hf'.total i hi
      exact ⟨x,hit i x hi hx he,he⟩
    · intro p hp
      obtain ⟨i,x,hi,hx,e⟩ := hf'.entries p hp
      have he : ordEdge R M f i x := by
        change R (pair R M i x) f
        exact e ▸ hp
      exact ⟨i,x,hi,hit i x hi hx he,e⟩
  obtain ⟨Q,hQ⟩ := coded_inverse_bijection R M hG
  exact no_succ_injection_into_internal_nat R M n hn (coded_compose R M intoY hQ.toCodedInjection)

theorem infinite_dedekind_finite_refutes_countable_choice {B : A}
    (infinite : NoFiniteEnumeration R M B)
    (dedekindFinite : ¬∃ G, CodedInjection R M Ω B G) :
    ¬ ChoiceOn R M Ω := by
  intro ac
  obtain ⟨L,total,correct⟩ := finite_lists_relation R M infinite
  obtain ⟨t,F,hF,subF⟩ := ac L total
  exact dedekindFinite (selected_lists_yield_omega_injection R M hF
    (fun n g he => correct n g (subF _ he)))

theorem infinite_dedekind_finite_refutes_fullChoiceAt {B : A}
    (infinite : NoFiniteEnumeration R M B)
    (dedekindFinite : ¬∃ G, CodedInjection R M Ω B G) :
    ¬ realize R (fullChoiceAt (0 : Fin 1)) (fun _ => Ω) :=
  fun ac => infinite_dedekind_finite_refutes_countable_choice R M infinite dedekindFinite
    ((realize_fullChoiceAt R M 0 (fun _ => Ω)).1 ac)

def countableChoiceSentence : Formula 0 :=
  .ex ((CriticalSentenceParts.omegaAt 0).and (fullChoiceAt 0))

theorem realize_countableChoiceSentence :
    realize R countableChoiceSentence Fin.elim0 ↔ ChoiceOn R M Ω := by
  simp only [countableChoiceSentence,realize,realize_omegaAt_internal R M,
    realize_fullChoiceAt R M]
  exact ⟨fun ⟨a,ea,h⟩ => ea ▸ h,fun h => ⟨Ω,rfl,h⟩⟩

theorem infinite_dedekind_finite_refutes_AComega {B : A}
    (infinite : NoFiniteEnumeration R M B)
    (dedekindFinite : ¬∃ G, CodedInjection R M Ω B G) :
    ¬ realize R countableChoiceSentence Fin.elim0 :=
  fun ac => infinite_dedekind_finite_refutes_countable_choice R M infinite dedekindFinite
    ((realize_countableChoiceSentence R M).1 ac)

#print axioms infinite_dedekind_finite_refutes_AComega
#print axioms infinite_dedekind_finite_refutes_countable_choice
#print axioms infinite_dedekind_finite_refutes_fullChoiceAt
end KaragilaYuan.SyntacticForcingModel.InternalZF
