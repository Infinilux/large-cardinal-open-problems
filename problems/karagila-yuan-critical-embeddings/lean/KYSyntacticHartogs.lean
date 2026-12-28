import KYSyntacticHartogsCode

/-! Hartogs for an arbitrary membership model of ZF. One Power Set
box and one genuine finite Replacement instance collect all ordinal
order types of subsets of the old index. No external well-foundedness
or guessed cardinal object is needed. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open PriorEastonStages (succCardAt)
open CriticalSentenceParts (ordinalAt)
open CriticalClosedBound (hartogsAt injectsAt)
open UltrapowerSentence (boundedAll)
open KYGroundModel.PortableMeasure (replace_range)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1600000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def WellOrderCode (K p : A) : Prop :=
  ∃ d rel, p=pair R M d rel ∧ sub R d K ∧ sub R rel (product R M K K) ∧
    SetWF R d (ordEdge R M rel) ∧ OrderLinear R M d rel

theorem exists_wellOrderCode_pool (K : A) : ∃ C, ∀ p, R p C ↔ WellOrderCode R M K p := by
  let A₀ := power R M K
  let B₀ := power R M (product R M K K)
  let φ : Formula 1 := .ex (.ex ((pairAt 2 1 0).and
    ((setOrderWFAt 1 0).and (orderLinearAt 1 0))))
  have hφ : Def R (fun p => ∃ d rel, p=pair R M d rel ∧
      SetWF R d (ordEdge R M rel) ∧ OrderLinear R M d rel) :=
    ⟨0,φ,Fin.elim0,by
      intro p
      simp only [φ,realize,realize_pairAt_any R M,realize_setOrderWFAt R M,
        realize_orderLinearAt R M]
      rfl⟩
  obtain ⟨C,hC⟩ := sepExists R M (product R M A₀ B₀) hφ
  refine ⟨C,fun p => (hC p).trans ⟨?_,?_⟩⟩
  · rintro ⟨hp,d,rel,e,hw,hl⟩
    have hMem : R (pair R M d rel) (product R M A₀ B₀) := e ▸ hp
    obtain ⟨hd,hr⟩ := (pair_mem_product R M _ _ _ _).1 hMem
    exact ⟨d,rel,e,(mem_power R M _ _).1 hd,(mem_power R M _ _).1 hr,hw,hl⟩
  · rintro ⟨d,rel,rfl,hd,hr,hw,hl⟩
    exact ⟨(pair_mem_product R M _ _ _ _).2 ⟨(mem_power R M _ _).2 hd,
      (mem_power R M _ _).2 hr⟩,d,rel,rfl,hw,hl⟩

def TypeOfWellOrderCode (p β : A) : Prop :=
  ∃ d rel F, p=pair R M d rel ∧ InternalOrderIso R M d rel β F

def typeOfWellOrderCodeF : Formula 2 :=
  .ex (.ex (.ex ((pairAt 4 2 1).and (internalIsoAt 2 1 3 0))))

theorem realize_typeOfWellOrderCodeF (p β : A) :
    realize R typeOfWellOrderCodeF (extend β (extend p Fin.elim0)) ↔
      TypeOfWellOrderCode R M p β := by
  simp only [typeOfWellOrderCodeF,TypeOfWellOrderCode,realize,realize_pairAt_any R M,
    realize_internalIsoAt R M]
  rfl

theorem collect_coded_ordinalTypes (K : A) :
    ∃ H, ∀ β, R β H ↔ CodedOrdinal R β ∧ ∃ F, CodedInjection R M β K F := by
  obtain ⟨C,hC⟩ := exists_wellOrderCode_pool R M K
  obtain ⟨H,hH⟩ := replace_range R M C typeOfWellOrderCodeF Fin.elim0 (by
    intro p hp
    obtain ⟨d,rel,e,_,_,hw,hl⟩ := (hC p).1 hp
    obtain ⟨β,F,hF⟩ := internal_orderType_exists R M hw hl
    refine ⟨β,(realize_typeOfWellOrderCodeF R M p β).2 ⟨d,rel,F,e,hF⟩,?_⟩
    intro b hb
    obtain ⟨d',rel',G,e',hG⟩ := (realize_typeOfWellOrderCodeF R M p b).1 hb
    obtain ⟨rfl,rfl⟩ := pair_inj R M (e.symm.trans e')
    exact internal_iso_target_unique R M hw hG hF)
  have hType (β : A) : R β H ↔ ∃ p, R p C ∧ TypeOfWellOrderCode R M p β :=
    (hH β).trans (exists_congr fun p => Iff.rfl.and (realize_typeOfWellOrderCodeF R M p β))
  refine ⟨H,fun β => (hType β).trans ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,d,rel,F,e,hF⟩
    obtain ⟨d',rel',e',hSub,_,_,hLin⟩ := (hC p).1 hp
    obtain ⟨rfl,rfl⟩ := pair_inj R M (e.symm.trans e')
    have hBij : CodedBijection R M d β F := by
      refine ⟨⟨hF.total,hF.entries,hF.single,fun x y v hx hy => ?_⟩,hF.onto⟩
      obtain ⟨hx',_⟩ := InternalOrderIso.edge_read R M hF hx
      obtain ⟨hy',_⟩ := InternalOrderIso.edge_read R M hF hy
      rcases hLin x y hx' hy' with e|e|e
      · exact e
      · exact (InternalOmega.not_self R M v ((hF.order x y v v hx hy).2 e)).elim
      · exact (InternalOmega.not_self R M v ((hF.order y x v v hy hx).2 e)).elim
    obtain ⟨G,hG⟩ := coded_inverse_bijection R M hBij
    exact ⟨⟨hF.target_transitive,internal_orderType_target_linear R M hLin hF⟩,
      G,hG.toCodedInjection.sub_codomain R M hSub⟩
  · rintro ⟨hβ,F,hF⟩
    obtain ⟨d,rel,G,hSub,hBound,hw,hl,hG⟩ := coded_injection_realizes_ordinalType R M hβ hF
    have hR : sub R rel (product R M K K) := by
      intro p hp
      obtain ⟨x,y,hx,hy,rfl⟩ := (mem_product R M _ _ _).1 (hBound p hp)
      exact (pair_mem_product R M _ _ _ _).2 ⟨hSub x hx,hSub y hy⟩
    exact ⟨_,(hC _).2 ⟨d,rel,rfl,hSub,hR,hw,hl⟩,d,rel,G,rfl,hG⟩

theorem exists_coded_hartogs (K : A) :
    ∃ H, CodedOrdinal R H ∧ (¬ ∃ F, CodedInjection R M H K F) ∧
      ∀ β, R β H ↔ CodedOrdinal R β ∧ ∃ F, CodedInjection R M β K F := by
  obtain ⟨H,hH⟩ := collect_coded_ordinalTypes R M K
  have hOrd : CodedOrdinal R H := by
    constructor
    · intro x y hxy hy
      obtain ⟨hyOrd,F,hF⟩ := (hH y).1 hy
      obtain ⟨I,hI⟩ := coded_inclusion R M (fun z hz => hyOrd.1 z x hz hxy)
      exact (hH x).2 ⟨CodedOrdinal.member R M hyOrd hxy,coded_compose R M hI hF⟩
    · intro x y hx hy
      have hxO := ((hH x).1 hx).1
      have hyO := ((hH y).1 hy).1
      rcases CodedOrdinal.sub_or_sub R M hxO hyO with hs|hs
      · exact (CodedOrdinal.eq_or_mem_of_sub R M hxO hyO hs).elim Or.inl
          (fun h => Or.inr (Or.inl h))
      · exact (CodedOrdinal.eq_or_mem_of_sub R M hyO hxO hs).elim (fun e => Or.inl e.symm)
          (fun h => Or.inr (Or.inr h))
  exact ⟨H,hOrd,fun h => InternalOmega.not_self R M H ((hH H).2 ⟨hOrd,h⟩),hH⟩

theorem exists_coded_successor_cardinal {K : A} (hK : CodedOrdinal R K) :
    ∃ bound θ, CodedSuccessorCard R M bound K θ := by
  obtain ⟨θ,hOrd,hNo,hθ⟩ := exists_coded_hartogs R M K
  have hKθ : R K θ := (hθ K).2 ⟨hK,coded_inclusion R M (fun _ h => h)⟩
  have hCard : CodedInitial R M θ := by
    refine ⟨hOrd,fun b hb => ?_⟩
    rintro ⟨F,hF⟩
    obtain ⟨I,hI⟩ := ((hθ b).1 hb).2
    obtain ⟨G,hG⟩ := coded_inverse_bijection R M hF
    exact hNo (coded_compose R M hG.toCodedInjection hI)
  refine ⟨InternalOmega.succ R M θ,θ,(InternalOmega.mem_succ R M _ _).2 (Or.inl rfl),hCard,hKθ,?_⟩
  rintro b hb ⟨hInitial,hKb⟩
  exact CodedInitial.no_injection_to_member R M hInitial hKb ((hθ b).1 hb).2

include M in
theorem exists_hartogs_formula_internal (K : A) :
    ∃ H, realize R (hartogsAt 0 1) ![K,H] := by
  obtain ⟨H,hOrd,hNo,hH⟩ := exists_coded_hartogs R M K
  refine ⟨H,?_⟩
  simp only [hartogsAt,realize_model_boundedAll R,realize,realize_ordinalAt_internal R M,
    realize_injectsAt_internal R M]
  exact ⟨hOrd,hNo,fun b hb => ((hH b).1 hb).2⟩

include M in
theorem exists_succCard_formula_internal (K : A)
    (hK : realize R (ordinalAt (n:=1) 0) ![K]) :
    ∃ bound θ, realize R (succCardAt 0 1 2) ![bound,K,θ] := by
  have hOrd := (realize_ordinalAt_internal R M (n:=1) 0 ![K]).1 hK
  obtain ⟨bound,θ,hθ⟩ := exists_coded_successor_cardinal R M hOrd
  exact ⟨bound,θ,(realize_succCardAt_internal R M 0 1 2 ![bound,K,θ]).2 hθ⟩

#print axioms collect_coded_ordinalTypes
#print axioms exists_hartogs_formula_internal
#print axioms exists_coded_successor_cardinal
#print axioms exists_succCard_formula_internal
end KaragilaYuan.SyntacticForcingModel.InternalZF
