import KYSyntacticHartogs
import KYSyntacticRankedCollection

/-! Pull the order of an ordinal back to an entire equipotent model-owned
ordinal (not just to a subdomain). Materializes the actual well-order code
used in the bounded-collapse transfer. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF

open InternalLos KYGroundModel GroundHS GroundDischarge ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem coded_bij_below_hartogs {k θ b : A} (hk : CodedInitial R M k)
    (oθ : CodedOrdinal R θ)
    (small : ∀ x, R x θ → ∃ F, CodedInjection R M x k F)
    (hkb : R k b) (hbθ : R b θ) :
    ∃ F, CodedBijection R M k b F := by
  let ob := CodedOrdinal.member R M oθ hbθ
  obtain ⟨c,F,hcb,hC,hF⟩ := least_coded_initial_type R M ob
  have hCθ : R c θ := hcb.elim (fun h => h.symm ▸ hbθ) (fun h => oθ.1 _ _ h hbθ)
  rcases hC.1.compare R M hk.1 with eq|lt|gt
  · exact ⟨F,eq ▸ hF⟩
  · obtain ⟨G,hG⟩ := coded_inverse_bijection R M hF
    obtain ⟨J,hJ⟩ := coded_inclusion R M (fun x hx => ob.1 _ _ hx hkb)
    exact (CodedInitial.no_injection_to_member R M hk lt (coded_compose R M hJ hG.toCodedInjection)).elim
  · exact (CodedInitial.no_injection_to_member R M hC gt (small c hCθ)).elim

theorem owned_wellOrder_of_coded_bijection {k b g : A} (ob : CodedOrdinal R b)
    (hG : CodedBijection R M k b g) :
    ∃ r, sub R r (product R M k k) ∧
      SetWF R k (ordEdge R M r) ∧ OrderLinear R M k r ∧ InternalOrderIso R M k r b g := by
  let P (x y : A) := ∃ a b, ordEdge R M g x a ∧ ordEdge R M g y b ∧ R a b
  let φ : Formula 2 := .ex (.ex (.ex (.ex
    ((pairAt 4 3 2).and ((pairMemAt 5 3 1).and ((pairMemAt 5 2 0).and (.mem 1 0)))))))
  let D : Def R (fun p => ∃ x y, p=pair R M x y ∧ P x y) :=
    ⟨1,φ,![g],fun p => by
      simp only [φ,P,ordEdge,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
      constructor
      · rintro ⟨x,y,a,b,h,ha,hb,hab⟩
        exact ⟨x,y,h,a,b,ha,hb,hab⟩
      · rintro ⟨x,y,h,a,b,ha,hb,hab⟩
        exact ⟨x,y,a,b,h,ha,hb,hab⟩⟩
  obtain ⟨r,hRel,hEntries⟩ := owned_graph_trace R M k k P D
  have hRead (x y u v : A) (hx : ordEdge R M g x u) (hy : ordEdge R M g y v) :
      R u v ↔ ordEdge R M r x y := by
    constructor
    · intro h
      exact (hRel _ _).2 ⟨(hG.toCodedInjection.read R M hx).1,
        (hG.toCodedInjection.read R M hy).1,u,v,hx,hy,h⟩
    · intro h
      obtain ⟨_,_,u',v',hx',hy',h'⟩ := (hRel _ _).1 h
      exact (hG.single x u' u hx' hx) ▸ (hG.single y v' v hy' hy) ▸ h'
  have hLin : OrderLinear R M k r := by
    intro x y hx hy
    obtain ⟨u,hu,hxu⟩ := hG.total x hx
    obtain ⟨v,hv,hyv⟩ := hG.total y hy
    rcases ob.2 u v hu hv with e|e|e
    · exact .inl (hG.one x y v (e ▸ hxu) hyv)
    · exact .inr (.inl ((hRead _ _ _ _ hxu hyv).1 e))
    · exact .inr (.inr ((hRead _ _ _ _ hyv hxu).1 e))
  have hWF : SetWF R k (ordEdge R M r) := by
    intro T hT hNe
    let ψ : Def R (fun y => ∃ x, R x T ∧ ordEdge R M g x y) :=
      ⟨2,.ex ((Formula.mem 0 2).and (pairMemAt 3 0 1)),![T,g],fun y => by
        simp only [ordEdge,realize,realize_pairMemAt_any R M]; rfl⟩
    let B := sep R M b ψ
    have read (y : A) : R y B ↔ R y b ∧ ∃ x, R x T ∧ ordEdge R M g x y := mem_sep R M b ψ y
    obtain ⟨x,hx⟩ := hNe
    obtain ⟨y,hy,hxy⟩ := hG.total x (hT x hx)
    obtain ⟨v,hv,hMin⟩ := membership_setWF R M b B (fun v hv => ((read v).1 hv).1)
      ⟨y,(read y).2 ⟨hy,x,hx,hxy⟩⟩
    obtain ⟨_,z,hz,hzv⟩ := (read v).1 hv
    refine ⟨z,hz,fun w hw hwz => ?_⟩
    obtain ⟨u,hu,hwu⟩ := hG.total w (hT w hw)
    exact hMin u ((read u).2 ⟨hu,w,hw,hwu⟩) ((hRead _ _ _ _ hwu hzv).2 hwz)
  exact ⟨r,fun p hp => (mem_product R M k k p).2 (hEntries p hp),hWF,hLin,
    ⟨ob.1,hG.total,hG.entries,hG.single,hG.onto,hRead⟩⟩

#print axioms coded_bij_below_hartogs
#print axioms owned_wellOrder_of_coded_bijection
end
end KaragilaYuan.SyntacticForcingModel.InternalZF
