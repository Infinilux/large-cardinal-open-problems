import KYOriginal33BoundedOrders
import KYOriginal33WellOrderGround
import KYPortableCohenFreshPool

/-! Scope internal order-type existence to Vκ+1, then move it along an
arbitrary rank-critical map. Together with relation restriction this
rules out all target cardinals strictly between κ and its ambient Hartogs. -/
namespace KYGroundModel.FiniteRowTransfer

open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF ZFSyntax GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1650000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop)

def boundedCollapseAt {n} (k : Fin n) : Formula n :=
  ba k (Axioms.all (Axioms.imp (fragmentWOAt 1 0)
    (be k.succ.succ (.ex (fragmentIsoAt 3 2 1 0)))))

theorem realize_boundedCollapseAt {n} (k : Fin n) (ρ : Fin n → A) :
    realize R (boundedCollapseAt k) ρ ↔
      ∀ a, R a (ρ k) → ∀ r, FragmentWO R a r →
        ∃ b, R b (ρ k) ∧ ∃ g, FragmentIso R a r b g := by
  simp only [boundedCollapseAt,realize_ba,realize_be,Axioms.realize_all,
    Axioms.realize_imp,realize,realize_fragmentWOAt,realize_fragmentIsoAt]
  rfl

variable (M : WModelOfZF R)

theorem old_ord_pair_in_rank {κ V a b : A}
    (hk : CodedOrdinal R κ) (lim : ∀ t, R t κ → R (InternalOmega.succ R M t) κ)
    (hV : HierarchyStage R M κ V) (ha : R a κ) (hb : R b κ) :
    R (pair R M a b) V :=
  hierarchy_stage_limit_pair_closed R M hk lim hV
    (ordinal_sub_hierarchy_stage R M hk hV a ha) (ordinal_sub_hierarchy_stage R M hk hV b hb)

theorem collapsed_type_below_initial {κ a r : A}
    (hk : CodedInitial R M κ) (ha : R a κ) (h : FragmentWO R a r) :
    ∃ b g, R b κ ∧ CodedOrdinal R b ∧ FragmentIso R a r b g := by
  obtain ⟨wf,lin⟩ := (fragmentWO_iff_coded R M).1 h
  obtain ⟨b,g,iso⟩ := internal_orderType_exists R M wf lin
  have ob : CodedOrdinal R b := ⟨iso.target_transitive,internal_orderType_target_linear R M lin iso⟩
  have hiso := internalOrderIso_fragment R M lin iso
  have hb : R b κ := by
    rcases CodedOrdinal.compare R M ob hk.1 with eq|lt|gt
    · obtain ⟨F,hF⟩ := coded_inverse_bijection R M
        ((fragmentBij_iff_coded R M g a b).1 hiso.1)
      exact (CodedInitial.no_injection_to_member R M hk ha
        ⟨F,eq ▸ hF.toCodedInjection⟩).elim
    · exact lt
    · obtain ⟨F,hF⟩ := coded_inverse_bijection R M
        ((fragmentBij_iff_coded R M g a b).1 hiso.1)
      obtain ⟨G,hG⟩ := coded_inclusion R M (fun x hx => ob.1 x κ hx gt)
      exact (CodedInitial.no_injection_to_member R M hk ha
        (coded_compose R M hG hF.toCodedInjection)).elim
  exact ⟨b,g,hb,ob,hiso⟩

theorem source_rank_bounded_collapse {κ X : A}
    (hk : CodedInitial R M κ) (hω : R (InternalOmega.omega R M) κ)
    (hX : HierarchyStage R M (InternalOmega.succ R M κ) X) :
    let D := fun x => R x X
    let k : Subtype D := ⟨κ,ordinal_mem_successor_hierarchy_stage R M hk.1 hX⟩
    realize (On R) (boundedCollapseAt (0 : Fin 1)) (fun _ => k) := by
  let D := fun x => R x X
  let hd := ordinal_mem_successor_hierarchy_stage R M hk.1 hX
  let k : Subtype D := ⟨κ,hd⟩
  have oSucc := CodedOrdinal.succ R M hk.1
  have trD : Transitive R D := hierarchy_stage_transitive R M oSucc hX
  have lim (i : A) (hi : R i κ) : R (InternalOmega.succ R M i) κ :=
    InternalAtomic.PortableCohen.internal_initial_succ_closed R M hk hω hi
  obtain ⟨V,hV⟩ := hierarchy_stage_exists R M hk.1
  apply (realize_boundedCollapseAt (On R) 0 (fun _ : Fin 1 => k)).2
  intro a ha r h
  have hh := fragmentWO_from_scope R trD
    (fun a b hA hB => hierarchy_closed_under_subsets R M oSucc hX hA hB) a r h
  obtain ⟨b,g,hb,_,hG⟩ := collapsed_type_below_initial R M hk ha hh
  let b' : Subtype D := ⟨b,trD hb hd⟩
  have hg : R g X := by
    apply hierarchy_stage_succ_contains_subset R M hk.1 hV hX
    intro p hp
    obtain ⟨x,hx,y,hy,hp'⟩ := hG.1.entries p hp
    have eq := (InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).1 hp'
    exact eq.symm ▸ old_ord_pair_in_rank R M hk.1 lim hV (hk.1.1 x a.val hx ha) (hk.1.1 y b hy hb)
  let g' : Subtype D := ⟨g,hg⟩
  exact ⟨b',hb,g',(fragmentIso_scope R trD a r b' g').2 hG⟩

theorem rank_target_gap_bijection {κ X θ : A} {N : A → Prop}
    (hk : CodedInitial R M κ) (hω : R (InternalOmega.omega R M) κ)
    (hX : HierarchyStage R M (InternalOmega.succ R M κ) X)
    (trN : Transitive R N) (e : {x : A // R x X} → Subtype N)
    (elm : InternalSeed.Elementary (On R) (On R) e)
    (move : R κ (e ⟨κ,ordinal_mem_successor_hierarchy_stage R M hk.1 hX⟩).val)
    (movOrd : CodedOrdinal R (e ⟨κ,ordinal_mem_successor_hierarchy_stage R M hk.1 hX⟩).val)
    (fix : ∀ a : {x : A // R x X}, R a.val κ → (e a).val=a.val)
    (oθ : CodedOrdinal R θ)
    (small : ∀ x, R x θ → ∃ F, CodedInjection R M x κ F) :
    ∀ a, R κ a → R a θ → N a → ∃ f, N f ∧ CodedBijection R M κ a f := by
  let D := fun x => R x X
  let hd := ordinal_mem_successor_hierarchy_stage R M hk.1 hX
  let k : Subtype D := ⟨κ,hd⟩
  let kN : Subtype N := ⟨κ,trN move (e k).property⟩
  have hNext (i : A) (hi : R i κ) : R (InternalOmega.succ R M i) κ :=
    InternalAtomic.PortableCohen.internal_initial_succ_closed R M hk hω hi
  have oSucc := CodedOrdinal.succ R M hk.1
  have trD : Transitive R D := hierarchy_stage_transitive R M oSucc hX
  obtain ⟨V,hV⟩ := hierarchy_stage_exists R M hk.1
  have clipAll : ∀ a b, R a κ → R b κ → R (pair R M a b) V :=
    fun _ _ ha hb => old_ord_pair_in_rank R M hk.1 hNext hV ha hb
  have pairD : ∀ a b, R a κ → R b κ → D (pair R M a b) := fun a b ha hb =>
    hierarchy_stage_monotone R M oSucc ((InternalOmega.mem_succ R M κ κ).2 (.inl rfl))
      hV hX _ (clipAll a b ha hb)
  have h0 := source_rank_bounded_collapse R M hk hω hX
  have h1 := (elm (boundedCollapseAt (0 : Fin 1)) (fun _ : Fin 1 => k)).2 h0
  have ready := (realize_boundedCollapseAt (On R) 0 (e ∘ (fun _ : Fin 1 => k))).1 h1 kN move
  intro a hka haθ _
  have oa := CodedOrdinal.member R M oθ haθ
  obtain ⟨g,hG⟩ := coded_bij_below_hartogs R M hk oθ small hka haθ
  obtain ⟨r,hr,wf,lin,iso⟩ := owned_wellOrder_of_coded_bijection R M oa hG
  have bounds (p : A) (hp : R p r) : ClipPair R κ p := by
    obtain ⟨x,y,hx,hy,eq⟩ := (mem_product R M κ κ p).1 (hr p hp)
    exact ⟨x,hx,y,hy,(InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).2 eq⟩
  have hrD : D r := by
    apply hierarchy_stage_succ_contains_subset R M hk.1 hV hX
    intro p hp
    obtain ⟨x,hx,y,hy,eq⟩ := bounds p hp
    have eq' := (InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).1 eq
    exact eq'.symm ▸ clipAll x y hx hy
  have hrN := old_bounded_relation_in_rank_target R M trD trN e elm k ⟨r,hrD⟩ move fix
    (fun _ _ ha hb => hierarchy_closed_under_subsets R M oSucc hX ha hb) pairD bounds
  let rN : Subtype N := ⟨r,hrN⟩
  have fWO : FragmentWO (On R) kN rN := fragmentWO_to_scope R trN kN rN
    ((fragmentWO_iff_coded R M).2 ⟨wf,lin⟩)
  obtain ⟨b,hb,F,hF⟩ := ready rN fWO
  have hf := (fragmentIso_scope R trN kN rN b F).1 hF
  have ob := CodedOrdinal.member R M movOrd hb
  have ht := fragmentIso_into_coded R M ob hf
  have eq := internal_iso_target_unique R M wf ht iso
  exact ⟨F.val,F.property,eq ▸ (fragmentBij_iff_coded R M _ _ _).1 hf.1⟩

#print axioms source_rank_bounded_collapse
#print axioms rank_target_gap_bijection
end
end KYGroundModel.FiniteRowTransfer
