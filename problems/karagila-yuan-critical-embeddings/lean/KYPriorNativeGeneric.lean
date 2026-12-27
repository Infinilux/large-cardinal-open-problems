import KYPriorEastonForcingCodes
import KYPriorGenericTransport

/-! Glue the checked head-generic and canonical forcing APIs over the
same literal prior-ground condition set, without interpreting its
cardinal parameters in the ambient universe. -/
namespace KYGroundModel.PriorGenericTransport

open Set
open GroundDischarge GroundForcing ForcingTransfer PriorEastonForcingCodes
open KYForcingNames KYForcingNames.Atomic
open KaragilaYuan.InternalLos
open KaragilaYuan.HeadGeneric (ForcingCarrier TransitiveCarrier InternalDenseBelow decodeDense)
open KaragilaYuan.Tail (IsForcingFilter)
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
open scoped Classical

universe u v
variable {P : Type u} (C : CodedGround P)

/-- The exact literal reverse-inclusion order on the set-sized carrier
used by the external-head generic module. -/
@[instance_reducible] def nativeHeadPreorder (Q : ZFSet.{u}) : Preorder (ForcingCarrier Q) where
  le p q := q.val ⊆ p.val
  lt p q := q.val ⊆ p.val ∧ ¬ p.val ⊆ q.val
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := fun _ h => h
  le_trans _ _ _ h h' := fun _ x => h (h' x)

/-- The actual set-membership carrier and the universe-small typed
forcing order are literally the same conditions, not just equivalent
forcing notions. -/
noncomputable def nativeHeadIso (Q : ZFSet.{u}) :
    let _ := nativeHeadPreorder Q
    ForcingCarrier Q ≃o Typed Q := by
  let _ := nativeHeadPreorder Q
  let sh := equivShrink.{u} (↥Q)
  let Pto (p : ForcingCarrier Q) : Typed Q := ⟨sh ⟨p.val,p.property⟩⟩
  have h (p : ForcingCarrier Q) : code (Pto p) = p.val := by
    change (sh.symm (sh ⟨p.val,p.property⟩)).val = p.val
    rw [sh.symm_apply_apply]
  refine
    { toFun := Pto
      invFun := fun p => ⟨code p,code_mem p⟩
      left_inv := fun p => ForcingCarrier.ext (h p)
      right_inv := fun p => code_injective (h ⟨code p,code_mem p⟩)
      map_rel_iff' := ?_ }
  intro p q
  change code (Pto q) ⊆ code (Pto p) ↔ q.val ⊆ p.val
  rw [h,h]

theorem nativeHeadIso_code (Q : ZFSet.{u}) (p : ForcingCarrier Q) :
    code (nativeHeadIso Q p) = p.val := by
  change ((equivShrink.{u} (↥Q)).symm ((equivShrink.{u} (↥Q)) ⟨p.val,p.property⟩)).val = _
  rw [Equiv.symm_apply_apply]

variable (Q : GroundType C)
variable {G : Type v} [Group G] [MulAction G (Typed Q.val)]
variable (A : Presentation (Typed Q.val) G)

/-- The externally supplied native typed filter meets exactly the
ordinary-ground and forcing-truth requirements, not an enlarged
ambient family of dense sets. -/
theorem externalF_iff_ordinary (carrier : A.carrier = C.ground)
    (literal : A.enc = code (Q:=Q.val)) (F : Set (Typed Q.val)) :
    ExternalF C Q F ↔ OrdinaryGeneric A F := by
  constructor
  · intro g
    refine ⟨g.nonempty,@g.up,@g.directed,?_⟩
    intro E hE hDense
    obtain ⟨d,hd,codeE⟩ := hE
    have hd' : d ∈ C.ground := by
      change d ∈ A.carrier at hd
      exact carrier ▸ hd
    rw [literal] at codeE
    have h (q : Typed Q.val) : ∃ r ≤ q, code r ∈ d := by
      obtain ⟨r,hr,he⟩ := hDense q
      exact ⟨r,hr,(codeE r).mpr he⟩
    obtain ⟨q,hq,hq'⟩ := g.meet ⟨d,hd'⟩ h
    exact ⟨q,hq,(codeE q).mp hq'⟩
  · intro g
    refine ⟨g.nonempty,@g.up,@g.directed,?_⟩
    intro D hDense
    let E : Set (Typed Q.val) := {p | code p ∈ D.val}
    have hE : E ∈ GroundConditionSets A.codeGround A.enc := by
      refine ⟨D.val,?_ ,?_⟩
      · change D.val ∈ A.carrier
        exact carrier.symm ▸ D.property
      · intro p
        rw [literal]
        rfl
    exact g.meet E hE hDense

/-- Feed a supplied native filter from the external Rasiowa–Sikorski
module into the actual typed symmetric presentation. -/
theorem externalF_of_literal_head {M : ZFSet.{u}}
    (hM : C.ground = (M : Set ZFSet.{u}))
    (p₀ : ForcingCarrier Q.val) (F : Set (ForcingCarrier Q.val))
    (hF : let _ := nativeHeadPreorder Q.val; IsForcingFilter F)
    (hp₀ : p₀ ∈ F)
    (meet : let _ := nativeHeadPreorder Q.val
      ∀ d ∈ M, InternalDenseBelow M p₀ d → (F ∩ decodeDense d).Nonempty)
    (carrier : A.carrier = C.ground) (literal : A.enc = code (Q:=Q.val)) :
    ExternalF C Q (nativeHeadIso Q.val '' F) := by
  let _ := nativeHeadPreorder Q.val
  have tr : TransitiveCarrier M := by
    intro x y hx hy
    have hx' : x ∈ C.ground := by rw [hM]; exact hx
    have hy' := C.transitive hy hx'
    rw [hM] at hy'
    exact hy'
  have hQ : Q.val ∈ M :=
    Eq.mp (congrArg (fun T : Set ZFSet.{u} => Q.val ∈ T) hM) Q.property
  exact (externalF_iff_ordinary C Q A carrier literal _).mpr
    (ordinaryGeneric_of_literal_head A (nativeHeadIso Q.val) (carrier.trans hM)
      (fun p => by rw [literal,nativeHeadIso_code]) tr hQ p₀ F hF hp₀ meet)

/-- Both truth genericity and ZF for the very same actual HS pool and
W; the only generic parameter is the native supplied external F. -/
theorem prior_actual_W_and_truth [Small.{u} G]
    (carrier : A.carrier = C.ground) (literal : A.enc = code (Q:=Q.val))
    (F : Set (Typed Q.val)) (gF : ExternalF C Q F)
    (top : Typed Q.val) (hTop : ∀ p, p ≤ top)
    (hChain : Antitone A.chain) (hNormal : ∀ n, (A.chain n).Normal)
    (hOrder : ∀ (g : G) (p q : Typed Q.val), g • p ≤ g • q ↔ p ≤ q)
    (hFix : ∀ g : G, g • top = top) :
    GenericOver (FirstOrder.obligations A.Pool A.Pool) F ∧
      ZFSyntax.WModelOfZF (WMem (V := A.codeGround.arena) (S := Generated A.chain) (F := F)) := by
  have ord := (externalF_iff_ordinary C Q A carrier literal F).mp gF
  exact ⟨ord.truthGeneric,prior_W_modelOfZF A ord top hTop hChain hNormal hOrder hFix⟩

/-- The real empty Easton condition is greatest. An order-preserving
group action fixes it automatically, so no top/action-top choices
have to be supplied by the proper-ground caller. -/
theorem prior_actual_W_and_truth_of_empty [Small.{u} G]
    (carrier : A.carrier = C.ground) (literal : A.enc = code (Q:=Q.val))
    (F : Set (Typed Q.val)) (gF : ExternalF C Q F)
    (emptyMem : (∅ : ZFSet.{u}) ∈ Q.val)
    (hChain : Antitone A.chain) (hNormal : ∀ n, (A.chain n).Normal)
    (hOrder : ∀ (g : G) (p q : Typed Q.val), g • p ≤ g • q ↔ p ≤ q) :
    GenericOver (FirstOrder.obligations A.Pool A.Pool) F ∧
      ZFSyntax.WModelOfZF (WMem (V := A.codeGround.arena) (S := Generated A.chain) (F := F)) := by
  obtain ⟨top,hcode⟩ := code_surjective emptyMem
  have hTop (p : Typed Q.val) : p ≤ top :=
    (le_iff_code p top).mpr (fun z hz => False.elim (ZFSet.notMem_empty z (hcode ▸ hz)))
  have hFix (g : G) : g • top = top := by
    apply le_antisymm (hTop (g • top))
    have h := (hOrder g (g⁻¹ • top) top).mpr (hTop (g⁻¹ • top))
    rwa [smul_smul,mul_inv_cancel,one_smul] at h
  exact prior_actual_W_and_truth C Q A carrier literal F gF top hTop hChain hNormal hOrder hFix

#print axioms nativeHeadIso
#print axioms externalF_iff_ordinary
#print axioms externalF_of_literal_head
#print axioms prior_actual_W_and_truth
#print axioms prior_actual_W_and_truth_of_empty
end KYGroundModel.PriorGenericTransport
