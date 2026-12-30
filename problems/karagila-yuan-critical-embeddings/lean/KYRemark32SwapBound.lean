import KYOriginal31Geometry
import KYPortableLiteralRegularCutoffs

/-! For the higher-support variant, a model-owned (not necessarily
finite) support with an ordinal enumeration shorter than regular κ has
bounded stage projection. The resulting high transposition lies in the
actual, generalized incidence subgroup. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.PortableMeasure (Graph)
open KYGroundModel.UltrapowerSentence (boundedEx)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1150000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M

def KeysIndex (m J i a : A) : Prop :=
  ∃ x, R x m ∧ ordEdge R M J x i ∧ ∃ ξ, x=pair R M a ξ

def keysIndexAt {n} (m J i a : Fin n) : Formula n :=
  boundedEx m ((pairMemAt J.succ 0 i.succ).and (.ex (pairAt 1 a.succ.succ 0)))

theorem realize_keysIndexAt {n} (m J i a : Fin n) (ρ : Fin n → A) :
    realize R (keysIndexAt m J i a) ρ ↔ KeysIndex R M (ρ m) (ρ J) (ρ i) (ρ a) := by
  simp only [keysIndexAt,KeysIndex,realize_model_boundedEx R,realize,realize_pairMemAt_any R M,
    realize_pairAt_any R M]
  rfl

def indexValueAt {n} (m J a₀ i a : Fin n) : Formula n :=
  Axioms.disj (keysIndexAt m J i a)
    ((Formula.eq a a₀).and (.not (.ex (keysIndexAt m.succ J.succ i.succ 0))))

theorem realize_indexValueAt {n} (m J a₀ i a : Fin n) (ρ : Fin n → A) :
    realize R (indexValueAt m J a₀ i a) ρ ↔
      KeysIndex R M (ρ m) (ρ J) (ρ i) (ρ a) ∨
        (ρ a=ρ a₀ ∧ ¬∃ b, KeysIndex R M (ρ m) (ρ J) (ρ i) b) := by
  simp only [indexValueAt,Axioms.realize_disj,realize,realize_keysIndexAt R M]
  rfl

theorem row_key_map_from_small_support {m δ K J : A}
    (nonempty : ∃ a, R a K) (inj : CodedInjection R M m δ J)
    (keys : ∀ x, R x m → ∃ a ξ, R a K ∧ x=pair R M a ξ) :
    ∃ F, Graph R M F δ K ∧ ∀ x a ξ, R x m → x=pair R M a ξ →
      ∃ i, R i δ ∧ ordEdge R M F i a := by
  obtain ⟨a₀,ha₀⟩ := nonempty
  let P (i a : A) := KeysIndex R M m J i a ∨
    (a=a₀ ∧ ¬∃ b, KeysIndex R M m J i b)
  let φ : Def R (fun w => ∃ i a, w=pair R M i a ∧ P i a) :=
    ⟨3,.ex (.ex ((pairAt 2 1 0).and (indexValueAt 3 4 5 1 0))),![m,J,a₀],fun w => by
      simp only [realize,realize_pairAt_any R M,realize_indexValueAt R M,P]
      rfl⟩
  obtain ⟨F,hF,hE⟩ := owned_graph_trace R M δ K P φ
  have hKey (i a : A) (h : KeysIndex R M m J i a) : R a K := by
    obtain ⟨x,hx,_,ξ,e⟩ := h
    obtain ⟨b,ζ,hb,eq⟩ := keys x hx
    exact (pair_inj R M (e.symm.trans eq)).1.symm ▸ hb
  have hUni (i a b : A) (ha : KeysIndex R M m J i a) (hb : KeysIndex R M m J i b) : a=b := by
    obtain ⟨x,_,hx,ξ,ex⟩ := ha
    obtain ⟨y,_,hy,ζ,ey⟩ := hb
    exact (pair_inj R M (ex.symm.trans ((inj.one _ _ _ hx hy) ▸ ey))).1
  refine ⟨F,⟨?_,hE,?_⟩,?_⟩
  · intro i hi
    by_cases h : ∃ a, KeysIndex R M m J i a
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,hKey i a ha,(hF i a).2 ⟨hi,hKey i a ha,.inl ha⟩⟩
    · exact ⟨a₀,ha₀,(hF i a₀).2 ⟨hi,ha₀,.inr ⟨rfl,h⟩⟩⟩
  · intro i a b ha hb
    rcases ((hF i a).1 ha).2.2 with hae|⟨eq,hae⟩ <;>
      rcases ((hF i b).1 hb).2.2 with hbe|⟨eq',hbe⟩
    · exact hUni i a b hae hbe
    · exact (hbe ⟨a,hae⟩).elim
    · exact (hae ⟨b,hbe⟩).elim
    · exact eq.trans eq'.symm
  · intro x a ξ hx e
    obtain ⟨i,hi,hJ⟩ := inj.total x hx
    have h : KeysIndex R M m J i a := ⟨x,hx,hJ,ξ,e⟩
    exact ⟨i,hi,(hF i a).2 ⟨hi,hKey i a h,.inl h⟩⟩

theorem short_support_bounded_by_regular {K δ m J : A}
    (reg : LiteralRegular R M K) (nonempty : ∃ a, R a K) (hδ : R δ K)
    (inj : CodedInjection R M m δ J)
    (keys : ∀ x, R x m → ∃ a ξ, R a K ∧ x=pair R M a ξ) :
    ∃ b, R b K ∧ ∀ x, R x m → ∃ a ξ, x=pair R M a ξ ∧ R a b := by
  obtain ⟨F,hF,hRead⟩ := row_key_map_from_small_support R M nonempty inj keys
  have hn : ¬ ∀ i, R i K → ∃ j a, R j δ ∧ R a K ∧ ordEdge R M F j a ∧ (R i a ∨ i=a) :=
    fun h => reg.2 δ hδ ⟨F,hF,h⟩
  push Not at hn
  obtain ⟨b,hb,hB⟩ := hn
  refine ⟨b,hb,fun x hx => ?_⟩
  obtain ⟨a,ξ,ha,e⟩ := keys x hx
  obtain ⟨i,hi,hF'⟩ := hRead x a ξ hx e
  have z := hB i a hi ha hF'
  have hba : R a b := ((reg.1.1.2 b a hb ha).resolve_left z.2).resolve_left z.1
  exact ⟨a,ξ,e,hba⟩

theorem short_support_above_swap_incident {D K B I G Inc m : A}
    (reg : LiteralRegular R M K) (hKne : ∃ b, R b K) (subD : sub R D K)
    (keys : RowKeyPool R M D B) (inc : OriginalIncidence R M I G Inc)
    (hm : R m I) (subM : sub R m B)
    (short : ∃ δ J, R δ K ∧ CodedInjection R M m δ J) :
    ∃ b, R b K ∧ ∀ a, R a D → R b a → ∀ ξ ζ,
      R (PortableCohen.literalSwap R M a z₀ ξ ζ z₀) G →
      R (pair R M m (PortableCohen.literalSwap R M a z₀ ξ ζ z₀)) Inc := by
  obtain ⟨δ,J,hδ,hJ⟩ := short
  have keyBound (p : A) (hp : R p m) : ∃ a ξ, R a K ∧ p=pair R M a ξ := by
    obtain ⟨a,ξ,ha,_,e⟩ := (keys p).1 (subM p hp)
    exact ⟨a,ξ,subD a ha,e⟩
  obtain ⟨b,hb,hBound⟩ := short_support_bounded_by_regular R M reg hKne hδ hJ keyBound
  refine ⟨b,hb,fun a ha hba ξ ζ hg => (inc _ _).2 ⟨hm,hg,?_⟩⟩
  intro s i j hs hMove
  have hsa := ((PortableCohen.literalSwap_iff R M a z₀ ξ ζ z₀ s z₀ i j z₀).1 hMove).1
  obtain ⟨s',i',eq,hle⟩ := hBound _ hs
  obtain ⟨e,_⟩ := pair_inj R M eq
  have hab : R a b := hsa ▸ e.symm ▸ hle
  exact setWF_noSwap R M (membership_setWF R M K) hb (subD a ha) hba hab

#print axioms short_support_bounded_by_regular
#print axioms short_support_above_swap_incident
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
