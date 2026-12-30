import KYPortableCohenFamilyHS
import KYPortableCohenSelectorBranch

set_option Elab.async false
set_option maxHeartbeats 3000000

/-! Exact two-step lookup of the literal family C in W: coordinate
check(α), then internal natural check(n), returns the literal local
Cohen block. No assumed table of interpreted values. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableCheck PortableMove
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q C D top G I Inc Act one Ω i₀ : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) :=
  ⟨native_code_laws R M Q G I Inc Act⟩

variable (S : FamilyActions R M Q C D top G I Inc Act one Ω i₀)
local notation "ck" => literalCheck R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed
local notation "pairHS" => PortableSlice.pairHS R M Q G I Inc Act top S.topCondition S.topFixed S.combine
local notation "family" => literalGlobalFamily R M Q C D top G I Inc Act one Ω i₀ S
local notation "localFamily" => literalLocalFamily R M Q C D top G I Inc Act one Ω i₀ S

def blockAt (a L : A) (hL : Edge R C a L) (n : {v : A // R v Ω}) : A₀ :=
  let st := S.rows a L hL n.val n.property
  literalBlock R M Q L top G I Inc Act a n.val one st.1 st.2

local notation "block" => blockAt R M Q C D top G I Inc Act one Ω i₀ S

theorem rooted_pair_eval {K : Type u} (x y : K → A₀) (t : A₀)
    (hT : ∀ p v, R (pair R M p v) t.val ↔ p=top ∧ ∃ k, v=(pairHS (x k) (y k)).val)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B₀ F hF)) (u v : GenericModel B₀ F hF) :
    Edge (genericMem B₀ F hF) (classOf B₀ F hF t) u v ↔
      ∃ k, u=classOf B₀ F hF (x k) ∧ v=classOf B₀ F hF (y k) := by
  let val := classOf B₀ F hF
  let V := genericMem B₀ F hF
  have mem : Edge V (val t) u v ↔ V (pair V W u v) (val t) :=
    ⟨fun ⟨w,hw,h⟩ => (nativePair_iff_pair V W w u v).mp h ▸ hw,
      fun h => ⟨_,h,(nativePair_iff_pair V W _ u v).mpr rfl⟩⟩
  have read (k : K) := PortableSlice.pairHS_eval R M Q G I Inc Act top S.topCondition
    S.topFixed S.combine S.topLargest F hF meet W (x k) (y k)
  refine (mem.trans (top_root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] t top S.topCondition S.topLargest
    (fun p z h => ((hT p z).mp h).1)
    (fun z h => native_HSCode_child R M Q G I Inc Act t z ⟨top,S.topCondition,h⟩)
    F hF meet (pair V W u v))).trans ?_
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨_,k,eq⟩ := (hT top w.val).mp hw
    have e : w=pairHS (x k) (y k) := Subtype.ext eq
    exact ⟨k,pair_inj V W (he.trans ((congrArg val e).trans (read k)))⟩
  · rintro ⟨k,hu,hv⟩
    exact ⟨pairHS (x k) (y k),(hT top _).mpr ⟨rfl,k,rfl⟩,
      (congrArg₂ (pair V W) hu hv).trans (read k).symm⟩

theorem literalLocalFamily_entry_exact (a L : A) (hL : Edge R C a L) (p v : A) :
    R (pair R M p v) (localFamily a L hL).val ↔ p=top ∧
      ∃ n : {x : A // R x Ω}, v=(pairHS (ck n.val) (block a L hL n)).val := by
  rw [localFamily_entry R M (literalLocalFamily_exact R M Q C D top G I Inc Act one Ω i₀ S a L hL)]
  apply Iff.and Iff.rfl
  constructor
  · rintro ⟨n,b,c,hn,hb,hc,ev⟩
    let st := S.rows a L hL n hn
    have hN := literalCheck_exact R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed n
    have hB := literalBlock_exact R M Q L top G I Inc Act a n one st.1 st.2
    have eb := check_unique R M hb hN
    have ec := ext R M _ _ fun w => (hc w).trans (hB w).symm
    exact ⟨⟨n,hn⟩,ev.trans (congrArg₂ (PortableSlice.pairName R M top) eb ec)⟩
  · rintro ⟨n,ev⟩
    let st := S.rows a L hL n.val n.property
    exact ⟨n.val,(ck n.val).val,(block a L hL n).val,n.property,
      literalCheck_exact R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed n.val,
      literalBlock_exact R M Q L top G I Inc Act a n.val one st.1 st.2,ev⟩

theorem literalGlobalFamily_entry_exact (p v : A) :
    R (pair R M p v) (family).val ↔ p=top ∧
      ∃ a L, ∃ hL : Edge R C a L, v=(pairHS (ck a) (localFamily a L hL)).val := by
  rw [globalFamily_entry R M (literalGlobalFamily_exact R M Q C D top G I Inc Act one Ω i₀ S)]
  apply Iff.and Iff.rfl
  constructor
  · rintro ⟨a,L,b,c,_,hL,hb,hc,ev⟩
    have hA := literalCheck_exact R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed a
    have hF := literalLocalFamily_exact R M Q C D top G I Inc Act one Ω i₀ S a L hL
    have eb := check_unique R M hb hA
    have ec := ext R M _ _ fun w => (hc w).trans (hF w).symm
    exact ⟨a,L,hL,ev.trans (congrArg₂ (PortableSlice.pairName R M top) eb ec)⟩
  · rintro ⟨a,L,hL,ev⟩
    exact ⟨a,L,(ck a).val,(localFamily a L hL).val,S.cutoff.edge_index hL,hL,
      literalCheck_exact R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed a,
      literalLocalFamily_exact R M Q C D top G I Inc Act one Ω i₀ S a L hL,ev⟩

theorem literalLocalFamily_eval_edge (a L : A) (hL : Edge R C a L)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B₀ F hF)) (x y : GenericModel B₀ F hF) :
    Edge (genericMem B₀ F hF) (classOf B₀ F hF (localFamily a L hL)) x y ↔
      ∃ n : {v : A // R v Ω}, x=classOf B₀ F hF (ck n.val) ∧ y=classOf B₀ F hF (block a L hL n) :=
  rooted_pair_eval R M Q C D top G I Inc Act one Ω i₀ S
    (fun n : {v : A // R v Ω} => ck n.val) (block a L hL)
    (localFamily a L hL) (literalLocalFamily_entry_exact R M Q C D top G I Inc Act one Ω i₀ S a L hL)
    F hF meet W x y

theorem literalGlobalFamily_eval_edge (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B₀ F hF)) (x y : GenericModel B₀ F hF) :
    Edge (genericMem B₀ F hF) (classOf B₀ F hF (family)) x y ↔
      ∃ a L, ∃ hL : Edge R C a L, x=classOf B₀ F hF (ck a) ∧ y=classOf B₀ F hF (localFamily a L hL) := by
  let K := {k : A×A // Edge R C k.1 k.2}
  let u (k : K) := ck k.val.1
  let v (k : K) := localFamily k.val.1 k.val.2 k.property
  have read (p w : A) : R (pair R M p w) (family).val ↔
      p=top ∧ ∃ k, w=(pairHS (u k) (v k)).val := by
    rw [literalGlobalFamily_entry_exact R M Q C D top G I Inc Act one Ω i₀ S]
    apply Iff.and Iff.rfl
    exact ⟨fun ⟨a,L,hL,e⟩ => ⟨⟨(a,L),hL⟩,e⟩,fun ⟨k,e⟩ => ⟨k.val.1,k.val.2,k.property,e⟩⟩
  refine (rooted_pair_eval R M Q C D top G I Inc Act one Ω i₀ S u v (family) read F hF meet W x y).trans ?_
  exact ⟨fun ⟨k,ex,ey⟩ => ⟨k.val.1,k.val.2,k.property,ex,ey⟩,fun ⟨a,L,hL,ex,ey⟩ => ⟨⟨(a,L),hL⟩,ex,ey⟩⟩

#print axioms literalGlobalFamily_eval_edge
#print axioms literalLocalFamily_eval_edge
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
