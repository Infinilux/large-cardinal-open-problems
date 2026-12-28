import KYPortableNameMoveSupport

set_option Elab.async false
set_option maxHeartbeats 1750000

/-! The actual set S of all translated selector values in the same
generic term model. Selector names are indexed by every member of the
source's own ω; the entire enumerating function need not be symmetric. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction CanonicalDecoder GroundHS
open GroundOrbit (relabel realize_relabel)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def translationFormula {n : ℕ} (selector : Formula (n+2)) : Formula (n+6) :=
  let vars : Fin (n+2) → Fin (n+7) :=
    Fin.cases 0 (Fin.cases 3 (fun j => j.succ.succ.succ.succ.succ.succ.succ))
  .ex ((relabel vars selector).and
    ((decodesAt 1 4).and (moveQueryAt 0 1 4 5 2 6)))

theorem realize_translation {n : ℕ} (selector : Formula (n+2)) (ρ : Fin n → A)
    (Q Act z i g y : A) :
    realize R (translationFormula selector)
        (extend y (extend g (extend i (extend Q (extend Act (extend z ρ)))))) ↔
      ∃ a, realize R selector (extend a (extend i ρ)) ∧
        Proper R M Q y ∧ Moves R M Q Act g z a y := by
  simp only [translationFormula,realize,realize_relabel,realize_proper R M,realize_moveQuery R M]
  apply exists_congr
  intro x
  have he : (extend x (extend y (extend g (extend i (extend Q (extend Act (extend z ρ))))))) ∘
      (Fin.cases 0 (Fin.cases 3 (fun j : Fin n => j.succ.succ.succ.succ.succ.succ.succ))) =
      extend x (extend i ρ) := by
    funext j
    refine Fin.cases rfl (fun j => ?_) j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [he]
  rfl

structure OrbitAction (Q G I Inc Act top : A) : Prop where
  topCondition : R top Q
  topLargest : ∀ p, R p Q → le R p top
  supportsNonempty : ∃ i, R i I
  topFixed : ∀ g, R g G → CondMove R M Act g top top
  total : ∀ g, R g G → CondTotal R M Q Act g
  unique : ∀ g, R g G → CondUnique R M Q Act g
  conjugate : ∀ g, R g G → ConjugatesSupports R M Q G I Inc Act g
  forward : ∀ h, R h G → ∀ g, R g G → ∃ k, R k G ∧ CondTriangle R M Q Act g h k
  back : ∀ h, R h G → ∀ k, R k G → ∃ g, R g G ∧ CondTriangle R M Q Act g h k

theorem proper_of_closedHS {a Q G I Inc Act z : A} (h : ClosedHS R M a Q G I Inc Act z) :
    Proper R M Q a := by
  intro b hb
  have hL := (closedHS_iff_every_internal_descendant R M a Q G I Inc Act z).mp h b
    ((rankedReach_iff_every_owned_closed R M Q a b).mp hb)
  exact (realize_labelled R M 0 1 (![b,Q,G,I,Inc,Act,z] : Fin 7 → A)).mp hL.1

variable (Q G I Inc Act Ω top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) :=
  ⟨native_code_laws R M Q G I Inc Act⟩
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)

theorem exists_selector_orbit_root {n : ℕ} (selector : Formula (n+2)) (ρ : Fin n → A)
    (system : OrbitAction R M Q G I Inc Act top)
    (base : {i : A // R i Ω} → A)
    (hbase : ∀ i, ClosedHS R M (base i) Q G I Inc Act z₀)
    (hs : ∀ i (hi : R i Ω) a, realize R selector (extend a (extend i ρ)) ↔ a=base ⟨i,hi⟩) :
    ∃ x : A₀, ∀ q y, R (pair R M q y) x.val ↔
      q=top ∧ ∃ (i : {i : A // R i Ω}), ∃ g, R g G ∧
        Proper R M Q y ∧ Moves R M Q Act g z₀ (base i) y := by
  let tr := translationFormula selector
  let σ := extend Q (extend Act (extend z₀ ρ))
  have read (i : A) (hi : R i Ω) (g y : A) :
      realize R tr (extend y (extend g (extend i σ))) ↔
        Proper R M Q y ∧ Moves R M Q Act g z₀ (base ⟨i,hi⟩) y := by
    rw [realize_translation R M selector ρ Q Act z₀ i g y]
    exact ⟨fun ⟨a,ha,h⟩ => (hs i hi a).mp ha ▸ h,
      fun h => ⟨base ⟨i,hi⟩,(hs i hi _).mpr rfl,h⟩⟩
  have total (i : A) (hi : R i Ω) (g : A) (hg : R g G) :
      ∃! y, realize R tr (extend y (extend g (extend i σ))) := by
    obtain ⟨y,hy,huniq⟩ := exact_moved_name R M (system.total g hg) (system.unique g hg)
      (proper_of_closedHS R M (hbase ⟨i,hi⟩))
    exact ⟨y,(read i hi g y).mpr hy,fun w hw => huniq w ((read i hi g w).mp hw)⟩
  obtain ⟨x,hx⟩ := exists_orbitRoot R M tr σ G Ω top total
  have hMove (h : A) (hh : R h G) : Moves R M Q Act h z₀ x x :=
    orbitRoot_moves_of_multiplication R M hx system.topCondition (system.topFixed h hh) base
      (fun i hi g _ y hy => ((read i hi g y).mp hy).2)
      (fun i hi g hg => by obtain ⟨y,hy,_⟩ := total i hi g hg; exact ⟨y,hy⟩)
      (system.forward h hh) (system.back h hh)
  obtain ⟨i₀,hi₀⟩ := system.supportsNonempty
  have hSelf := uniformSym_of_full_group_moves R M x Q G I Inc Act z₀ i₀ hi₀ hMove
  have hChild (y : A) (hy : OrbitCell R tr σ G Ω y) : ClosedHS R M y Q G I Inc Act z₀ := by
    obtain ⟨i,g,hi,hg,hm⟩ := hy
    obtain ⟨hProper,hMv⟩ := (read i hi g y).mp hm
    exact moves_closedHS R M (system.conjugate g hg) (hbase ⟨i,hi⟩) hProper hMv
  have hGuard := orbitRoot_guard R M hx system.topCondition hSelf hChild
  have hAdmits : realize R nativeLanguage.hs (extend x d) :=
    (realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend x d)).mpr
      ((realize_admittedHSAt_any R M 0 1 2 3 4 5 6 ![x,Q,G,I,Inc,Act,z₀]).mp hGuard)
  refine ⟨⟨x,hAdmits⟩,fun q y => (orbitRoot_entry_iff R M hx q y).trans ?_⟩
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i,g,hi,hg,hy⟩
    exact ⟨⟨i,hi⟩,g,hg,(read i hi g y).mp hy⟩
  · rintro ⟨i,g,hg,hy⟩
    exact ⟨i.val,g,i.property,hg,(read i.val i.property g y).mpr hy⟩

/-- The ordinary ground generic evaluates the admitted orbit root to
exactly the set of the translated selector values. -/
theorem exists_selector_orbit_value {n : ℕ} (selector : Formula (n+2)) (ρ : Fin n → A)
    (system : OrbitAction R M Q G I Inc Act top)
    (base : {i : A // R i Ω} → A)
    (hbase : ∀ i, ClosedHS R M (base i) Q G I Inc Act z₀)
    (hs : ∀ i (hi : R i Ω) a, realize R selector (extend a (extend i ρ)) ↔ a=base ⟨i,hi⟩)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y) :
    ∃ S : GenericModel B₀ F hF, ∀ v, genericMem B₀ F hF v S ↔
      ∃ (i : {i : A // R i Ω}), ∃ (g : A) (y : A₀), R g G ∧
        Moves R M Q Act g z₀ (base i) y.val ∧ v=classOf B₀ F hF y := by
  obtain ⟨x,hx⟩ := exists_selector_orbit_root R M Q G I Inc Act Ω top selector ρ system base hbase hs
  have childHS (y : A) (hy : R (pair R M top y) x.val) : realize R nativeLanguage.hs (extend y d) :=
    native_HSCode_child R M Q G I Inc Act x y ⟨top,system.topCondition,hy⟩
  refine ⟨classOf B₀ F hF x,fun v => ?_⟩
  have eval := top_root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] x top system.topCondition system.topLargest
    (fun q y h => ((hx q y).mp h).1) childHS F hF meet v
  refine eval.trans ?_
  constructor
  · rintro ⟨y,hy,hv⟩
    obtain ⟨i,g,hg,_,hm⟩ := ((hx top y.val).mp hy).2
    exact ⟨i,g,y,hg,hm,hv⟩
  · rintro ⟨i,g,y,hg,hm,hv⟩
    have h := (realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend y.val d)).mp y.property
    exact ⟨y,(hx top y.val).mpr ⟨rfl,i,g,hg,proper_of_closedHS R M h,hm⟩,hv⟩

#print axioms exists_selector_orbit_root
#print axioms exists_selector_orbit_value
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
