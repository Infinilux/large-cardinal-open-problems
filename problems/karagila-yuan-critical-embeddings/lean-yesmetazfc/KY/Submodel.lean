import KY.Generic
import KY.Guard
/-! Restrict the actual quotient to the values of a definable,
hereditary name class. Extensionality and the two atomic truth
lemmas are derived. No forcing theorem is assumed for the class. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
universe u v w

variable {M : Structure.{u}} {K : Guard} {P : Order M}
abbrev Allowed (K : Guard) (P : Order M) := Admit K M P.B P.R P.z

structure Pool (K : Guard) (P : Order M) : Prop where
  inhabited : ∃ t, Allowed K P t
  child : ∀ {t s b}, Allowed K P t → Entry_d M s b t → Allowed K P s

variable (A : Pool K P) (G : M.Domain → Prop)
include A in
theorem inhabitedValue : ∃ x : Name_quot_l M P.B P.R P.z G,
    ∃ t, Allowed K P t ∧ Qval_d M P.B P.R P.z G t x := by
  obtain ⟨t,h⟩ := A.inhabited
  exact ⟨Quot.mk _ ⟨t,h.1⟩,t,h,h.1,rfl⟩

noncomputable def model (A : Pool K P) (G : M.Domain → Prop) : Structure.{u} where
  Domain := {x : Name_quot_l M P.B P.R P.z G //
    ∃ t, Allowed K P t ∧ Qval_d M P.B P.R P.z G t x}
  nonempty := (inhabitedValue A G).elim fun x h => ⟨⟨x,h⟩⟩
  mem x y := x.val ∈ y.val

variable {G} (Z : M.Models ZF) (g : Generic_d M P.B P.R P.z G)

def value (t : M.Domain) (x : (model A G).Domain) : Prop :=
  Allowed K P t ∧ Qval_d M P.B P.R P.z G t x.val

theorem valExists {t : M.Domain} (h : Allowed K P t) :
    ∃ x : (model A G).Domain, value A t x := by
  obtain ⟨x,q⟩ := name_value_l (R := P.R) (z := P.z) (U := G) h.1
  exact ⟨⟨x,t,h,q⟩,h,q⟩

theorem representative (x : (model A G).Domain) : ∃ t, value A t x := x.property

include Z g
theorem transitive (x : (model A G).Domain) {y} (h : y ∈ x.val) :
    ∃ v : (model A G).Domain, v.val = y := by
  obtain ⟨_,ht,hx⟩ := x.property
  obtain ⟨s,_,sb,_,hy⟩ := (qval_mem_l P.laws Z g hx).mp h
  exact ⟨⟨y,s,A.child ht sb,hy⟩,rfl⟩

theorem ext : Extensional (model A G) := by
  constructor
  intro x y eq
  apply Subtype.ext
  apply (extension_ext_l P.laws Z g).eq_of_same_members
  intro v
  constructor
  · intro h
    obtain ⟨w,rfl⟩ := transitive A Z g x h
    exact (eq w).mp h
  · intro h
    obtain ⟨w,rfl⟩ := transitive A Z g y h
    exact (eq w).mpr h

theorem reads : Reading K (B := P.B) (R := P.R) (z := P.z) (U := G)
    (E := model A G) (value A) where
  value _ h := valExists A h
  cover x := (representative A x).elim fun t h => ⟨t,h.1,h⟩
  unique h k := Subtype.ext (qval_unique_l h.2 k.2)
  mem_truth h k := qval_mem_forcing_l P.laws Z g h.2 k.2
  eq_eval h k := ⟨regular_eq_l P.laws Z h.1.1 k.1.1,
    (qval_eq_l P.laws Z g h.2 k.2).trans ⟨Subtype.ext,congrArg Subtype.val⟩⟩

def forces (K : Guard) (P : Order M) {n : Nat} (φ : Formula 1 n)
    (ρ : Env M n) (p : M.Domain) : Prop :=
  Code_d M P.B P.R P.z (translate K φ) ρ p

/-- Only the finitely many parameters have to be represented by names. -/
theorem evaluation {n} (φ : Formula 1 n) (fc : φ.FreeClosed) (ρ : Env M n)
    (η : Env (model A G) n) (h : ∀ i, value A (ρ.bound i) (η.bound i)) :
    Eval_d M P.B P.R P.z G (forces K P φ ρ) (Formula.satisfies η φ) := by
  obtain ⟨a,ha⟩ := A.inhabited
  obtain ⟨x,hx⟩ := valExists (G := G) A ha
  let σ : Env M n := ⟨ρ.bound,fun _ => a⟩
  let ξ : Env (model A G) n := ⟨η.bound,fun _ => x⟩
  have hv : Val_env_d (E := model A G) (value A) σ ξ
    | .bound i => h i
    | .free _ => hx
  have tr := truthCore K P.laws Z.1 (ZF.separates_l Z) g (reads A Z g) (ext A Z g) φ fc σ ξ hv
  have eq : forces K P φ ρ = Code_d M P.B P.R P.z (translate K φ) σ :=
    funext fun p => propext (Formula.closed_env_l _ (closed K φ fc)
      (ρ := fenv_l ρ P.B P.R P.z p) (η := fenv_l σ P.B P.R P.z p) rfl)
  rw [eq]
  exact eval_congr_l tr (Formula.closed_env_l φ fc rfl)

def forcesSentence (K : Guard) (P : Order M) (s : Sentence) :=
  forces K P s.formula (⟨Fin.elim0,fun _ => P.z⟩ : Env M 0)

theorem truth (s : Sentence) :
    Eval_d M P.B P.R P.z G (forcesSentence K P s) ((model A G).SatisfiesSentence s) := by
  obtain ⟨a⟩ := (model A G).nonempty
  let η : Env (model A G) 0 := ⟨Fin.elim0,fun _ => a⟩
  have t := evaluation A Z g s.formula s.freeClosed
    ⟨Fin.elim0,fun _ => P.z⟩ η (fun i => Fin.elim0 i)
  exact eval_congr_l t ⟨fun h f => (Formula.closed_env_l _ s.freeClosed (ρ := η)
    (η := ⟨Fin.elim0,f⟩) rfl).mp h,fun h => h _⟩

theorem realizes {p} (gp : G p) {T : SetTheory.Theory}
    (forced : ∀ s, T s → forcesSentence K P s p) : (model A G).Models T :=
  ⟨ext A Z g,fun s hs => (truth A Z g s).2.mp ⟨p,gp,forced s hs⟩⟩

omit g in
theorem forcingIff (e : Nat → M.Domain) (he : Function.Surjective e)
    (p : P.Pos) (s : Sentence) : forcesSentence K P s p.val ↔
    ∀ H, Generic_d M P.B P.R P.z H → H p.val → (model A H).SatisfiesSentence s := by
  refine ⟨fun h H gen hp => (truth A Z gen s).2.mp ⟨_,hp,h⟩,fun valid => ?_⟩
  obtain ⟨_,gen,_⟩ := P.through e he p
  apply (truth A Z gen s).1.2 p.val p.property.1 p.property.2
  intro q hq
  obtain ⟨H,hH,qH⟩ := P.through e he ⟨q,hq.1,hq.2.1⟩
  have pH := hH.upward _ _ qH p.property.1 hq.2.2
  obtain ⟨r,rH,hr⟩ := (truth A Z hH s).2.mpr (valid H hH pH)
  obtain ⟨t,tH,tq,tr⟩ := hH.directed _ _ qH rH
  have ht := hH.proper _ tH
  exact ⟨t,⟨ht.1,ht.2,tq⟩,(truth A Z hH s).1.1 r t (hH.proper _ rH).1 ⟨ht.1,ht.2,tr⟩ hr⟩

end KY.Guarded
