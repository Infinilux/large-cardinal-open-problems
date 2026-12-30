import KYFiniteOrbitEvaluation

/-! Literal evaluation of an arbitrary HS root in the generic term
quotient. Unlike the orbit-root specialization, root entries may carry
arbitrary source conditions; an entry survives precisely when its
condition belongs to the given ordinary generic. -/

set_option Elab.async false
set_option maxHeartbeats 1700000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic

open InternalLos InternalZF KYGroundModel ZFSyntax GroundHS
open KYForcingNames.Atomic (DenseBelow GenericOver globalize)

universe u
variable {W : Type u} (R : W → W → Prop) (M : WModelOfZF R)
variable {k : ℕ} (hs : Formula (k+5)) (Q : W) (Z : Tags (A:=W)) (η : Fin k → W)
local notation "L" => codeLanguage hs
local notation "d" => codeValues Q Z η
local notation "P₀" => Cond R L d
local notation "A₀" => HSCode R L d
variable [laws : Fact (CodeLaws R (codeLanguage hs) (codeValues Q Z η))]
local notation "B₀" => codeFrame R L d laws.out
local instance : Preorder (Cond R (codeLanguage hs) (codeValues Q Z η)) :=
  codePreorder R (codeLanguage hs) (codeValues Q Z η) laws.out

def entryEqWitness (a x : A₀) : Set P₀ :=
  {s | ∃ r : P₀, ∃ y : A₀, R (pair R M r.val y.val) x.val ∧ s≤r ∧ (B₀).eqF s a y}

theorem groundDef_entryEqWitness (a x : A₀) :
    GroundDef R L d (entryEqWitness R M hs Q Z η a x) := by
  let v (i : Fin (k+4)) : Fin (k+9) := i.succ.succ.succ.succ.succ
  let φ : Formula (k+7) := .ex (.ex ((condAt L 1 v).and
    ((hsAt L 0 v).and ((pairMemAt 4 1 0).and
      ((orderAt L 2 1 v).and (eqAt L 2 3 0 v))))))
  refine ⟨k+6,φ,extend a.val (extend x.val d),fun p => ?_⟩
  simp only [φ,realize,realize_condAt,realize_hsAt,realize_pairMemAt_any R M,
    realize_orderAt,realize_eqAt,entryEqWitness,Set.mem_ofPred_eq]
  have envEq (r y : W) : extend y (extend r (extend p.val (extend a.val (extend x.val d)))) ∘ v=d := by
    funext i
    rfl
  constructor
  · rintro ⟨r,y,hE,hr,he⟩
    refine ⟨r.val,y.val,?_,?_,hE,?_,?_⟩
    · rw [envEq]; exact r.property
    · rw [envEq]; exact y.property
    · rw [envEq]; exact hr
    · rw [envEq]; exact he
  · rintro ⟨r,y,hr,hy,hE,hle,he⟩
    rw [envEq] at hr hy hle he
    exact ⟨⟨r,hr⟩,⟨y,hy⟩,hE,hle,he⟩

theorem root_mem_dense (x : A₀)
    (childHS : ∀ (r : P₀) y, R (pair R M r.val y) x.val → realize R hs (extend y d)) :
    ∀ p a, (B₀).memF p a x ↔ DenseBelow (entryEqWitness R M hs Q Z η a x) p := by
  intro p a
  constructor
  · intro hm q hq
    obtain ⟨s,hS,hSQ,r,hr,y,hry,hsr,hEq⟩ :=
      (orbit_atom_mem_unfold R M Q Z p.property).mp ((code_mem R M hs Q Z η p a x).mp hm)
        q.val q.property ((code_below R hs Q Z η q p).mp hq)
    let r' : P₀ := ⟨r,hr⟩
    let s' : P₀ := ⟨s,hS⟩
    let y' : A₀ := ⟨y,childHS r' y hry⟩
    exact ⟨s',(code_below R hs Q Z η s' q).mpr hSQ,r',y',hry,
      (code_below R hs Q Z η s' r').mpr hsr,(code_eq R M hs Q Z η s' a y').mpr hEq⟩
  · intro hm
    apply (code_mem R M hs Q Z η p a x).mpr
    apply (orbit_atom_mem_unfold R M Q Z p.property).mpr
    intro q hQ hQP
    let q' : P₀ := ⟨q,hQ⟩
    obtain ⟨s,hSQ,r,y,hy,hsr,hEq⟩ := hm q' ((code_below R hs Q Z η q' p).mpr hQP)
    exact ⟨s.val,s.property,(code_below R hs Q Z η s q').mp hSQ,r.val,r.property,y.val,hy,
      (code_below R hs Q Z η s r).mp hsr,(code_eq R M hs Q Z η s a y).mp hEq⟩

theorem root_eval_atomic_ground (x : A₀)
    (childHS : ∀ (r : P₀) y, R (pair R M r.val y) x.val → realize R hs (extend y d))
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : W, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (z : GenericModel B₀ F hF) :
    genericMem B₀ F hF z (classOf B₀ F hF x) ↔
      ∃ r∈F, ∃ b : A₀, R (pair R M r.val b.val) x.val ∧ z=classOf B₀ F hF b := by
  have hGen : GenericOver (Set.range fun a => entryEqWitness R M hs Q Z η a x) F := by
    apply GenericOver.of_globalMeeting (C:=Set.range (groundDecode R L d)) hF.nonempty hF.up hF.directed
    · rintro _ ⟨a,rfl⟩ p
      exact range_groundDecode_of_groundDef R L d M Q (fun r => r.property) _
        (groundDef_globalize R L d (groundDef_entryEqWitness R M hs Q Z η a x) p)
    · rintro _ ⟨y,rfl⟩ hd
      exact meet y hd
  refine Quotient.inductionOn z (fun a => ?_)
  change eventualMem B₀ F a x ↔
    ∃ r∈F, ∃ b : A₀, R (pair R M r.val b.val) x.val ∧ classOf B₀ F hF a=classOf B₀ F hF b
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨q,hq,_,r,y,hy,hQr,hEq⟩ := hGen.meet p hp _ ⟨a,rfl⟩
      ((root_mem_dense R M hs Q Z η x childHS p a).mp hm)
    exact ⟨r,hF.up hq hQr,y,hy,(classOf_eq B₀ F hF a y).mpr ⟨q,hq,hEq⟩⟩
  · rintro ⟨r,hr,y,hy,hC⟩
    obtain ⟨p,hp,hEq⟩ := (classOf_eq B₀ F hF a y).mp hC
    obtain ⟨q,hq,hQp,hQr⟩ := hF.directed hp hr
    exact ⟨q,hq,(root_mem_dense R M hs Q Z η x childHS q a).mpr
      (fun s hsQ => ⟨s,le_rfl,r,y,hy,hsQ.trans hQr,(B₀).eqMono (hsQ.trans hQp) hEq⟩)⟩

#print axioms root_eval_atomic_ground
end KaragilaYuan.SyntacticForcingModel.InternalAtomic

