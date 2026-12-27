import KYQ42HenkinAcceptance
import KYQ42Composition

/-! Canonical term model of the saturated standard Henkin chain.
Its equality is proved equality in finite contexts, and membership
is congruent for that equality. This model is not assumed transitive. -/
namespace KYGroundModel.Q42Henkin

open KaragilaYuan.InternalLos
open Q42Deduction Q42Theory Q42Composition
open scoped Classical

set_option maxHeartbeats 1350000
set_option Elab.async false

variable {T : Set (Formula 0)} (hc : SyntacticallyConsistent T)

def nameSlot {m a : ℕ} (h : a < m) : Fin m :=
  ⟨m-1-a,by omega⟩

theorem forward_name {m k a : ℕ} (h : a<m) (hm : m≤k) :
    forward hm (nameSlot h) = nameSlot (h.trans_le hm) := by
  apply Fin.ext
  simp only [forward,nameSlot]
  omega

def atom {n} (eq : Bool) (i j : Fin n) : Formula n :=
  if eq then .eq i j else .mem i j

theorem rename_atom {n m} (eq : Bool) (f : Fin n → Fin m) (i j : Fin n) :
    rename f (atom eq i j) = atom eq (f i) (f j) := by
  cases eq <;> rfl

def Atomic (eq : Bool) (a b : ℕ) : Prop :=
  ∃ m, ∃ ha : a<m, ∃ hb : b<m,
    Derives T (stage T hc m) (atom eq (nameSlot ha) (nameSlot hb))

theorem derives_atom_up {eq : Bool} {a b m k} (hm : m≤k) (ha : a<m) (hb : b<m)
    (d : Derives T (stage T hc m) (atom eq (nameSlot ha) (nameSlot hb))) :
    Derives T (stage T hc k) (atom eq (nameSlot (ha.trans_le hm)) (nameSlot (hb.trans_le hm))) := by
  have hd := stage_transport hc hm d
  rwa [rename_atom,forward_name,forward_name] at hd

theorem accepts_atom {n} (q : Bool) (i j : Fin n) (ρ : Fin n → ℕ) :
    Accepts hc (atom q i j) ρ ↔ Atomic hc q (ρ i) (ρ j) := by
  constructor
  · rintro ⟨m,h,d⟩
    rw [rename_atom] at d
    exact ⟨m,h i,h j,d⟩
  · rintro ⟨m,hi,hj,d⟩
    obtain ⟨k,hk⟩ := fits_some ρ
    refine ⟨max m k,fits_mono hk (Nat.le_max_right _ _),?_⟩
    rw [rename_atom]
    exact derives_atom_up hc (Nat.le_max_left _ _) hi hj d

theorem atomic_eventual {q a b} (h : Atomic hc q a b) :
    ∃ k, ∀ m, k ≤ m → ∃ ha : a < m, ∃ hb : b < m,
      Derives T (stage T hc m) (atom q (nameSlot ha) (nameSlot hb)) := by
  obtain ⟨k,ha,hb,d⟩ := h
  exact ⟨k,fun _ hm => ⟨ha.trans_le hm,hb.trans_le hm,derives_atom_up hc hm ha hb d⟩⟩

private theorem deq_symm {n} {Γ : List (Formula n)} {i j : Fin n}
    (d : Derives T Γ (.eq i j)) : Derives T Γ (.eq j i) :=
  Derives.eqElim (.eq 0 i.succ) d (.eqIntro i)

private theorem deq_trans {n} {Γ : List (Formula n)} {i j k : Fin n}
    (h : Derives T Γ (.eq i j)) (d : Derives T Γ (.eq j k)) : Derives T Γ (.eq i k) :=
  Derives.eqElim (.eq i.succ 0) d h

private theorem dmem_left {n} {Γ : List (Formula n)} {i j k : Fin n}
    (h : Derives T Γ (.eq i j)) (d : Derives T Γ (.mem i k)) : Derives T Γ (.mem j k) :=
  Derives.eqElim (.mem 0 k.succ) h d

private theorem dmem_right {n} {Γ : List (Formula n)} {i j k : Fin n}
    (h : Derives T Γ (.eq i j)) (d : Derives T Γ (.mem k i)) : Derives T Γ (.mem k j) :=
  Derives.eqElim (.mem k.succ 0) h d

theorem atomicEq_refl (a : ℕ) : Atomic hc true a a :=
  ⟨a+1,Nat.lt_succ_self a,Nat.lt_succ_self a,.eqIntro _⟩

theorem atomicEq_symm {a b : ℕ} (h : Atomic hc true a b) : Atomic hc true b a := by
  obtain ⟨m,ha,hb,d⟩ := h
  exact ⟨m,hb,ha,deq_symm d⟩

theorem atomicEq_trans {a b c : ℕ} (h₁ : Atomic hc true a b) (h₂ : Atomic hc true b c) :
    Atomic hc true a c := by
  obtain ⟨m,hm⟩ := atomic_eventual hc h₁
  obtain ⟨k,hk⟩ := atomic_eventual hc h₂
  obtain ⟨ha,_,d₁⟩ := hm (max m k) (Nat.le_max_left _ _)
  obtain ⟨_,hco,d₂⟩ := hk (max m k) (Nat.le_max_right _ _)
  exact ⟨max m k,ha,hco,deq_trans d₁ d₂⟩

theorem atomicMem_substitution {a a' b b' : ℕ} (ha : Atomic hc true a a') (hb : Atomic hc true b b')
    (h : Atomic hc false a b) : Atomic hc false a' b' := by
  obtain ⟨x,hx⟩ := atomic_eventual hc ha
  obtain ⟨y,hy⟩ := atomic_eventual hc hb
  obtain ⟨z,hz⟩ := atomic_eventual hc h
  let m := max x (max y z)
  obtain ⟨_,ha',da⟩ := hx m (Nat.le_max_left _ _)
  obtain ⟨_,hb',db⟩ := hy m ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  obtain ⟨_,_,d⟩ := hz m ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  exact ⟨m,ha',hb',dmem_right db (dmem_left da d)⟩

def nameSetoid : Setoid ℕ where
  r := Atomic hc true
  iseqv := ⟨atomicEq_refl hc,atomicEq_symm hc,atomicEq_trans hc⟩

abbrev HenkinModel := Quotient (nameSetoid hc)

def name (i : ℕ) : HenkinModel hc := Quotient.mk (nameSetoid hc) i

theorem name_eq (a b : ℕ) : name hc a = name hc b ↔ Atomic hc true a b :=
  ⟨@Quotient.exact ℕ (nameSetoid hc) a b,@Quotient.sound ℕ (nameSetoid hc) a b⟩

def henkinMem : HenkinModel hc → HenkinModel hc → Prop :=
  fun a b => Quotient.liftOn₂ a b (Atomic hc false) (fun _ _ _ _ ha hb => propext
    ⟨atomicMem_substitution hc ha hb,atomicMem_substitution hc (atomicEq_symm hc ha) (atomicEq_symm hc hb)⟩)

theorem named_mem (a b : ℕ) : henkinMem hc (name hc a) (name hc b) ↔ Atomic hc false a b :=
  Iff.rfl

private theorem name_extend {n} (a : ℕ) (ρ : Fin n → ℕ) :
    name hc ∘ extend a ρ = extend (name hc a) (name hc ∘ ρ) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem henkin_truth {n} (φ : Formula n) (ρ : Fin n → ℕ) :
    realize (henkinMem hc) φ (name hc ∘ ρ) ↔ Accepts hc φ ρ := by
  induction φ with
  | eq i j => exact (name_eq hc _ _).trans (accepts_atom hc true i j ρ).symm
  | mem i j => exact (named_mem hc _ _).trans (accepts_atom hc false i j ρ).symm
  | not φ ih => exact (not_congr (ih ρ)).trans (accepts_not hc φ ρ).symm
  | and φ ψ ihφ ihψ => exact ((ihφ ρ).and (ihψ ρ)).trans (accepts_and hc φ ψ ρ).symm
  | ex φ ih =>
    refine Iff.trans ?_ (accepts_exists hc φ ρ).symm
    constructor
    · rintro ⟨x,hx⟩
      revert hx
      refine Quotient.inductionOn x (fun a ha => ?_)
      refine ⟨a,(ih (extend a ρ)).mp ?_⟩
      rw [name_extend]
      exact ha
    · rintro ⟨a,ha⟩
      refine ⟨name hc a,?_⟩
      rw [← name_extend]
      exact (ih (extend a ρ)).mpr ha

theorem henkin_countable : Countable (HenkinModel hc) := by
  apply Function.Surjective.countable (f:=name hc)
  intro y
  refine Quotient.inductionOn y (fun i => ?_)
  exact ⟨i,rfl⟩

theorem henkin_model_realizes : RealizesTheory (henkinMem hc) T := by
  intro φ hφ
  have he : name hc ∘ Axioms.emptyEnv = (Axioms.emptyEnv : Fin 0 → HenkinModel hc) :=
    funext (fun i => Fin.elim0 i)
  rw [← he]
  exact (henkin_truth hc φ Axioms.emptyEnv).mpr (accepts_theory hc hφ)

include hc in
theorem satisfiable_of_syntacticCon : (mathlibTheory T).IsSatisfiable := by
  let _ : Nonempty (HenkinModel hc) := ⟨name hc 0⟩
  exact theory_satisfiable_of_relation (henkinMem hc) T (henkin_model_realizes hc)

theorem satisfiable_iff_syntacticCon :
    (mathlibTheory T).IsSatisfiable ↔ SyntacticallyConsistent T :=
  ⟨syntacticCon_of_satisfiable T,fun h => satisfiable_of_syntacticCon h⟩

theorem sourceCompleteness : SourceCompleteness :=
  fun h => satisfiable_of_syntacticCon h

/-- With logical completeness now proved, only the two forcing
transfers remain as inputs to the exact Q4.2 upper bound. -/
theorem relative_Con_of_preparation_forcing (prepare : SourcePreparation)
    (force : PreparedForcing) :
    SyntacticallyConsistent sourceTheory → SyntacticallyConsistent targetTheory :=
  relative_Con_of_completeness_preparation_forcing sourceCompleteness prepare force

#print axioms henkin_truth
#print axioms satisfiable_of_syntacticCon
#print axioms sourceCompleteness
#print axioms relative_Con_of_preparation_forcing
end KYGroundModel.Q42Henkin
