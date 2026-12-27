import KYSyntacticForcingModel
import KYGroundOrbitReplacement

set_option linter.style.haveILetI false

/-! Fixed standard-formula forcing interpretation over arbitrary first-order
membership models. The ground formulas describe literal conditions, extension,
hereditarily symmetric name codes, and the two atomic forcing predicates.
This does not use any external well foundedness or a truth predicate. -/
namespace KaragilaYuan.SyntacticForcingModel
open Set InternalLos
open KYGroundModel Axioms ZFSyntax
open KYGroundModel.GroundOrbit (relabel realize_relabel)
open KYForcingNames.Atomic (DenseBelow GenericOver globalize globalize_dense)

universe u
variable {M : Type u} (R : M → M → Prop)

/-- All fields are ordinary fixed standard membership formulas. The
displayed argument slots precede the k parameters. -/
structure CodeLanguage (k : ℕ) where
  condition : Formula (k+1)
  below : Formula (k+2)
  hs : Formula (k+1)
  eqForce : Formula (k+3)
  memForce : Formula (k+3)

variable {k : ℕ} (L : CodeLanguage k)

def Cond (d : Fin k → M) := {p : M // realize R L.condition (extend p d)}
def HSCode (d : Fin k → M) := {a : M // realize R L.hs (extend a d)}

def Extends (d : Fin k → M) (p q : Cond R L d) : Prop :=
  realize R L.below (extend p.val (extend q.val d))
def EqAtom (d : Fin k → M) (p : Cond R L d) (a b : HSCode R L d) : Prop :=
  realize R L.eqForce (extend p.val (extend a.val (extend b.val d)))
def MemAtom (d : Fin k → M) (p : Cond R L d) (a b : HSCode R L d) : Prop :=
  realize R L.memForce (extend p.val (extend a.val (extend b.val d)))

variable (d : Fin k → M)

structure CodeLaws : Prop where
  leRefl : ∀ p, Extends R L d p p
  leTrans : ∀ p q r, Extends R L d p q → Extends R L d q r → Extends R L d p r
  eqMono : ∀ p q a b, Extends R L d p q → EqAtom R L d q a b → EqAtom R L d p a b
  memMono : ∀ p q a b, Extends R L d p q → MemAtom R L d q a b → MemAtom R L d p a b
  eqRefl : ∀ p a, EqAtom R L d p a a
  eqSymm : ∀ p a b, EqAtom R L d p a b → EqAtom R L d p b a
  eqTrans : ∀ p a b c, EqAtom R L d p a b → EqAtom R L d p b c → EqAtom R L d p a c
  memRespect : ∀ p a a' b b', EqAtom R L d p a a' → EqAtom R L d p b b' →
    MemAtom R L d p a b → MemAtom R L d p a' b'

@[instance_reducible] def codePreorder (laws : CodeLaws R L d) : Preorder (Cond R L d) where
  le := Extends R L d
  le_refl := laws.leRefl
  le_trans := fun p q r => laws.leTrans p q r

def codeFrame (laws : CodeLaws R L d) :
    @Frame (Cond R L d) (HSCode R L d) (codePreorder R L d laws) := by
  letI := codePreorder R L d laws
  exact {
    eqF := EqAtom R L d
    memF := MemAtom R L d
    eqMono := fun {_ _ _ _} => laws.eqMono _ _ _ _
    memMono := fun {_ _ _ _} => laws.memMono _ _ _ _
    eqRefl := laws.eqRefl
    eqSymm := fun {_ _ _} => laws.eqSymm _ _ _
    eqTrans := fun {_ _ _ _} => laws.eqTrans _ _ _ _
    memRespect := fun {_ _ _ _ _} => laws.memRespect _ _ _ _ _

  }

def condAt {m : ℕ} (p : Fin m) (vars : Fin k → Fin m) : Formula m :=
  relabel (extend p vars) L.condition
def orderAt {m : ℕ} (p q : Fin m) (vars : Fin k → Fin m) : Formula m :=
  relabel (extend p (extend q vars)) L.below
def hsAt {m : ℕ} (p : Fin m) (vars : Fin k → Fin m) : Formula m :=
  relabel (extend p vars) L.hs
def eqAt {m : ℕ} (p a b : Fin m) (vars : Fin k → Fin m) : Formula m :=
  relabel (extend p (extend a (extend b vars))) L.eqForce
def memAt {m : ℕ} (p a b : Fin m) (vars : Fin k → Fin m) : Formula m :=
  relabel (extend p (extend a (extend b vars))) L.memForce

private theorem comp_extend {D A : Type*} {n : ℕ} (f : D → A) (a : D) (ρ : Fin n → D) :
    f ∘ extend a ρ = extend (f a) (f ∘ ρ) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem realize_condAt {m : ℕ} (p : Fin m) (vars : Fin k → Fin m) (ρ : Fin m → M) :
    realize R (condAt L p vars) ρ ↔ realize R L.condition (extend (ρ p) (ρ ∘ vars)) := by
  rw [condAt,realize_relabel,comp_extend]
theorem realize_orderAt {m : ℕ} (p q : Fin m) (vars : Fin k → Fin m) (ρ : Fin m → M) :
    realize R (orderAt L p q vars) ρ ↔ realize R L.below (extend (ρ p) (extend (ρ q) (ρ ∘ vars))) := by
  rw [orderAt,realize_relabel,comp_extend,comp_extend]
theorem realize_hsAt {m : ℕ} (a : Fin m) (vars : Fin k → Fin m) (ρ : Fin m → M) :
    realize R (hsAt L a vars) ρ ↔ realize R L.hs (extend (ρ a) (ρ ∘ vars)) := by
  rw [hsAt,realize_relabel,comp_extend]
theorem realize_eqAt {m : ℕ} (p a b : Fin m) (vars : Fin k → Fin m) (ρ : Fin m → M) :
    realize R (eqAt L p a b vars) ρ ↔ realize R L.eqForce
      (extend (ρ p) (extend (ρ a) (extend (ρ b) (ρ ∘ vars)))) := by
  rw [eqAt,realize_relabel,comp_extend,comp_extend,comp_extend]
theorem realize_memAt {m : ℕ} (p a b : Fin m) (vars : Fin k → Fin m) (ρ : Fin m → M) :
    realize R (memAt L p a b vars) ρ ↔ realize R L.memForce
      (extend (ρ p) (extend (ρ a) (extend (ρ b) (ρ ∘ vars)))) := by
  rw [memAt,realize_relabel,comp_extend,comp_extend,comp_extend]

/-- Here p and env specify where the condition and the free names occur.
Each logical constructor compiles uniformly to an ordinary membership
formula; in particular the standard existential quantifies over HS codes,
not the externally well-founded names of a transitive model. -/
def compile {n m : ℕ} (φ : Formula n) (p : Fin m)
    (env : Fin n → Fin m) (vars : Fin k → Fin m) : Formula m :=
  match φ with
  | .eq i j => eqAt L p (env i) (env j) vars
  | .mem i j => memAt L p (env i) (env j) vars
  | .and φ ψ => .and (compile φ p env vars) (compile ψ p env vars)
  | .not φ =>
    Axioms.all (Axioms.imp
      (.and (condAt L 0 (Fin.succ ∘ vars)) (orderAt L 0 p.succ (Fin.succ ∘ vars)))
      (.not (compile φ 0 (Fin.succ ∘ env) (Fin.succ ∘ vars))))
  | .ex φ =>
    Axioms.all (Axioms.imp
      (.and (condAt L 0 (Fin.succ ∘ vars)) (orderAt L 0 p.succ (Fin.succ ∘ vars)))
      (.ex (.and
        (.and (condAt L 0 (fun i => (vars i).succ.succ))
          (orderAt L 0 1 (fun i => (vars i).succ.succ)))
        (.ex (.and (hsAt L 0 (fun i => (vars i).succ.succ.succ))
          (compile φ 1 (extend 0 (fun i => (env i).succ.succ.succ))
            (fun i => (vars i).succ.succ.succ)))))))

theorem compile_correct (laws : CodeLaws R L d)
    {n m : ℕ} (φ : Formula n) (p : Fin m) (env : Fin n → Fin m)
    (vars : Fin k → Fin m) (ρ : Fin m → M) (hVars : ρ ∘ vars = d)
    (q : Cond R L d) (hq : ρ p = q.val) (names : Fin n → HSCode R L d)
    (hn : ∀ i, ρ (env i) = (names i).val) :
    realize R (compile L φ p env vars) ρ ↔
      @Force (Cond R L d) (HSCode R L d) (codePreorder R L d laws) (codeFrame R L d laws) n φ q names := by
  letI := codePreorder R L d laws
  induction φ generalizing m q with
  | eq i j =>
    rw [compile,realize_eqAt,hVars,hq,hn i,hn j]
    rfl
  | mem i j =>
    rw [compile,realize_memAt,hVars,hq,hn i,hn j]
    rfl
  | and φ ψ ih₁ ih₂ =>
    exact (ih₁ p env vars ρ hVars q hq names hn).and (ih₂ p env vars ρ hVars q hq names hn)
  | not φ ih =>
    simp only [compile,realize_all,realize_imp,realize,realize_condAt,realize_orderAt]
    change (∀ r : M, realize R L.condition (extend r (ρ ∘ vars)) ∧
      realize R L.below (extend r (extend (ρ p) (ρ ∘ vars))) →
      ¬ realize R (compile L φ 0 (Fin.succ ∘ env) (Fin.succ ∘ vars)) (extend r ρ)) ↔ _
    rw [hVars,hq]
    have recQ (r : Cond R L d) :=
      ih 0 (Fin.succ ∘ env) (Fin.succ ∘ vars) (extend r.val ρ) hVars r rfl names hn
    constructor
    · intro h r hr hv
      exact h r.val ⟨r.property,hr⟩ ((recQ r).2 hv)
    · rintro h r ⟨hr,hle⟩ hrec
      let r' : Cond R L d := ⟨r,hr⟩
      exact h r' hle ((recQ r').1 hrec)
  | ex φ ih =>
    simp only [compile,realize_all,realize_imp,realize,realize_condAt,realize_orderAt,realize_hsAt]
    change (∀ r : M, realize R L.condition (extend r (ρ ∘ vars)) ∧
      realize R L.below (extend r (extend (ρ p) (ρ ∘ vars))) →
      ∃ s : M, (realize R L.condition (extend s (ρ ∘ vars)) ∧
      realize R L.below (extend s (extend r (ρ ∘ vars)))) ∧
      ∃ a : M, realize R L.hs (extend a (ρ ∘ vars)) ∧
      realize R (compile L φ 1 (extend 0 (fun i => (env i).succ.succ.succ))
        (fun i => (vars i).succ.succ.succ)) (extend a (extend s (extend r ρ)))) ↔ _
    rw [hVars,hq]
    have recQ (r : M) (s : Cond R L d) (a : HSCode R L d) :=
      ih 1 (extend 0 (fun i => (env i).succ.succ.succ)) (fun i => (vars i).succ.succ.succ)
        (extend a.val (extend s.val (extend r ρ))) hVars s rfl (extend a names)
        (fun i => Fin.cases rfl (fun j => hn j) i)
    constructor
    · intro h r hr
      obtain ⟨s,⟨hs,hse⟩,a,ha,hh⟩ := h r.val ⟨r.property,hr⟩
      let s' : Cond R L d := ⟨s,hs⟩
      let a' : HSCode R L d := ⟨a,ha⟩
      exact ⟨s',hse,a',(recQ r.val s' a').1 hh⟩
    · rintro h r ⟨hr,hle⟩
      let r' : Cond R L d := ⟨r,hr⟩
      obtain ⟨s,hs,a,hh⟩ := h r' hle
      exact ⟨s.val,⟨s.property,hs⟩,a.val,a.property,(recQ r s a).2 hh⟩

#print axioms compile_correct
end KaragilaYuan.SyntacticForcingModel
