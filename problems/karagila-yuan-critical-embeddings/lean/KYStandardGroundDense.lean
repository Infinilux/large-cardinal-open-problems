import KYStandardGroundForcing

set_option quotPrecheck false
set_option linter.style.haveILetI false

/-! A genuine ordinary generic meeting all internally owned dense subsets
also meets all standard formula forcing decisions and witnesses in every
(possibly externally ill-founded) source model of ZF. -/
namespace KaragilaYuan.SyntacticForcingModel
open Set InternalLos
open KYGroundModel Axioms ZFSyntax
open KYGroundModel.GroundOrbit (relabel realize_relabel)
open KYForcingNames.Atomic (GenericOver globalize)

universe u
variable {M : Type u} (R : M → M → Prop)
variable {k : ℕ} (L : CodeLanguage k) (d : Fin k → M)
variable [hL : Fact (CodeLaws R L d)]
local notation "P" => Cond R L d
local notation "A" => HSCode R L d
local notation "B" => codeFrame R L d hL.out
local instance : Preorder P := codePreorder R L d hL.out

def GroundDef (E : Set P) : Prop :=
  ∃ n, ∃ φ : Formula (n+1), ∃ ρ : Fin n → M,
    ∀ p : P, p∈E ↔ realize R φ (extend p.val ρ)

omit hL in
theorem groundDef_congr {E D : Set P} (definable : GroundDef R L d E)
    (same : ∀ p : P, p∈E ↔ p∈D) : GroundDef R L d D := by
  obtain ⟨n,φ,ρ,h⟩ := definable
  exact ⟨n,φ,ρ,fun p => (same p).symm.trans (h p)⟩

omit hL in
theorem groundDef_compl {E : Set P} (h : GroundDef R L d E) :
    GroundDef R L d Eᶜ := by
  obtain ⟨n,φ,ρ,h⟩ := h
  exact ⟨n,.not φ,ρ,fun p => not_congr (h p)⟩

omit hL in
theorem groundDef_inter {E D : Set P} (hE : GroundDef R L d E) (hD : GroundDef R L d D) :
    GroundDef R L d (E∩D) := by
  obtain ⟨n,φ,ρ,hφ⟩ := hE
  obtain ⟨m,ψ,σ,hψ⟩ := hD
  let l : Fin (n+1) → Fin (n+m+1) := extend 0 (fun i => (i.castAdd m).succ)
  let r : Fin (m+1) → Fin (n+m+1) := extend 0 (fun i => (i.natAdd n).succ)
  refine ⟨n+m,.and (relabel l φ) (relabel r ψ),Fin.append ρ σ,?_⟩
  intro p
  have el : extend p.val (Fin.append ρ σ) ∘ l = extend p.val ρ := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.append_left ρ σ j
  have er : extend p.val (Fin.append ρ σ) ∘ r = extend p.val σ := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.append_right ρ σ j
  simp only [realize,realize_relabel,el,er,mem_inter_iff]
  exact (hφ p).and (hψ p)

omit hL in
theorem groundDef_union {E D : Set P} (hE : GroundDef R L d E) (hD : GroundDef R L d D) :
    GroundDef R L d (E∪D) := by
  have h := groundDef_compl R L d (groundDef_inter R L d
    (groundDef_compl R L d hE) (groundDef_compl R L d hD))
  exact groundDef_congr R L d h (by intro p; simp)

theorem groundDef_force {n : ℕ} (φ : Formula n) (names : Fin n → A) :
    GroundDef R L d {p | Force B φ p names} := by
  let env (i : Fin n) : Fin (n+k+1) := (i.castAdd k).succ
  let vars (i : Fin k) : Fin (n+k+1) := (i.natAdd n).succ
  let ρ := Fin.append (fun i => (names i).val) d
  refine ⟨n+k,compile L φ 0 env vars,ρ,fun p => ?_⟩
  exact (compile_correct R L d hL.out φ 0 env vars (extend p.val ρ)
    (funext fun i => by
      change ρ (i.natAdd n)=d i
      exact Fin.append_right (fun j => (names j).val) d i) p rfl names
    (fun i => by
      change ρ (i.castAdd k)=(names i).val
      exact Fin.append_left (fun j => (names j).val) d i)).symm

theorem groundDef_decision {n : ℕ} (φ : Formula n) (names : Fin n → A) :
    GroundDef R L d (decision B φ names) :=
  groundDef_union R L d (groundDef_force R L d φ names)
    (groundDef_force R L d (.not φ) names)

theorem groundDef_witness {n : ℕ} (φ : Formula (n+1)) (names : Fin n → A) :
    GroundDef R L d (witness B φ names) := by
  let env : Fin (n+1) → Fin (n+k+2) := extend 0 (fun i => (i.castAdd k).succ.succ)
  let vars (i : Fin k) : Fin (n+k+2) := (i.natAdd n).succ.succ
  let ρ := Fin.append (fun i => (names i).val) d
  refine ⟨n+k,.ex (.and (hsAt L 0 vars) (compile L φ 1 env vars)),ρ,fun p => ?_⟩
  have ask (a : A) :=
    compile_correct R L d hL.out φ 1 env vars (extend a.val (extend p.val ρ))
      (funext fun i => by
        change ρ (i.natAdd n)=d i
        exact Fin.append_right (fun j => (names j).val) d i) p rfl (extend a names)
      (fun i => Fin.cases rfl (fun j => by
        change ρ (j.castAdd k)=(names j).val
        exact Fin.append_left (fun j => (names j).val) d j) i)
  simp only [realize,realize_hsAt]
  change (∃ a : A, Force B φ p (extend a names)) ↔ ∃ a : M,
    realize R L.hs (extend a ((extend a (extend p.val ρ)) ∘ vars)) ∧
      realize R (compile L φ 1 env vars) (extend a (extend p.val ρ))
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a.val,?_,(ask a).2 ha⟩
    have ev : extend a.val (extend p.val ρ) ∘ vars=d := funext fun i => by
      change ρ (i.natAdd n)=d i
      exact Fin.append_right (fun j => (names j).val) d i
    exact ev.symm ▸ a.property
  · rintro ⟨a,ha,hh⟩
    have ev : extend a (extend p.val ρ) ∘ vars=d := funext fun i => by
      change ρ (i.natAdd n)=d i
      exact Fin.append_right (fun j => (names j).val) d i
    let a' : A := ⟨a,ev ▸ ha⟩
    exact ⟨a',(ask a').1 hh⟩

omit hL in
theorem groundDef_below (p : P) :
    GroundDef R L d {q | Extends R L d q p} := by
  refine ⟨k+1,orderAt L 0 1 (fun i => i.succ.succ),extend p.val d,fun q => ?_⟩
  exact (realize_orderAt R L 0 1 (fun i => i.succ.succ) (extend q.val (extend p.val d))).symm

omit hL in
theorem groundDef_compatible (p : P) :
    GroundDef R L d {q | ∃ r : P, Extends R L d r q ∧ Extends R L d r p} := by
  let vars (i : Fin k) : Fin (k+3) := i.succ.succ.succ
  let φ : Formula (k+2) := .ex (.and (condAt L 0 vars)
    (.and (orderAt L 0 1 vars) (orderAt L 0 2 vars)))
  refine ⟨k+1,φ,extend p.val d,fun q => ?_⟩
  simp only [φ,realize,realize_condAt,realize_orderAt]
  change (∃ r : P, Extends R L d r q ∧ Extends R L d r p) ↔
    ∃ r : M, realize R L.condition (extend r d) ∧
      realize R L.below (extend r (extend q.val d)) ∧
      realize R L.below (extend r (extend p.val d))
  exact ⟨fun ⟨r,hq,hp⟩ => ⟨r.val,r.property,hq,hp⟩,
    fun ⟨r,hr,hq,hp⟩ => ⟨⟨r,hr⟩,hq,hp⟩⟩

theorem groundDef_globalize {E : Set P} (hE : GroundDef R L d E) (p : P) :
    GroundDef R L d (globalize E p) :=
  groundDef_union R L d (groundDef_inter R L d (groundDef_below R L d p) hE)
    (groundDef_compl R L d (groundDef_compatible R L d p))

/-- Unlike a mere metatheoretic code enumeration, this decoding uses the
source model's actual membership predicate. -/
def groundDecode (x : M) : Set P := {p | R p.val x}

omit hL in
theorem range_groundDecode_of_groundDef
    (ZF : WModelOfZF R) (Q : M) (complete : ∀ p : P, R p.val Q)
    (E : Set P) (hE : GroundDef R L d E) :
    E∈Set.range (groundDecode R L d) := by
  obtain ⟨n,φ,ρ,h⟩ := hE
  have ax := ZF _ (.separation φ)
  obtain ⟨x,hx⟩ := ((realize_axSeparation R φ ρ).1
    ((realize_allClose R _).1 ax ρ)) Q
  exact ⟨x,Set.ext fun p => (hx p.val).trans ((and_iff_right (complete p)).trans (h p).symm)⟩

theorem ground_covers_obligations
    (ZF : WModelOfZF R) (Q : M) (complete : ∀ p : P, R p.val Q) :
    ∀ E∈obligations B, ∀ p : P, globalize E p∈Set.range (groundDecode R L d) := by
  intro E hE p
  apply range_groundDecode_of_groundDef R L d ZF Q complete
  apply groundDef_globalize R L d
  rcases hE with ⟨n,φ,ρ,rfl⟩ | ⟨n,φ,ρ,rfl⟩
  · exact groundDef_decision R L d φ ρ
  · exact groundDef_witness R L d φ ρ

theorem generic_of_internal_dense_meeting
    (ZF : WModelOfZF R) (Q : M) (complete : ∀ p : P, R p.val Q) (F : Set P)
    (hn : F.Nonempty) (up : ∀ {p q : P}, p∈F → p≤q → q∈F)
    (dir : ∀ {p q : P}, p∈F → q∈F → ∃ r∈F, r≤p ∧ r≤q)
    (meet : ∀ x : M, (∀ p : P, ∃ q≤p, R q.val x) → ∃ q∈F, R q.val x) :
    GenericOver (obligations B) F := by
  apply GenericOver.of_globalMeeting hn up dir (ground_covers_obligations R L d ZF Q complete)
  rintro E ⟨x,rfl⟩ hd
  exact meet x hd

#print axioms ground_covers_obligations
#print axioms generic_of_internal_dense_meeting
end KaragilaYuan.SyntacticForcingModel
