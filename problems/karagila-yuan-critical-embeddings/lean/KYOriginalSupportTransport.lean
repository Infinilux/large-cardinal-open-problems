import KYOriginalSupportIncidence
import KYOriginalLowHead
import KYPortableSameHeadFixedConditions

/-! The original stabilizers, their finite-support pool, and row keys
transport through the actual elementary ground ultrapower. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open UltrapowerSentence (boundedAll boundedEx)
open PortableTail
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section
universe u v
variable {A : Type u} {T : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : T → T → Prop) (N : WModelOfZF S) (E : EndExtension S R)
variable (j : A → T) (elem : Elementary R S j)
local notation "z" => InternalOmega.zero R M
local notation "z'" => InternalOmega.zero S N

def rowKeyPoolAt {n} (D B : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 B.succ)
    (boundedEx D.succ (boundedEx 0 (pairAt 2 1 0))))

theorem realize_rowKeyPoolAt {n} (D B : Fin n) (ρ : Fin n → A) :
    realize R (rowKeyPoolAt D B) ρ ↔ RowKeyPool R M (ρ D) (ρ B) := by
  simp only [rowKeyPoolAt, RowKeyPool, Axioms.realize_all,Axioms.realize_equiv,
    realize_boundedEx_any,realize,realize_pairAt_any R M]
  exact forall_congr' (fun p => iff_congr Iff.rfl
    ⟨fun ⟨a,ha,i,hi,e⟩ => ⟨a,i,ha,hi,e⟩,fun ⟨a,i,ha,hi,e⟩ => ⟨a,ha,i,hi,e⟩⟩)

def supportPoolAt {n} (B I q : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 I.succ)
    (finiteSupportAt B.succ 0 q.succ))

theorem realize_supportPoolAt {n} (B I q : Fin n) (ρ : Fin n → A) (hz : ρ q=z) :
    realize R (supportPoolAt B I q) ρ ↔ ∀ e, R e (ρ I) ↔ FiniteSupport R M (ρ B) e := by
  simp only [supportPoolAt,Axioms.realize_all,Axioms.realize_equiv,realize]
  exact forall_congr' (fun e => iff_congr Iff.rfl
    (realize_finiteSupportAt R M B.succ 0 q.succ (extend e ρ) hz))

def originalIncidenceAt {n} (I G C q : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.equiv (pairMemAt C.succ.succ 1 0)
    ((Formula.mem 1 I.succ.succ).and ((Formula.mem 0 G.succ.succ).and
      (fixKeysAt 1 0 q.succ.succ)))))

theorem realize_originalIncidenceAt {n} (I G C q : Fin n) (ρ : Fin n → A) (hz : ρ q=z) :
    realize R (originalIncidenceAt I G C q) ρ ↔ OriginalIncidence R M (ρ I) (ρ G) (ρ C) := by
  simp only [originalIncidenceAt,OriginalIncidence,Axioms.realize_all,Axioms.realize_equiv,
    realize_pairMemAt_any R M,realize]
  exact forall_congr' (fun e => forall_congr' (fun g =>
    iff_congr Iff.rfl (Iff.rfl.and (Iff.rfl.and
      (realize_fixKeysAt R M 1 0 q.succ.succ (extend g (extend e ρ)) hz)))))

include elem in
theorem original_rowKey_support_incidence_image (D B I G C : A) (fixZero : j z=z')
    (keys : RowKeyPool R M D B)
    (supports : ∀ e, R e I ↔ FiniteSupport R M B e)
    (inc : OriginalIncidence R M I G C) :
    RowKeyPool S N (j D) (j B) ∧
      (∀ e, S e (j I) ↔ FiniteSupport S N (j B) e) ∧
      OriginalIncidence S N (j I) (j G) (j C) := by
  let ρ : Fin 2 → A := ![D,B]
  let τ : Fin 3 → A := ![B,I,z]
  let η : Fin 4 → A := ![I,G,C,z]
  exact ⟨(realize_rowKeyPoolAt S N 0 1 (j ∘ ρ)).1
      ((elem (rowKeyPoolAt 0 1) ρ).2 ((realize_rowKeyPoolAt R M 0 1 ρ).2 keys)),
    (realize_supportPoolAt S N 0 1 2 (j ∘ τ) fixZero).1
      ((elem (supportPoolAt 0 1 2) τ).2 ((realize_supportPoolAt R M 0 1 2 τ rfl).2 supports)),
    (realize_originalIncidenceAt S N 0 1 2 3 (j ∘ η) fixZero).1
      ((elem (originalIncidenceAt 0 1 2 3) η).2
        ((realize_originalIncidenceAt R M 0 1 2 3 η rfl).2 inc))⟩

include elem in
theorem OriginalAction.image_moves_below_seed {D Cuts κ : A}
    (X : OriginalAction R M D Cuts) (hκ : CodedOrdinal R κ) (κCut : R κ Cuts)
    (below : sub R D κ) (cofinal : ∀ b, R b κ → ∃ a, R a D ∧ R b a)
    (active : ∀ a, R a D → R (InternalOmega.omega R M) a)
    (σ : T) (hσ : CodedOrdinal S σ)
    (cut : ∀ y, S y σ ↔ ∃ a, R a κ ∧ y=j a)
    (g : A) (hg : R g X.G) (a k ℓ : T)
    (move : S (PortableCohen.tuple S N a z' k ℓ z') (j g)) : S a σ := by
  obtain ⟨β,hβ,bounded⟩ := X.condition_tupleBound R M hκ κCut below cofinal active
    ((X.groups g).1 hg).1
  let ρ : Fin 2 → A := ![g,β]
  have lift : TupleBound S N (j g) (j β) :=
    (realize_tupleBoundAt S N 0 1 (j ∘ ρ)).1
      ((elem (tupleBoundAt 0 1) ρ).2 ((realize_tupleBoundAt R M 0 1 ρ).2 bounded))
  obtain ⟨c,n,i,l,o,hc,_,_,_,_,e⟩ := lift _ move
  have eac : a=c := (pair_inj S N e).1
  exact eac.symm ▸ hσ.1 _ _ hc ((cut (j β)).2 ⟨β,hβ,rfl⟩)

#print axioms original_rowKey_support_incidence_image
#print axioms OriginalAction.image_moves_below_seed
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

