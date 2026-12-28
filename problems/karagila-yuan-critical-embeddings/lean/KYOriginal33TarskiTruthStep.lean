import KYOriginal33TarskiLevelSyntax
import KYOriginal33TarskiDeclarationFormation

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundDischarge GroundHS ZFSyntax InternalSeed InternalLos
open TarskiCertificate (tripleAt)
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def priorAt {n} (F f r : Fin n) : Formula n :=
  .ex (.ex (.and (pairMemAt F.succ.succ 1 0) (pairMemAt 0 f.succ.succ r.succ.succ)))

def Prior (F f r : A) : Prop := ∃ i v, Edge R M F i v ∧ Edge R M v f r

theorem realize_priorAt {n} (F f r : Fin n) (ρ : Fin n → A) :
    realize R (priorAt F f r) ρ ↔ Prior R M (ρ F) (ρ f) (ρ r) := by
  simp only [priorAt,Prior,realize,realize_pairMemAt_any R M]
  rfl

def rhsAtomAt {n} (m : Bool) (L B f r : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (.and (tripleAt B.succ.succ.succ.succ f.succ.succ.succ.succ 3 2)
    (.and (tripleAt L.succ.succ.succ.succ r.succ.succ.succ.succ 3 1)
      (.and (tripleAt L.succ.succ.succ.succ r.succ.succ.succ.succ 2 0)
        (if m then .mem 1 0 else .eq 1 0)))))))

def rhsNegAt {n} (B Prev f r : Fin n) : Formula n :=
  .ex (.and (pairMemAt B.succ f.succ 0) (.not (priorAt Prev.succ 0 r.succ)))

def rhsAndAt {n} (B Prev f r : Fin n) : Formula n :=
  .ex (.ex (.and (tripleAt B.succ.succ f.succ.succ 1 0)
    (.and (priorAt Prev.succ.succ 1 r.succ.succ) (priorAt Prev.succ.succ 0 r.succ.succ))))

def rhsExAt {n} (D E P B Prev f r : Fin n) : Formula n :=
  .ex (.ex (.ex (.and (pairMemAt B.succ.succ.succ f.succ.succ.succ 2)
    (.and (.mem 1 D.succ.succ.succ) (.and (.mem 0 E.succ.succ.succ)
      (.and (tripleAt P.succ.succ.succ r.succ.succ.succ 1 0) (priorAt Prev.succ.succ.succ 2 0)))))))

/-- Right sides of the five Tarski clauses, using the run prefix for
subformula truth. All references to the previous values are first order. -/
def rhsAt {n} (D E L P : Fin n) (B : Fin 5 → Fin n) (Prev f r : Fin n) : Formula n :=
  Axioms.disj (rhsAtomAt false L (B 0) f r)
    (Axioms.disj (rhsAtomAt true L (B 1) f r)
      (Axioms.disj (rhsNegAt (B 2) Prev f r)
        (Axioms.disj (rhsAndAt (B 3) Prev f r) (rhsExAt D E P (B 4) Prev f r))))

def RHSWith (T : A → A → Prop) (D E L P : A) (B : Fin 5 → A) (f r : A) : Prop :=
  (∃ i j a b, Triple R M (B 0) f i j ∧ Triple R M L r i a ∧ Triple R M L r j b ∧ a=b) ∨
  (∃ i j a b, Triple R M (B 1) f i j ∧ Triple R M L r i a ∧ Triple R M L r j b ∧ R a b) ∨
  (∃ a, Edge R M (B 2) f a ∧ ¬ T a r) ∨
  (∃ a b, Triple R M (B 3) f a b ∧ T a r ∧ T b r) ∨
  (∃ a x t, Edge R M (B 4) f a ∧ R x D ∧ R t E ∧ Triple R M P r x t ∧ T a t)

theorem realize_rhsAt {n} (D E L P : Fin n) (B : Fin 5 → Fin n) (Prev f r : Fin n) (ρ : Fin n → A) :
    realize R (rhsAt D E L P B Prev f r) ρ ↔
      RHSWith R M (Prior R M (ρ Prev)) (ρ D) (ρ E) (ρ L) (ρ P) (ρ ∘ B) (ρ f) (ρ r) := by
  simp only [rhsAt,rhsAtomAt,rhsNegAt,rhsAndAt,rhsExAt,RHSWith,
    Axioms.realize_disj,realize_native_tripleAt R M,realize_pairMemAt_any R M,realize_priorAt R M,
    ite_true,ite_false,Bool.false_eq_true,realize]
  rfl

def rowEntryAt {n} (H S D E L P : Fin n) (B : Fin 5 → Fin n)
    (i Prev p : Fin n) : Formula n :=
  .ex (.ex (.and (pairAt p.succ.succ 1 0)
    (.and (.mem 1 S.succ.succ) (.and (.mem 0 E.succ.succ)
      (.and (exactLevelAt H.succ.succ 1 i.succ.succ)
        (rhsAt D.succ.succ E.succ.succ L.succ.succ P.succ.succ
          (fun z => (B z).succ.succ) Prev.succ.succ 1 0))))))

def RowEntry (H S D E L P : A) (B : Fin 5 → A) (i Prev p : A) : Prop :=
  ∃ f r, p=pair R M f r ∧ R f S ∧ R r E ∧ ExactLevel R M H f i ∧
    RHSWith R M (Prior R M Prev) D E L P B f r

theorem realize_rowEntryAt {n} (H S D E L P : Fin n) (B : Fin 5 → Fin n)
    (i Prev p : Fin n) (ρ : Fin n → A) :
    realize R (rowEntryAt H S D E L P B i Prev p) ρ ↔
      RowEntry R M (ρ H) (ρ S) (ρ D) (ρ E) (ρ L) (ρ P) (ρ ∘ B) (ρ i) (ρ Prev) (ρ p) := by
  simp only [rowEntryAt,RowEntry,realize,realize_pairAt_any R M,realize_exactLevelAt R M,realize_rhsAt R M]
  rfl

def truthStepAt {n} (H S D E L P : Fin n) (B : Fin 5 → Fin n) (i Prev q : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 q.succ)
    (rowEntryAt H.succ S.succ D.succ E.succ L.succ P.succ
      (fun z => (B z).succ) i.succ Prev.succ 0))

def TruthStep (H S D E L P : A) (B : Fin 5 → A) (i Prev q : A) : Prop :=
  ∀ p, R p q ↔ RowEntry R M H S D E L P B i Prev p

theorem realize_truthStepAt {n} (H S D E L P : Fin n) (B : Fin 5 → Fin n)
    (i Prev q : Fin n) (ρ : Fin n → A) :
    realize R (truthStepAt H S D E L P B i Prev q) ρ ↔
      TruthStep R M (ρ H) (ρ S) (ρ D) (ρ E) (ρ L) (ρ P) (ρ ∘ B) (ρ i) (ρ Prev) (ρ q) := by
  simp only [truthStepAt,TruthStep,Axioms.realize_all,Axioms.realize_equiv,
    realize,realize_rowEntryAt R M]
  rfl

theorem truthStep_exists (H S D E L P : A) (B : Fin 5 → A) (i Prev : A) :
    ∃ q, TruthStep R M H S D E L P B i Prev q := by
  let Bpos : Fin 5 → Fin 14 := fun z => ⟨z.val+9,by omega⟩
  let ρ : Fin 13 → A := ![i,Prev,H,S,D,E,L,P,B 0,B 1,B 2,B 3,B 4]
  have h (p : A) := realize_rowEntryAt R M 3 4 5 6 7 8 Bpos 1 2 0 (extend p ρ)
  have eqB (p : A) : extend p ρ ∘ Bpos = B := by
    funext z
    fin_cases z <;> rfl
  obtain ⟨q,hq⟩ := exists_separated_table R M _ _ (product R M S E) (fun p hp => by
    have hm := (h p).1 hp
    obtain ⟨f,r,he,hf,hr,_,_⟩ := hm
    change p=pair R M f r at he
    exact he.symm ▸ (pair_mem_product R M _ _ _ _).2 ⟨hf,hr⟩)
  exact ⟨q,fun p => (hq p).trans ((eqB p) ▸ h p)⟩

theorem truthStep_unique {H S D E L P i Prev q q' : A} {B : Fin 5 → A}
    (h : TruthStep R M H S D E L P B i Prev q)
    (h' : TruthStep R M H S D E L P B i Prev q') : q=q' :=
  ext R M q q' (fun p => (h p).trans (h' p).symm)

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
