import KYSyntacticSeedMeasure
import KYSyntacticCodedOrdinal
import KYOriginalEastonPool

/-! Internally finite support sets for the ordinary Easton symmetric
system of §3. This definition uses the standard inductive
characterization of finite sets, not external finiteness of the model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open UltrapowerSentence (boundedAll boundedEx)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def insertOne (x e : A) := union R M (single R M x) e
local notation "z₀" => InternalOmega.zero R M

theorem mem_insertOne (x e p : A) : R p (insertOne R M x e) ↔ p=x ∨ R p e :=
  (mem_union R M _ _ _).trans ((mem_single R M _ _).or Iff.rfl)

def insertOneAt {n} (f x e : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 f.succ)
    (Axioms.disj (.eq 0 x.succ) (.mem 0 e.succ)))

theorem realize_insertOneAt {n} (f x e : Fin n) (ρ : Fin n → A) :
    realize R (insertOneAt f x e) ρ ↔ ρ f=insertOne R M (ρ x) (ρ e) := by
  simp only [insertOneAt,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,realize]
  change (∀ p, R p (ρ f) ↔ p=ρ x ∨ R p (ρ e)) ↔ _
  exact ⟨fun h => ext R M _ _ (fun p => (h p).trans (mem_insertOne R M _ _ _).symm),
    fun h p => h.symm ▸ mem_insertOne R M _ _ p⟩

def ClosedFamily (B C : A) : Prop :=
  R z₀ C ∧ ∀ e, R e C → ∀ x, R x B → R (insertOne R M x e) C

def closedFamilyAt {n} (B C z : Fin n) : Formula n :=
  (Formula.mem z C).and (boundedAll C (boundedAll B.succ
    (boundedEx C.succ.succ (insertOneAt 0 1 2))))

theorem realize_closedFamilyAt {n} (B C z : Fin n) (ρ : Fin n → A)
    (hz : ρ z=z₀) : realize R (closedFamilyAt B C z) ρ ↔ ClosedFamily R M (ρ B) (ρ C) := by
  simp only [closedFamilyAt,realize_boundedAll_any,realize_boundedEx_any,
    realize,realize_insertOneAt R M]
  change (R (ρ z) (ρ C) ∧ ∀ e, R e (ρ C) → ∀ x, R x (ρ B) →
    ∃ f, R f (ρ C) ∧ f=insertOne R M x e) ↔ _
  rw [hz]
  exact ⟨fun ⟨h,hc⟩ => ⟨h,fun e he x hx => by
      obtain ⟨f,hf,rfl⟩ := hc e he x hx
      exact hf⟩,
    fun ⟨h,hc⟩ => ⟨h,fun e he x hx => ⟨_,hc e he x hx,rfl⟩⟩⟩

def FiniteSupport (B e : A) : Prop :=
  sub R e B ∧ ∀ C, ClosedFamily R M B C → R e C

def finiteSupportAt {n} (B e z : Fin n) : Formula n :=
  (FiniteRowTransfer.subsetAt e B).and (Axioms.all (Axioms.imp
    (closedFamilyAt B.succ 0 z.succ) (.mem e.succ 0)))

theorem realize_finiteSupportAt {n} (B e z : Fin n) (ρ : Fin n → A)
    (hz : ρ z=z₀) : realize R (finiteSupportAt B e z) ρ ↔ FiniteSupport R M (ρ B) (ρ e) := by
  simp only [finiteSupportAt,FiniteSupport,realize,FiniteRowTransfer.realize_subset,
    Axioms.realize_imp,Axioms.realize_all]
  change ((∀ x, R x (ρ e) → R x (ρ B)) ∧ ∀ C,
    realize R (closedFamilyAt B.succ 0 z.succ) (extend C ρ) → R (ρ e) C) ↔ _
  exact and_congr Iff.rfl ⟨fun h C hC => h C
    ((realize_closedFamilyAt R M B.succ 0 z.succ (extend C ρ) hz).2 hC),
    fun h C hC => h C ((realize_closedFamilyAt R M B.succ 0 z.succ (extend C ρ) hz).1 hC)⟩

theorem exists_finiteSupportPool (B : A) : ∃ I, ∀ e, R e I ↔ FiniteSupport R M B e := by
  let θ : Def R (FiniteSupport R M B) :=
    ⟨2,finiteSupportAt 1 0 2,![B,z₀],fun e => realize_finiteSupportAt R M 1 0 2 (extend e ![B,z₀]) rfl⟩
  refine ⟨sep R M (power R M B) θ,fun e => (mem_sep R M _ θ e).trans ?_⟩
  exact ⟨And.right,fun h => ⟨(mem_power R M B e).2 h.1,h⟩⟩

theorem finite_zero (B : A) : FiniteSupport R M B z₀ :=
  ⟨fun x hx => (InternalOmega.not_mem_zero R M x hx).elim,fun _ h => h.1⟩

theorem finite_insert {B e x : A} (he : FiniteSupport R M B e) (hx : R x B) :
    FiniteSupport R M B (insertOne R M x e) :=
  ⟨fun p hp => ((mem_insertOne R M _ _ _).1 hp).elim (fun h => h.symm ▸ hx) (he.1 p),
    fun C hc => hc.2 e (he.2 C hc) x hx⟩

theorem finite_induct {B e : A} {P : A → Prop} (hdef : Def R P)
    (hzero : P z₀)
    (hinsert : ∀ m x, sub R m B → P m → R x B → P (insertOne R M x m))
    (he : FiniteSupport R M B e) : P e := by
  let C := sep R M (power R M B) hdef
  have read (m : A) : R m C ↔ sub R m B ∧ P m :=
    (mem_sep R M _ hdef m).trans ((mem_power R M B m).and Iff.rfl)
  have closed : ClosedFamily R M B C := by
    refine ⟨(read z₀).2 ⟨(finite_zero R M B).1,hzero⟩,?_⟩
    intro m hm x hx
    obtain ⟨hs,hP⟩ := (read m).1 hm
    exact (read _).2 ⟨fun p hp => ((mem_insertOne R M _ _ _).1 hp).elim
      (fun ex => ex.symm ▸ hx) (hs p),hinsert m x hs hP hx⟩
  exact ((read e).1 (he.2 C closed)).2

def BoundKeys (K e : A) : Prop :=
  ∃ b, R b K ∧ ∀ p, R p e → ∃ a ξ, p=pair R M a ξ ∧ (a=b ∨ R a b)

private def boundKeysAt {n} (K e : Fin n) : Formula n :=
  boundedEx K (boundedAll e.succ (.ex (.ex
    ((pairAt 2 1 0).and (Axioms.disj (.eq 1 3) (.mem 1 3))))))

theorem realize_boundKeysAt {n} (K e : Fin n) (ρ : Fin n → A) :
    realize R (boundKeysAt K e) ρ ↔ BoundKeys R M (ρ K) (ρ e) := by
  simp only [boundKeysAt,BoundKeys,realize_boundedAll_any,realize_boundedEx_any,
    Axioms.realize_disj,realize,realize_pairAt_any R M]
  rfl

theorem finite_support_bounded {K B e : A} (hK : CodedOrdinal R K) (hKne : ∃ b, R b K)
    (keys : ∀ p, R p B → ∃ a ξ, p=pair R M a ξ ∧ R a K)
    (he : FiniteSupport R M B e) : BoundKeys R M K e := by
  let θ : Def R (BoundKeys R M K) :=
    ⟨1,boundKeysAt 1 0,fun _ => K,fun e => realize_boundKeysAt R M 1 0 (extend e (fun _ => K))⟩
  refine finite_induct R M θ ?_ ?_ he
  · obtain ⟨b,hb⟩ := hKne
    exact ⟨b,hb,fun p hp => (InternalOmega.not_mem_zero R M p hp).elim⟩
  · intro m p _ hM hp
    obtain ⟨b,hb,hm⟩ := hM
    obtain ⟨a,ξ,rfl,ha⟩ := keys p hp
    have maxBound : ∃ c, R c K ∧ (a=c ∨ R a c) ∧ (b=c ∨ R b c) := by
      rcases hK.2 a b ha hb with eq|lt|gt
      · exact ⟨b,hb,.inl eq,.inl rfl⟩
      · exact ⟨b,hb,.inr lt,.inl rfl⟩
      · exact ⟨a,ha,.inl rfl,.inr gt⟩
    obtain ⟨c,hc,ac,bc⟩ := maxBound
    refine ⟨c,hc,fun q hq => ?_⟩
    rcases (mem_insertOne R M _ _ _).1 hq with eq|hq
    · exact ⟨a,ξ,eq,ac⟩
    · obtain ⟨s,j,rfl,sb⟩ := hm q hq
      have hOrd := CodedOrdinal.member R M hK hc
      refine ⟨s,j,rfl,?_⟩
      rcases bc with eq|bc
      · exact eq ▸ sb
      · exact .inr (sb.elim (fun e => e.symm ▸ bc) (fun h => hOrd.1 _ _ h bc))

#print axioms exists_finiteSupportPool
#print axioms finite_support_bounded
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

