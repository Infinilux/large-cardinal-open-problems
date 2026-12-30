import KYPortableCohenSwap
import KYPortableSlicePairs
import KYOriginalFiniteSupport

/-! The original finite row-key stabilizers, as a literal incidence table
and not the global initial-block stabilizers of Q4.2. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1250000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M
local notation "entry" => PortableCohen.tuple R M

def RowKeyPool (D B : A) : Prop :=
  ∀ p, R p B ↔ ∃ a i, R a D ∧ R i a ∧ p=pair R M a i

theorem exists_rowKeyPool (D : A) : ∃ B, RowKeyPool R M D B := by
  let φ : Formula 1 := .ex (.ex ((pairAt 2 1 0).and (.mem 0 1)))
  let θ : Def R (fun p => ∃ a i, p=pair R M a i ∧ R i a) :=
    ⟨0,φ,Fin.elim0,fun p => by simp only [φ,realize,realize_pairAt_any R M]; rfl⟩
  let B := sep R M (product R M D (sUnion R M D)) θ
  refine ⟨B,fun p => (mem_sep R M _ θ p).trans ⟨?_,?_⟩⟩
  · rintro ⟨h,a,i,rfl,hi⟩
    exact ⟨a,i,((pair_mem_product R M _ _ _ _).1 h).1,hi,rfl⟩
  · rintro ⟨a,i,ha,hi,rfl⟩
    exact ⟨(pair_mem_product R M _ _ _ _).2 ⟨ha,(mem_sUnion R M _ _).2 ⟨a,ha,hi⟩⟩,
      a,i,rfl,hi⟩

def FixKeys (e g : A) : Prop :=
  ∀ a i j, R (pair R M a i) e → ¬ R (entry a z₀ i j z₀) g

def fixKeysAt {n} (e g z : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.imp (pairMemAt e.succ.succ 1 0)
    (.not (.ex (PriorEastonConditions.hasTupleAt g.succ.succ.succ 2 z.succ.succ.succ 1 0 z.succ.succ.succ)))))

theorem realize_fixKeysAt {n} (e g z : Fin n) (ρ : Fin n → A) (hz : ρ z=z₀) :
    realize R (fixKeysAt e g z) ρ ↔ FixKeys R M (ρ e) (ρ g) := by
  simp only [fixKeysAt,FixKeys,Axioms.realize_all,Axioms.realize_imp,realize,
    realize_pairMemAt_any R M,PortableCohen.realize_hasTupleAt R M]
  change (∀ a i, R (pair R M a i) (ρ e) →
    ¬ ∃ j, R (entry a (ρ z) i j (ρ z)) (ρ g)) ↔ _
  rw [hz]
  constructor
  · intro h a i j hi hj
    exact h a i hi ⟨j,hj⟩
  · rintro h a i hi ⟨j,hj⟩
    exact h a i j hi hj

def OriginalIncidence (I G Inc : A) : Prop :=
  ∀ e g, R (pair R M e g) Inc ↔ R e I ∧ R g G ∧ FixKeys R M e g

theorem exists_original_incidence (I G : A) : ∃ Inc, OriginalIncidence R M I G Inc := by
  let φ : Formula 2 := .ex (.ex ((pairAt 2 1 0).and (fixKeysAt 1 0 3)))
  let θ : Def R (fun p => ∃ e g, p=pair R M e g ∧ FixKeys R M e g) :=
    ⟨1,φ,fun _ => z₀,fun p => by
      simp only [φ,realize,realize_pairAt_any R M]
      exact exists_congr (fun e => exists_congr (fun g => Iff.rfl.and
        (realize_fixKeysAt R M 1 0 3 (extend g (extend e (extend p (fun _ => z₀)))) rfl)))⟩
  let Inc := sep R M (product R M I G) θ
  refine ⟨Inc,fun e g => (mem_sep R M _ θ _).trans ⟨?_,?_⟩⟩
  · rintro ⟨h,e',g',eq,hfix⟩
    obtain ⟨rfl,rfl⟩ := pair_inj R M eq
    obtain ⟨he,hg⟩ := (pair_mem_product R M _ _ _ _).1 h
    exact ⟨he,hg,hfix⟩
  · rintro ⟨he,hg,hfix⟩
    exact ⟨(pair_mem_product R M _ _ _ _).2 ⟨he,hg⟩,e,g,rfl,hfix⟩

def supportUnionAt {n} (x y z : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 z.succ)
    (Axioms.disj (.mem 0 x.succ) (.mem 0 y.succ)))

theorem realize_supportUnionAt {n} (x y z : Fin n) (ρ : Fin n → A) :
    realize R (supportUnionAt x y z) ρ ↔ ρ z=union R M (ρ x) (ρ y) := by
  simp only [supportUnionAt,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,realize]
  change (∀ p, R p (ρ z) ↔ R p (ρ x) ∨ R p (ρ y)) ↔ _
  exact ⟨fun h => ext R M _ _ (fun p => (h p).trans (mem_union R M _ _ _).symm),
    fun e p => e.symm ▸ mem_union R M _ _ p⟩

theorem finite_support_union {B e f : A} (he : FiniteSupport R M B e)
    (hf : FiniteSupport R M B f) : FiniteSupport R M B (union R M e f) := by
  let φ : Formula 4 := .ex ((supportUnionAt 1 2 0).and (finiteSupportAt 3 0 4))
  let θ : Def R (fun m => FiniteSupport R M B (union R M m f)) :=
    ⟨3,φ,![f,B,z₀],fun m => by
      have read (s : A) : realize R (finiteSupportAt (n:=5) 3 0 4)
          (extend s (extend m ![f,B,z₀])) ↔ FiniteSupport R M B s :=
        realize_finiteSupportAt R M 3 0 4 _ rfl
      simp only [φ,realize,realize_supportUnionAt R M]
      change (∃ s, s=union R M m f ∧
        realize R (finiteSupportAt (n:=5) 3 0 4) (extend s (extend m ![f,B,z₀]))) ↔ _
      simp only [read]
      exact ⟨fun ⟨s,e,h⟩ => e ▸ h,fun h => ⟨union R M m f,rfl,h⟩⟩⟩
  refine finite_induct R M (P:=fun m => FiniteSupport R M B (union R M m f)) θ ?_ ?_ he
  · have eq : union R M z₀ f=f := ext R M _ _ (fun p =>
      (mem_union R M _ _ _).trans ⟨fun h => h.elim
        (fun hp => (InternalOmega.not_mem_zero R M p hp).elim) id,Or.inr⟩)
    exact eq.symm ▸ hf
  · intro m x _ hm hx
    have eq : union R M (insertOne R M x m) f =
        insertOne R M x (union R M m f) := by
      apply ext R M
      intro p
      simp only [mem_union R M,mem_insertOne R M,or_assoc]
    exact eq.symm ▸ finite_insert R M hm hx

theorem original_meet_supports {B I G Inc : A}
    (hI : ∀ e, R e I ↔ FiniteSupport R M B e)
    (inc : OriginalIncidence R M I G Inc) :
    PortableSlice.MeetSupports R M G I Inc := by
  intro e f he hf
  let s := union R M e f
  have hs := (hI s).2 (finite_support_union R M ((hI e).1 he) ((hI f).1 hf))
  refine ⟨s,hs,fun g hg hInc => ?_⟩
  have fixed' := ((inc s g).1 hInc).2.2
  exact ⟨(inc e g).2 ⟨he,hg,fun a i j h => fixed' a i j ((mem_union R M _ _ _).2 (.inl h))⟩,
    (inc f g).2 ⟨hf,hg,fun a i j h => fixed' a i j ((mem_union R M _ _ _).2 (.inr h))⟩⟩

theorem original_singleton_support {D B I : A} (keys : RowKeyPool R M D B)
    (hI : ∀ e, R e I ↔ FiniteSupport R M B e) {a i : A} (ha : R a D) (hi : R i a) :
    R (single R M (pair R M a i)) I := by
  have e : insertOne R M (pair R M a i) z₀ = single R M (pair R M a i) := by
    refine ext R M _ _ (fun p => (mem_insertOne R M _ _ p).trans ?_)
    rw [mem_single R M]
    exact ⟨fun h => h.elim id (fun z => (InternalOmega.not_mem_zero R M p z).elim),Or.inl⟩
  exact e ▸ (hI _).2 (finite_insert R M (finite_zero R M B) ((keys _).2 ⟨a,i,ha,hi,rfl⟩))

theorem above_support_swap_incident {D K B I G Inc m : A}
    (hK : CodedOrdinal R K) (hKne : ∃ b, R b K)
    (subD : sub R D K) (keys : RowKeyPool R M D B)
    (hI : ∀ e, R e I ↔ FiniteSupport R M B e)
    (inc : OriginalIncidence R M I G Inc) (hm : R m I) :
    ∃ b, R b K ∧ ∀ a, R a D → R b a → ∀ ξ ζ,
      R (PortableCohen.literalSwap R M a z₀ ξ ζ z₀) G →
      R (pair R M m (PortableCohen.literalSwap R M a z₀ ξ ζ z₀)) Inc := by
  have keyBound (p : A) (hp : R p B) : ∃ a ξ, p=pair R M a ξ ∧ R a K := by
    obtain ⟨a,ξ,ha,_,e⟩ := (keys p).1 hp
    exact ⟨a,ξ,e,subD a ha⟩
  obtain ⟨b,hb,hBound⟩ := finite_support_bounded R M hK hKne keyBound ((hI m).1 hm)
  refine ⟨b,hb,fun a ha hba ξ ζ hg => (inc _ _).2 ⟨hm,hg,?_⟩⟩
  intro s i j hs hMove
  have hsa := ((PortableCohen.literalSwap_iff R M a z₀ ξ ζ z₀ s z₀ i j z₀).1 hMove).1
  obtain ⟨s',i',eq,hle⟩ := hBound _ hs
  obtain ⟨e,_⟩ := pair_inj R M eq
  have hab : a=b ∨ R a b := hsa ▸ e.symm ▸ hle
  exact hab.elim
    (fun e => setWF_noSelf R M (membership_setWF R M K) hb (e ▸ hba))
    (fun h => setWF_noSwap R M (membership_setWF R M K) hb (subD a ha) hba h)

#print axioms exists_rowKeyPool
#print axioms exists_original_incidence
#print axioms original_meet_supports
#print axioms above_support_swap_incident
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

