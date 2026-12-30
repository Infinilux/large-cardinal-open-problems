import KYOriginal33BoundedBijection
import KYSyntacticSeedMeasure
import KYOriginal33HierarchyBounds

/-! An old well-order on κ can be read inside any transitive rank-critical
target by restricting its image to old pairs. The result does not assume
that the target is closed under arbitrary subsets. -/
namespace KYGroundModel.FiniteRowTransfer

open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF ZFSyntax GroundHS GroundDischarge
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop)

def ClipPair (η p : A) : Prop :=
  ∃ x, R x η ∧ ∃ y, R y η ∧ NativePair R p x y

def clipPairAt {n} (η p : Fin n) : Formula n :=
  be η (be η.succ (pairAt p.succ.succ 1 0))

theorem realize_clipPairAt {n} (η p : Fin n) (ρ : Fin n → A) :
    realize R (clipPairAt η p) ρ ↔ ClipPair R (ρ η) (ρ p) := by
  simp only [clipPairAt,ClipPair,realize_be,realize_pair]
  rfl

def ClipRel (r η s : A) : Prop :=
  ∀ p, R p s ↔ R p r ∧ ClipPair R η p

def clipRelAt {n} (r η s : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 s.succ)
    ((Formula.mem 0 r.succ).and (clipPairAt η.succ 0)))

theorem realize_clipRelAt {n} (r η s : Fin n) (ρ : Fin n → A) :
    realize R (clipRelAt r η s) ρ ↔ ClipRel R (ρ r) (ρ η) (ρ s) := by
  simp only [clipRelAt,ClipRel,Axioms.realize_all,Axioms.realize_equiv,realize,realize_clipPairAt R]
  rfl

variable {D N : A → Prop}

theorem clipPair_scope (tr : Transitive R D) (η p : Subtype D) :
    ClipPair (On R) η p ↔ ClipPair R η.val p.val := by
  constructor
  · rintro ⟨x,hx,y,hy,hp⟩
    exact ⟨x.val,hx,y.val,hy,(pair_subtype_iff tr p x y).1 hp⟩
  · rintro ⟨x,hx,y,hy,hp⟩
    refine ⟨⟨x,tr hx η.property⟩,hx,⟨y,tr hy η.property⟩,hy,?_⟩
    exact (pair_subtype_iff tr p _ _).2 hp

theorem clipRel_scope (tr : Transitive R D) (r η s : Subtype D) :
    ClipRel (On R) r η s ↔ ClipRel R r.val η.val s.val := by
  constructor
  · intro h p
    constructor
    · intro hp
      let p' : Subtype D := ⟨p,tr hp s.property⟩
      exact ⟨((h p').1 hp).1,(clipPair_scope R tr η p').1 ((h p').1 hp).2⟩
    · rintro ⟨hp,hp'⟩
      let p' : Subtype D := ⟨p,tr hp r.property⟩
      exact (h p').2 ⟨hp,(clipPair_scope R tr η p').2 hp'⟩
  · intro h p
    exact (h p.val).trans (Iff.rfl.and (clipPair_scope R tr η p).symm)

variable (M : WModelOfZF R)

include M in
theorem owned_clipRel (r η : A) : ∃ s, ClipRel R r η s := by
  let θ : Def R (ClipPair R η) := ⟨1,clipPairAt 1 0,fun _ => η,fun p =>
    realize_clipPairAt R 1 0 (extend p (fun _ : Fin 1 => η))⟩
  exact ⟨sep R M r θ,fun p => mem_sep R M r θ p⟩

theorem hierarchy_closed_under_subsets {α V a b : A}
    (hα : CodedOrdinal R α) (hV : HierarchyStage R M α V)
    (ha : R a V) (hb : sub R b a) : R b V := by
  obtain ⟨i,Y,hi,hY,hsub⟩ := (hierarchy_stage_equation R M hα hV a).1 ha
  exact (hierarchy_stage_equation R M hα hV b).2 ⟨i,Y,hi,hY,fun x hx => hsub x (hb x hx)⟩

include M in
theorem fragment_pair_fixed (trD : Transitive R D) (trN : Transitive R N)
    (e : Subtype D → Subtype N) (elm : InternalSeed.Elementary (On R) (On R) e)
    (p a b : Subtype D) (h : NativePair R p.val a.val b.val)
    (fixA : (e a).val=a.val) (fixB : (e b).val=b.val) : (e p).val=p.val := by
  let ρ : Fin 3 → Subtype D := ![p,a,b]
  have h0 : realize (On R) (pairAt (0 : Fin 3) 1 2) ρ :=
    (realize_pair (On R) 0 1 2 ρ).2 ((pair_subtype_iff trD p a b).2 h)
  have h1 : NativePair R (e p).val (e a).val (e b).val :=
    (pair_subtype_iff trN (e p) (e a) (e b)).1
      ((realize_pair (On R) 0 1 2 (e ∘ ρ)).1 ((elm _ ρ).2 h0))
  have e₀ := (InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).1 h
  have e₁ := (InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).1 h1
  rw [fixA,fixB] at e₁
  exact e₁.trans e₀.symm

theorem old_bounded_relation_in_rank_target
    (trD : Transitive R D) (trN : Transitive R N)
    (e : Subtype D → Subtype N) (elm : InternalSeed.Elementary (On R) (On R) e)
    (k r : Subtype D) (move : R k.val (e k).val)
    (fix : ∀ a : Subtype D, R a.val k.val → (e a).val=a.val)
    (subD : ∀ a b, D a → sub R b a → D b)
    (pairD : ∀ a b, R a k.val → R b k.val → D (pair R M a b))
    (bounds : ∀ p, R p r.val → ClipPair R k.val p) :
    N r.val := by
  let φ : Formula 2 := ba 0 (.ex (clipRelAt 3 1 0))
  let ρ : Fin 2 → Subtype D := ![k,r]
  have h0 : realize (On R) φ ρ := by
    apply (realize_ba (On R) 0 _ ρ).2
    intro η _
    obtain ⟨s,hs⟩ := owned_clipRel R M r.val η.val
    let s' : Subtype D := ⟨s,subD _ _ r.property (fun p hp => ((hs p).1 hp).1)⟩
    refine ⟨s',?_⟩
    exact (realize_clipRelAt (On R) 3 1 0 (extend s' (extend η ρ))).2
      ((clipRel_scope R trD r η s').2 hs)
  have h1 := (elm φ ρ).2 h0
  let κ : Subtype N := ⟨k.val,trN move (e k).property⟩
  obtain ⟨s,h⟩ := (realize_ba (On R) 0 _ (e ∘ ρ)).1 h1 κ move
  have hs : ClipRel R (e r).val k.val s.val :=
    (clipRel_scope R trN (e r) κ s).1
      ((realize_clipRelAt (On R) 3 1 0 (extend s (extend κ (e ∘ ρ)))).1 h)
  have pairFix {p : A} (hb : ClipPair R k.val p) : ∃ pd : D p, (e ⟨p,pd⟩).val=p := by
    obtain ⟨a,ha,b,hb,hp⟩ := hb
    let a' : Subtype D := ⟨a,trD ha k.property⟩
    let b' : Subtype D := ⟨b,trD hb k.property⟩
    have eq := (InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).1 hp
    have pd : D p := eq.symm ▸ pairD a b ha hb
    exact ⟨pd,fragment_pair_fixed R M trD trN e elm ⟨p,pd⟩ a' b' hp (fix a' ha) (fix b' hb)⟩
  have eq : s.val=r.val := by
    apply ext R M
    intro p
    constructor
    · intro hp
      obtain ⟨hpr,hb⟩ := (hs p).1 hp
      obtain ⟨pd,eP⟩ := pairFix hb
      have he : R (e ⟨p,pd⟩).val (e r).val := by rw [eP]; exact hpr
      exact (InternalSeed.mem_map (On R) (On R) e elm ⟨p,pd⟩ r).1 he
    · intro hp
      have hb := bounds p hp
      obtain ⟨pd,eP⟩ := pairFix hb
      exact (hs p).2 ⟨eP ▸ (InternalSeed.mem_map (On R) (On R) e elm ⟨p,pd⟩ r).2 hp,hb⟩
  exact eq ▸ s.property

#print axioms old_bounded_relation_in_rank_target
end
end KYGroundModel.FiniteRowTransfer
