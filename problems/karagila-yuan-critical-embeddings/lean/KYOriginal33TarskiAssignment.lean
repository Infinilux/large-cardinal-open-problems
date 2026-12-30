import KYOriginal33TarskiNodes
import KYTarskiCorrelation

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open UltrapowerSentence (boundedAll boundedEx poolAt)
open TarskiAssignment (assignmentBookAt prependAt lookupTableAt lookupEntryAt pushTableAt pushEntryAt)
open TarskiCorrelation (matchAt corrEntryAt correlationAt)
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

abbrev Value (D : A) := {x : A // R x D}
abbrev Env (E : A) := {x : A // R x E}

def RawPrepend (D r a t : A) : Prop :=
  ∀ i, R i (omega R M) → ∀ x, R x D → (Edge R M t i x ↔ Shift R M r a i x)

theorem realize_native_prepend {n} (ω D z r a t : Fin n) (ρ : Fin n → A)
    (hω : ρ ω=omega R M) (hz : ρ z=zero R M) :
    realize R (prependAt ω D z r a t) ρ ↔ RawPrepend R M (ρ D) (ρ r) (ρ a) (ρ t) := by
  simp only [prependAt,boundedAll,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,
    realize_pairMemAt_any R M,realize,RawPrepend]
  rw [← hω]
  refine forall_congr' (fun i => imp_congr_right (fun _ => forall_congr' (fun x =>
    imp_congr_right (fun _ => iff_congr Iff.rfl ?_))))
  exact realize_shift R M ω.succ.succ z.succ.succ r.succ.succ a.succ.succ 1 0
    (extend x (extend i ρ)) hω hz

structure Assignment (D E L P : A) : Prop where
  pool : ∀ r, R r E ↔ FunctionCode R M r (omega R M) D
  lookup : ∀ p, R p L ↔ ∃ r, R r E ∧ ∃ i, R i (omega R M) ∧ ∃ x, R x D ∧
    p=pair R M r (pair R M i x) ∧ Edge R M r i x
  push : ∀ p, R p P ↔ ∃ r, R r E ∧ ∃ a, R a D ∧ ∃ t, R t E ∧
    p=pair R M r (pair R M a t) ∧ RawPrepend R M D r a t

theorem assignment_of_realize {n} (ω D z E L P : Fin n) (ρ : Fin n → A)
    (hω : ρ ω=omega R M) (hz : ρ z=zero R M)
    (h : realize R (assignmentBookAt ω D z E L P) ρ) : Assignment R M (ρ D) (ρ E) (ρ L) (ρ P) := by
  change realize R (poolAt ω D E) ρ ∧ realize R (lookupTableAt L E ω D) ρ ∧
    realize R (pushTableAt P E ω D z) ρ at h
  rcases h with ⟨hP,hL,hT⟩
  refine ⟨?_,?_,?_⟩
  · simp only [poolAt,Axioms.realize_all,Axioms.realize_equiv,realize,
      realize_arrowAt_any R M] at hP
    rw [← hω]
    exact hP
  · simp only [lookupTableAt,lookupEntryAt,Axioms.realize_all,Axioms.realize_equiv,
      boundedEx,realize,realize_native_double R M,realize_pairMemAt_any R M] at hL
    rw [← hω]
    exact hL
  · simp only [pushTableAt,pushEntryAt,Axioms.realize_all,Axioms.realize_equiv,
      boundedEx,realize,realize_native_double R M] at hT
    intro p
    change ∀ p, R p (ρ P) ↔ ∃ r, R r (ρ E) ∧ ∃ a, R a (ρ D) ∧ ∃ t, R t (ρ E) ∧
      p = pair R M r (pair R M a t) ∧ realize R
        (prependAt ω.succ.succ.succ.succ D.succ.succ.succ.succ z.succ.succ.succ.succ 2 1 0)
        (extend t (extend a (extend r (extend p ρ)))) at hT
    rw [hT]
    refine exists_congr (fun r => and_congr_right (fun _ => exists_congr (fun a =>
      and_congr_right (fun _ => exists_congr (fun t => and_congr_right (fun _ =>
        and_congr_right (fun _ => ?_)))))))
    exact realize_native_prepend R M _ _ _ _ _ _ _ hω hz

variable {D E₀ L P : A}

noncomputable def get (B : Assignment R M D E₀ L P)
    (r : Env R E₀) (i : ℕ) : Value R D :=
  let w := ((B.pool r.val).1 r.property).total _ (numeral_mem_omega R M i)
  ⟨w.choose,w.choose_spec.1⟩

theorem get_edge (B : Assignment R M D E₀ L P) (r : Env R E₀) (i : ℕ) :
    Edge R M r.val (numeral R M i) (get R M B r i).val :=
  (((B.pool r.val).1 r.property).total _ (numeral_mem_omega R M i)).choose_spec.2

theorem get_edge_iff (B : Assignment R M D E₀ L P) (r : Env R E₀) (i : ℕ) (a : A) :
    Edge R M r.val (numeral R M i) a ↔ a=(get R M B r i).val :=
  ⟨fun h => ((B.pool r.val).1 r.property).single _ _ _ h (get_edge R M B r i),
    fun h => h.symm ▸ get_edge R M B r i⟩

theorem lookup_of_assignment (B : Assignment R M D E₀ L P) (r : Env R E₀) (i : ℕ) (a : A) :
    Triple R M L r.val (numeral R M i) a ↔ a=(get R M B r i).val := by
  change R (pair R M r.val (pair R M (numeral R M i) a)) L ↔ _
  rw [B.lookup]
  constructor
  · rintro ⟨r',_,j,_,b,_,he,hb⟩
    obtain ⟨hr,hj⟩ := pair_inj R M he
    obtain ⟨hij,hab⟩ := pair_inj R M hj
    subst r' j b
    exact (get_edge_iff R M B r i a).1 hb
  · intro ha
    subst a
    exact ⟨r.val,r.property,_,numeral_mem_omega R M i,_,(get R M B r i).property,rfl,
      get_edge R M B r i⟩

theorem function_ext {D r t : A} (hr : FunctionCode R M r (omega R M) D)
    (ht : FunctionCode R M t (omega R M) D)
    (he : ∀ i x, R i (omega R M) → R x D → (Edge R M r i x ↔ Edge R M t i x)) : r=t := by
  apply ext R M
  intro p
  constructor
  · intro hp
    obtain ⟨i,x,hi,hx,rfl⟩ := hr.entries p hp
    exact (he i x hi hx).1 hp
  · intro hp
    obtain ⟨i,x,hi,hx,rfl⟩ := ht.entries p hp
    exact (he i x hi hx).2 hp

noncomputable def push (B : Assignment R M D E₀ L P)
    (a : Value R D) (r : Env R E₀) : Env R E₀ :=
  let w := exists_shift R M ((B.pool r.val).1 r.property) a.property
  ⟨w.choose,(B.pool w.choose).2 w.choose_spec.1⟩

theorem push_spec (B : Assignment R M D E₀ L P) (a : Value R D) (r : Env R E₀) :
    RawPrepend R M D r.val a.val (push R M B a r).val := by
  intro i hi x hx
  exact ((exists_shift R M ((B.pool r.val).1 r.property) a.property).choose_spec.2 i x hi).trans
    (and_iff_right hx)

theorem push_of_assignment (B : Assignment R M D E₀ L P)
    (r : Env R E₀) (a : Value R D) (t : Env R E₀) :
    Triple R M P r.val a.val t.val ↔ t=push R M B a r := by
  change R (pair R M r.val (pair R M a.val t.val)) P ↔ _
  rw [B.push]
  constructor
  · rintro ⟨r',_,a',_,t',_,he,hp⟩
    obtain ⟨hr,hp'⟩ := pair_inj R M he
    obtain ⟨ha,ht⟩ := pair_inj R M hp'
    subst r' a' t'
    apply Subtype.ext
    exact function_ext R M ((B.pool t.val).1 t.property)
      ((B.pool _).1 (push R M B a r).property)
      (fun i x hi hx => (hp i hi x hx).trans ((push_spec R M B a r i hi x hx).symm))
  · intro ht
    subst t
    exact ⟨_,r.property,_,a.property,_,(push R M B a r).property,rfl,push_spec R M B a r⟩

theorem get_push_zero (B : Assignment R M D E₀ L P) (a : Value R D) (r : Env R E₀) :
    get R M B (push R M B a r) 0 = a := by
  apply Subtype.ext
  exact (shift_zero R M _ _ _).1 ((push_spec R M B a r _ (numeral_mem_omega R M 0) _
    (get R M B (push R M B a r) 0).property).1 (get_edge R M B _ 0))

theorem get_push_succ (B : Assignment R M D E₀ L P)
    (a : Value R D) (r : Env R E₀) (i : ℕ) :
    get R M B (push R M B a r) (i+1) = get R M B r i := by
  apply Subtype.ext
  exact (get_edge_iff R M B r i _).1 ((shift_succ R M _ _ _ _ (numeral_mem_omega R M i)).1
    ((push_spec R M B a r _ (numeral_mem_omega R M (i+1)) _
      (get R M B (push R M B a r) (i+1)).property).1 (get_edge R M B _ (i+1))))

def Matching (D N g r s : A) : Prop :=
  ∀ i, R i (omega R M) → ∃ x, R x D ∧ ∃ y, R y N ∧
    Edge R M r i x ∧ Edge R M s i y ∧ Edge R M g x y

theorem realization_correlation {n} (K ω D N E₀ F g : Fin n) (ρ : Fin n → A)
    (hω : ρ ω=omega R M) (h : realize R (correlationAt K ω D N E₀ F g) ρ)
    {r s : A} (hr : R r (ρ E₀)) (hs : R s (ρ F))
    (hm : Matching R M (ρ D) (ρ N) (ρ g) r s) : Edge R M (ρ K) r s := by
  simp only [correlationAt,corrEntryAt,matchAt,Axioms.realize_all,Axioms.realize_equiv,
    Axioms.realize_imp,boundedEx,boundedAll,realize,realize_pairAt_any R M,
    realize_pairMemAt_any R M] at h
  apply (h _).2
  refine ⟨r,hr,s,hs,rfl,?_⟩
  change ∀ i, R i (ρ ω) → ∃ x, R x (ρ D) ∧ ∃ y, R y (ρ N) ∧
    Edge R M r i x ∧ Edge R M s i y ∧ Edge R M (ρ g) x y
  rw [hω]
  exact hm

theorem paired_push {N F J Q g : A}
    (B : Assignment R M D E₀ L P) (C : Assignment R M N F J Q)
    {a : Value R D} {b : Value R N} (he : Edge R M g a.val b.val)
    {r : Env R E₀} {s : Env R F} (hm : Matching R M D N g r.val s.val) :
    Matching R M D N g (push R M B a r).val (push R M C b s).val := by
  intro i hi
  rcases omega_zero_or_succ R M hi with e|⟨j,hj,e⟩
  · subst i
    exact ⟨a.val,a.property,b.val,b.property,
      (push_spec R M B a r _ hi _ a.property).2 ((shift_zero R M _ _ _).2 rfl),
      (push_spec R M C b s _ hi _ b.property).2 ((shift_zero R M _ _ _).2 rfl),he⟩
  · subst i
    obtain ⟨x,hx,y,hy,ex,ey,eg⟩ := hm j hj
    exact ⟨x,hx,y,hy,(push_spec R M B a r _ hi _ hx).2 ((shift_succ R M _ _ _ _ hj).2 ex),
      (push_spec R M C b s _ hi _ hy).2 ((shift_succ R M _ _ _ _ hj).2 ey),eg⟩

theorem cover_matching {N F J Q g : A}
    (B : Assignment R M D E₀ L P) (C : Assignment R M N F J Q)
    (a₀ : Value R D) (e : Value R D → Value R N)
    (he : ∀ x, Edge R M g x.val (e x).val) {n} (ρ : Fin n → Value R D) :
    ∃ r : Env R E₀, ∃ s : Env R F, Matching R M D N g r.val s.val ∧
      (∀ i, get R M B r i.val=ρ i) ∧ (∀ i, get R M C s i.val=e (ρ i)) := by
  induction n with
  | zero =>
    obtain ⟨r,hr,hR⟩ := exists_constant R M a₀.property
    obtain ⟨s,hs,hS⟩ := exists_constant R M (e a₀).property
    exact ⟨⟨r,(B.pool r).2 hr⟩,⟨s,(C.pool s).2 hs⟩,
      (fun i hi => ⟨_,a₀.property,_,(e a₀).property,(hR _ _).2 ⟨hi,rfl⟩,
        (hS _ _).2 ⟨hi,rfl⟩,he a₀⟩),fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨r,s,hm,hr,hs⟩ := ih (fun i => ρ i.succ)
    refine ⟨push R M B (ρ 0) r,push R M C (e (ρ 0)) s,
      paired_push R M B C (he (ρ 0)) hm,?_,?_⟩
    · intro i
      exact Fin.cases (get_push_zero R M B _ _) (fun j =>
        (get_push_succ R M B _ _ _).trans (hr j)) i
    · intro i
      exact Fin.cases (get_push_zero R M C _ _) (fun j =>
        (get_push_succ R M C _ _ _).trans (hs j)) i

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
