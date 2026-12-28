import KYSyntacticCodedOrdinal

/-! A portable internal Collection derivation from definable ordinal
rank bounds. The minimization is internal to a separated subset of one
owned ordinal; it is valid even when the ordinals of the source are
externally ill-founded. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel ZFSyntax GroundDischarge
open KYGroundModel.GroundOrbit (relabel realize_relabel)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 520000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def RankAt (rank : Formula 2) (x r : A) : Prop :=
  realize R rank (![x,r] : Fin 2 → A)

/-- A pure definable rank assignment, total and ordinal-valued,
with a model-owned set bounding the lower ranks below every ordinal.
No external well-foundedness and no collection property are assumed. -/
structure RankBounds (rank : Formula 2) : Prop where
  total : ∀ x, ∃ r, RankAt R rank x r
  ordinal : ∀ x r, RankAt R rank x r → CodedOrdinal R r
  bound : ∀ γ, CodedOrdinal R γ → ∃ D, ∀ x r, R r γ → RankAt R rank x r → R x D

def attainedRank {n : ℕ} (rank : Formula 2) (φ : Formula (n+2)) : Formula (n+2) :=
  .ex ((relabel (![0,1] : Fin 2 → Fin (n+3)) rank).and
    (relabel (extend 0 (fun i : Fin (n+1) => i.succ.succ)) φ))

def leastRank {n : ℕ} (rank : Formula 2) (φ : Formula (n+2)) : Formula (n+2) :=
  (attainedRank rank φ).and (Axioms.all (Axioms.imp (.mem 0 1)
    (.not (relabel (extend 0 (fun i : Fin (n+1) => i.succ.succ)) (attainedRank rank φ)))))

theorem realize_attainedRank {n : ℕ} (rank : Formula 2) (φ : Formula (n+2))
    (ρ : Fin n → A) (r x : A) :
    realize R (attainedRank rank φ) (extend r (extend x ρ)) ↔
      ∃ y, RankAt R rank y r ∧ realize R φ (extend y (extend x ρ)) := by
  simp only [attainedRank,realize,realize_relabel,RankAt]
  have h1 (y : A) :
      extend y (extend r (extend x ρ)) ∘ (![0,1] : Fin 2 → Fin (n+3)) = ![y,r] := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  have h2 (y : A) : extend y (extend r (extend x ρ)) ∘
      extend 0 (fun i : Fin (n+1) => i.succ.succ) = extend y (extend x ρ) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  simp only [h1,h2]

theorem realize_leastRank {n : ℕ} (rank : Formula 2) (φ : Formula (n+2))
    (ρ : Fin n → A) (r x : A) :
    realize R (leastRank rank φ) (extend r (extend x ρ)) ↔
      realize R (attainedRank rank φ) (extend r (extend x ρ)) ∧
      ∀ s, R s r → ¬ realize R (attainedRank rank φ) (extend s (extend x ρ)) := by
  simp only [leastRank,realize,Axioms.realize_all,Axioms.realize_imp,realize_relabel]
  have h (s : A) : extend s (extend r (extend x ρ)) ∘
      extend 0 (fun i : Fin (n+1) => i.succ.succ) = extend s (extend x ρ) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  simp only [h]
  rfl

include M in
theorem CodedOrdinal.compare {r s : A} (hr : CodedOrdinal R r) (hs : CodedOrdinal R s) :
    r=s ∨ R r s ∨ R s r := by
  rcases CodedOrdinal.sub_or_sub R M hr hs with h | h
  · rcases CodedOrdinal.eq_or_mem_of_sub R M hr hs h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rcases CodedOrdinal.eq_or_mem_of_sub R M hs hr h with h | h
    · exact .inl h.symm
    · exact .inr (.inr h)

include M in
theorem CodedOrdinal.union_of_ordinals {B : A} (hB : ∀ r, R r B → CodedOrdinal R r) :
    CodedOrdinal R (sUnion R M B) := by
  constructor
  · intro x y hxy hy
    obtain ⟨r,hr,hyr⟩ := (mem_sUnion R M B y).1 hy
    exact (mem_sUnion R M B x).2 ⟨r,hr,(hB r hr).1 x y hxy hyr⟩
  · intro x y hx hy
    obtain ⟨r,hr,hxr⟩ := (mem_sUnion R M B x).1 hx
    obtain ⟨s,hs,hys⟩ := (mem_sUnion R M B y).1 hy
    rcases CodedOrdinal.sub_or_sub R M (hB r hr) (hB s hs) with h | h
    · exact (hB s hs).2 x y (h x hxr) hys
    · exact (hB r hr).2 x y hxr (h y hys)

include M in
theorem exists_unique_leastRank {n : ℕ} {rank : Formula 2} (H : RankBounds R rank)
    (φ : Formula (n+2)) (ρ : Fin n → A) (x : A)
    (hx : ∃ y, realize R φ (extend y (extend x ρ))) :
    ∃! r, realize R (leastRank rank φ) (extend r (extend x ρ)) := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨r,hr⟩ := H.total y
  let test (s : A) := realize R (attainedRank rank φ) (extend s (extend x ρ))
  have htest : test r := (realize_attainedRank R rank φ ρ r x).2 ⟨y,hr,hy⟩
  let p : Def R test := ⟨n+1,attainedRank rank φ,extend x ρ,fun _ => Iff.rfl⟩
  let c := sep R M r p
  have read (s : A) : R s c ↔ R s r ∧ test s := mem_sep R M _ p s
  have ex : ∃ s, test s ∧ ∀ t, R t s → ¬ test t := by
    by_cases h : ∃ s, R s c
    · obtain ⟨s,hs,hmin⟩ := (Axioms.realize_axFoundation R).1 (M _ .foundation) c h
      have hsr := ((read s).1 hs).1
      refine ⟨s,((read s).1 hs).2,?_⟩
      intro t ht ht'
      exact hmin t ht ((read t).2 ⟨(H.ordinal y r hr).1 t s ht hsr,ht'⟩)
    · exact ⟨r,htest,fun s hs ht => h ⟨s,(read s).2 ⟨hs,ht⟩⟩⟩
  obtain ⟨s,hs,hn⟩ := ex
  refine ⟨s,(realize_leastRank R rank φ ρ s x).2 ⟨hs,hn⟩,?_⟩
  intro t ht
  obtain ⟨hAt,hno⟩ := (realize_leastRank R rank φ ρ t x).1 ht
  obtain ⟨u,hu,_⟩ := (realize_attainedRank R rank φ ρ t x).1 hAt
  obtain ⟨v,hv,_⟩ := (realize_attainedRank R rank φ ρ s x).1 hs
  rcases CodedOrdinal.compare R M (H.ordinal u t hu) (H.ordinal v s hv) with e|h|h
  · exact e
  · exact False.elim (hn t h hAt)
  · exact False.elim (hno s h hs)

include M in
theorem collection_of_rank_bounds {n : ℕ} {rank : Formula 2} (H : RankBounds R rank)
    (φ : Formula (n+2)) (ρ : Fin n → A) (a : A) :
    ∃ D, ∀ x, R x a → (∃ y, realize R φ (extend y (extend x ρ))) →
      ∃ y, R y D ∧ realize R φ (extend y (extend x ρ)) := by
  let eligible : Def R (fun x => ∃ y, realize R φ (extend y (extend x ρ))) :=
    ⟨n,.ex φ,ρ,fun _ => Iff.rfl⟩
  let b := sep R M a eligible
  have read (x : A) : R x b ↔ R x a ∧ ∃ y, realize R φ (extend y (extend x ρ)) :=
    mem_sep R M a eligible x
  have hA := (realize_allClose R _).1 (M _ (.replacement (leastRank rank φ))) ρ
  obtain ⟨S,hS⟩ := (realize_axReplacement R (leastRank rank φ) ρ).1 hA b (fun x hx =>
    exists_unique_leastRank R M H φ ρ x ((read x).1 hx).2)
  have hOrd (s : A) (hs : R s S) : CodedOrdinal R s := by
    obtain ⟨x,_,hx⟩ := (hS s).1 hs
    obtain ⟨y,hr,_⟩ := (realize_attainedRank R rank φ ρ s x).1 ((realize_leastRank R rank φ ρ s x).1 hx).1
    exact H.ordinal y s hr
  let u := sUnion R M S
  have hu : CodedOrdinal R u := CodedOrdinal.union_of_ordinals R M hOrd
  let γ := InternalOmega.succ R M u
  have hBound (s : A) (hs : R s S) : R s γ := by
    have h : sub R s u := fun x hx => (mem_sUnion R M S x).2 ⟨s,hs,hx⟩
    exact (InternalOmega.mem_succ R M u s).2
      (CodedOrdinal.eq_or_mem_of_sub R M (hOrd s hs) hu h)
  obtain ⟨D,hD⟩ := H.bound γ (CodedOrdinal.succ R M hu)
  refine ⟨D,fun x hx hw => ?_⟩
  have hb := (read x).2 ⟨hx,hw⟩
  obtain ⟨s,hs,_⟩ := exists_unique_leastRank R M H φ ρ x hw
  have hmem := (hS s).2 ⟨x,hb,hs⟩
  obtain ⟨y,hr,hy⟩ := (realize_attainedRank R rank φ ρ s x).1 ((realize_leastRank R rank φ ρ s x).1 hs).1
  exact ⟨y,hD y s (hBound s hmem) hr,hy⟩

#print axioms exists_unique_leastRank
#print axioms collection_of_rank_bounds
end KaragilaYuan.SyntacticForcingModel.InternalZF
