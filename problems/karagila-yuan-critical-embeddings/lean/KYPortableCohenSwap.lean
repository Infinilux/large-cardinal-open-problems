import KYPortableChoiceForcing

set_option Elab.async false
set_option maxHeartbeats 2700000

/-! The literal two-row transposition and opposing-bit common
extension in an arbitrary membership structure. Cardinal freshness
and admissibility of the actual Easton merges are separate hypotheses,
not part of a semantic no-choice premise. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundDischarge
open PortableMove
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem tuple_inj {a n ξ δ b a' n' ξ' δ' b' : A}
    (h : tuple R M a n ξ δ b=tuple R M a' n' ξ' δ' b') :
    a=a' ∧ n=n' ∧ ξ=ξ' ∧ δ=δ' ∧ b=b' := by
  obtain ⟨ha,h⟩ := pair_inj R M h
  obtain ⟨hn,h⟩ := pair_inj R M h
  obtain ⟨hξ,h⟩ := pair_inj R M h
  obtain ⟨hδ,hb⟩ := pair_inj R M h
  exact ⟨ha,hn,hξ,hδ,hb⟩

def literalSwap (a n ξ ζ zero : A) : A :=
  upair R M (tuple R M a n ξ ζ zero) (tuple R M a n ζ ξ zero)

theorem literalSwap_iff (a n ξ ζ zero s k i j b : A) :
    R (tuple R M s k i j b) (literalSwap R M a n ξ ζ zero) ↔
      s=a ∧ k=n ∧ b=zero ∧ ((i=ξ ∧ j=ζ) ∨ (i=ζ ∧ j=ξ)) := by
  rw [literalSwap,mem_upair R M]
  constructor
  · rintro (h|h)
    · obtain ⟨ha,hn,hξ,hζ,hb⟩ := tuple_inj R M h
      exact ⟨ha,hn,hb,.inl ⟨hξ,hζ⟩⟩
    · obtain ⟨ha,hn,hζ,hξ,hb⟩ := tuple_inj R M h
      exact ⟨ha,hn,hb,.inr ⟨hζ,hξ⟩⟩
  · rintro ⟨ha,hn,hb,⟨hξ,hζ⟩|⟨hζ,hξ⟩⟩
    · exact .inl (by rw [ha,hn,hb,hξ,hζ])
    · exact .inr (by rw [ha,hn,hb,hζ,hξ])

def swappedRow (a n ξ ζ s k i : A) : A :=
  if s=a ∧ k=n then if i=ξ then ζ else if i=ζ then ξ else i else i

theorem swappedRow_involutive {a n ξ ζ : A} (hne : ξ≠ζ) (s k : A) :
    Function.Involutive (swappedRow a n ξ ζ s k) := by
  intro i
  by_cases h : s=a ∧ k=n
  · by_cases hξ : i=ξ
    · subst i
      simp [swappedRow,h,hne.symm]
    · by_cases hζ : i=ζ
      · subst i
        simp [swappedRow,h,hne.symm]
      · simp [swappedRow,h,hξ,hζ]
  · simp [swappedRow,h]

def FreshRow (p a n ζ : A) : Prop := ∀ d b, ¬ R (tuple R M a n ζ d b) p
def FreshColumn (p a δ : A) : Prop := ∀ n ξ b, ¬ R (tuple R M a n ξ δ b) p
def BitImage (a n ξ ζ p q : A) : Prop :=
  ∀ s k i d b, R (tuple R M s k i d b) q ↔ R (tuple R M s k (swappedRow a n ξ ζ s k i) d b) p

def Agrees (p q : A) : Prop :=
  ∀ a n ξ δ b b', R (tuple R M a n ξ δ b) p → R (tuple R M a n ξ δ b') q → b=b'

def CompatibleMerge (Q : A) : Prop :=
  ∀ p q, R p Q → R q Q → Agrees R M p q → R (union R M p q) Q

def writeOpposite (a n ξ ζ δ one zero : A) : A :=
  upair R M (tuple R M a n ξ δ one) (tuple R M a n ζ δ zero)

theorem swap_image_agrees {Q p q a n ξ ζ : A}
    (fn : ConditionsFunctional R M Q) (hP : R p Q)
    (fresh : FreshRow R M p a n ζ) (img : BitImage R M a n ξ ζ p q) :
    Agrees R M p q := by
  intro s k i d b b' hb hb'
  have hv := (img s k i d b').mp hb'
  by_cases localKey : s=a ∧ k=n
  · obtain ⟨hs,hk⟩ := localKey
    subst s
    subst k
    by_cases hi : i=ξ
    · subst i
      have hζ : R (tuple R M a n ζ d b') p := by simpa only [swappedRow,true_and,↓reduceIte] using hv
      exact (fresh d b' hζ).elim
    · by_cases hj : i=ζ
      · subst i
        exact (fresh d b hb).elim
      · have he : R (tuple R M a n i d b') p := by simpa [swappedRow,hi,hj] using hv
        exact fn p hP a n i d b b' hb he
  · have he : R (tuple R M s k i d b') p := by simpa [swappedRow,localKey] using hv
    exact fn p hP s k i d b b' hb he

theorem swap_preserves_fresh_column {p q a n ξ ζ δ : A}
    (img : BitImage R M a n ξ ζ p q) (fresh : FreshColumn R M p a δ) :
    FreshColumn R M q a δ :=
  fun k i b h => fresh k (swappedRow a n ξ ζ a k i) b ((img a k i δ b).mp h)

theorem agree_write_of_fresh_column {s a n ξ ζ δ one zero : A}
    (fresh : FreshColumn R M s a δ) :
    Agrees R M s (writeOpposite R M a n ξ ζ δ one zero) := by
  intro a' n' i d b b' h h'
  rcases (mem_upair R M _ _ _).mp h' with eq|eq <;>
    obtain ⟨ea,en,_,ed,_⟩ := tuple_inj R M eq <;>
    subst a' <;> subst n' <;> subst d <;> exact (fresh n i b h).elim

theorem common_opposing_extension {Q p q a n ξ ζ δ one zero : A}
    (fn : ConditionsFunctional R M Q) (merge : CompatibleMerge R M Q)
    (hp : R p Q) (hq : R q Q) (img : BitImage R M a n ξ ζ p q)
    (freshRow : FreshRow R M p a n ζ) (freshCol : FreshColumn R M p a δ)
    (hWrite : R (writeOpposite R M a n ξ ζ δ one zero) Q) :
    ∃ r, R r Q ∧ le R r p ∧ le R r q ∧
      R (tuple R M a n ξ δ one) r ∧ R (tuple R M a n ζ δ zero) r := by
  let s := union R M p q
  let w := writeOpposite R M a n ξ ζ δ one zero
  let r := union R M s w
  have hs : R s Q := merge p q hp hq (swap_image_agrees R M fn hp freshRow img)
  have fQ := swap_preserves_fresh_column R M img freshCol
  have fS : FreshColumn R M s a δ := fun k i b h =>
    ((mem_union R M p q _).mp h).elim (freshCol k i b) (fQ k i b)
  have hr : R r Q := merge s w hs hWrite (agree_write_of_fresh_column R M fS)
  refine ⟨r,hr,?_,?_,?_,?_⟩
  · exact fun x hx => (mem_union R M s w x).mpr (.inl ((mem_union R M p q x).mpr (.inl hx)))
  · exact fun x hx => (mem_union R M s w x).mpr (.inl ((mem_union R M p q x).mpr (.inr hx)))
  · exact (mem_union R M s w _).mpr (.inr ((mem_upair R M _ _ _).mpr (.inl rfl)))
  · exact (mem_union R M s w _).mpr (.inr ((mem_upair R M _ _ _).mpr (.inr rfl)))

#print axioms common_opposing_extension
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
