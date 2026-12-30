import Cores.Woodin

/-!
# No new Woodin-for-strong-compactness cardinals

Use Proposition 3.3 with the SAME τ throughout. The two kinds of
embeddings need not be the same. The gap parameter e is ω₁ for the
approximation/cover formulation after adding a Cohen real.
-/
namespace WSC
open Std
universe u
variable {O : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]

/-- Covering for sets of old objects. The family of possible values
is given uniformly by ONE old prefix name. Taking an arbitrary new
short union of ground sets would not suffice. -/
structure Names (O : Type u) [LT O] (τ : O) where
  X : Type u
  Name : Type u
  oldSmall : (X → Prop) → Prop
  newSmall : (X → Prop) → Prop
  listed : ∀ A, newSmall A → ∃ l, l < τ ∧ ∃ f : O → X, ∀ x, A x → ∃ i, i < l ∧ f i = x
  value : Name → O → X
  valid : Name → O → Prop
  possible : Name → O → X → Prop
  tail : ∀ l, l < τ → ∀ f : O → X, ∃ n, valid n l ∧ ∀ i, i < l → value n i = f i
  actual : ∀ n l, valid n l → ∀ i, i < l → possible n i (value n i)
  cc : ∀ n l, valid n l → ∀ i, i < l → oldSmall (possible n i)
  regular : ∀ n l, valid n l → l < τ → (∀ i, i < l → oldSmall (possible n i)) →
    oldSmall (fun x => ∃ i, i < l ∧ possible n i x)

variable {τ : O}
def Covers (N : Names O τ) :=
  ∀ A, N.newSmall A → ∃ B, N.oldSmall B ∧ ∀ x, A x → B x

omit [LE O] [IsLinearOrder O] [LawfulOrderLT O] in
theorem tau_cover (N : Names O τ) : Covers N := by
  intro A hA
  obtain ⟨l,hl,f,hf⟩ := N.listed A hA
  obtain ⟨n,hn,ev⟩ := N.tail l hl f
  refine ⟨_,N.regular n l hn hl (N.cc n l hn),?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := hf x hx
  exact ⟨i,hi,by rw [←ev i hi]; exact N.actual n l hn i hi⟩

/-- Extension and ground embedding codes are separate. The old target
is obtained by intersecting the new target with the ground. Restricting
a map must preserve its value on each *old* predicate A. -/
structure Gap (W Z : World O) (d : O) where
  e : O
  approxCover : Prop
  old : W.Set → Z.Set
  E : Type u
  R : Type u
  X : Type u
  rank : X → O
  mem : X → W.Set → Prop
  inTarget : E → X → Prop
  inGroundTarget : R → X → Prop
  image : E → Z.Set → X → Prop
  restricted : R → W.Set → X → Prop
  embedding : E → O → O → Prop
  groundMap : R → O → O → Prop
  closed : E → O → Prop
  shorter : ∀ j a b, a < b → closed j b → closed j a
  /-- Props. 2.2, 3.2 and the usual size calculation. -/
  high : ∀ α, α < d → Crisis Z α → Above Z.inac α
  shortExt : ∀ A τ l, Z.inac l → τ < l → Z.strong τ l (old A) →
    ∃ j, embedding j τ l ∧ closed j τ ∧
      ∀ x, rank x < l → inTarget j x ∧ (mem x A ↔ image j (old A) x)
  /-- Hamkins main theorem, applied at e, with amenability. -/
  restrict : approxCover → ∀ j τ l, e < τ → embedding j τ l → closed j e →
    ∃ i, groundMap i τ l ∧ (∀ x, inTarget j x → inGroundTarget i x) ∧
    ∀ A x, restricted i A x ↔ image j (old A) x
  read : ∀ i τ l b A, groundMap i τ l → τ < b → b < l →
    (∀ x, rank x < b → inGroundTarget i x ∧ (mem x A ↔ restricted i A x)) → W.strong τ b A
  meas : O → Prop
  measDown : approxCover → ∀ α τ, α < d → Crisis Z α → τ < α →
    ToDegree Z.compact τ α → e < τ ∧ meas τ
  names : ∀ τ, τ < d → meas τ → Names O τ
  /-- Hamkins Theorem 31. -/
  compactDown : approxCover → ∀ τ l, (h : τ < d) → (hm : meas τ) →
    e < τ → Covers (names τ h hm) → τ < l → Z.compact τ l → W.compact τ l

variable {W Z : World O} {d : O} (G : Gap W Z d)

theorem strong_down (gap : G.approxCover) {α τ : O} (ha : α < d) (hc : Crisis Z α)
    (large : G.e < τ) (A : W.Set) (s : StrongTo Z (G.old A) τ α) : StrongTo W A τ α := by
  intro b hb hba
  obtain ⟨l,hbl,hl,hi⟩ := G.high α ha hc b hba
  have htl := lt_trans hb hbl
  obtain ⟨j,hj,cl,he⟩ := G.shortExt A τ l hi htl (s l htl hl)
  obtain ⟨i,hi,sub,hjA⟩ := G.restrict gap j τ l large hj (G.shorter _ _ _ large cl)
  apply G.read i τ l b A hi hb hbl
  intro x hx
  obtain ⟨hx',e⟩ := he x (lt_trans hx hbl)
  exact ⟨sub x hx',e.trans (hjA A x).symm⟩

theorem descend (gap : G.approxCover) {α : O} (ha : α < d) (h : Crisis Z α) :
    Crisis W α := by
  intro A
  obtain ⟨τ,ht,s,c⟩ := h (G.old A)
  obtain ⟨large,meas⟩ := G.measDown gap α τ ha h ht c
  have td := lt_trans ht ha
  have cover := tau_cover (G.names τ td meas)
  exact ⟨τ,ht,strong_down G gap ha h large A s,fun l hl hla =>
    G.compactDown gap τ l td meas large cover hl (c l hl hla)⟩

/-- The killing iteration both supplies the gap and destroys old
Mahloness. The club and regularity predicates are in the final model. -/
structure Clubs (W Z : World O) (d : O) where
  regular : O → Prop
  club : O → (O → Prop) → Prop
  shoot : ∀ α, α < d → Crisis W α → ∃ C, club α C ∧ ∀ a, C a → ¬ regular a
  mahlo : ∀ α, α < d → Crisis Z α → ∀ C, club α C → ∃ a, C a ∧ regular a

theorem none_below (gap : G.approxCover) (K : Clubs W Z d) :
    ∀ α, α < d → ¬ Crisis Z α := by
  intro α ha hc
  obtain ⟨C,hC,sing⟩ := K.shoot α ha (descend G gap ha hc)
  obtain ⟨a,mem,reg⟩ := K.mahlo α ha hc C hC
  exact sing a mem reg

end WSC
