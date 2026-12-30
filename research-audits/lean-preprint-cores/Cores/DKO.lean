import Std

/-!
# DKO 4.4, the corrected infinite-index theorem

The proof follows the 30 December revision, §§1–3. R marks an ordinal.
This ordinal need not be the critical point. The last test allows equality.
O denotes the ordinals of the argument. Class quantifiers are schematic.
-/
namespace DKO
open Std
universe u v
variable {O : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]

def Least (P : O → Prop) (a : O) := P a ∧ ∀ b, P b → a ≤ b

omit [LT O] [LawfulOrderLT O] in
theorem Least.unique {P : O → Prop} {a b} (h : Least P a) (g : Least P b) : a = b :=
  le_antisymm (h.2 _ g.1) (g.2 _ h.1)

structure Ordinals (O : Type u) [LE O] [LT O] where
  ω : O
  next : O → O
  succ_le : ∀ x y, next x ≤ y ↔ x < y
  wf : WellFounded (α := O) (· < ·)
  minimum : ∀ P : O → Prop, (∃ x, P x) → ∃ x, Least P x
  collect : ∀ (b : O) (P : O → O → Prop),
    ∃ t, ∀ x, x ≤ b → (∃ y, P x y) → ∃ y, y < t ∧ P x y
  union : ∀ (x : O) (f : ∀ y, y < x → O),
    ∃ z, Least (fun b => ω ≤ b ∧ ∀ y h, f y h ≤ b) z
  infCard : O → Prop
  unbounded : ∀ x, ∃ c, infCard c ∧ x < c
  inhabited : ∀ {c}, infCard c → ∃ i, i < c
  limit : ∀ {c x}, infCard c → x < c → next x < c

abbrev Emb (O : Type u) := O → O → (O → O) → Prop
variable (A : Ordinals O) (E : Emb O)

def R (η : O) := ∀ a, η < a → ∃ b j, E a b j ∧ a ≤ j η
def Critical (j : O → O) (δ : O) := δ < j δ ∧ ∀ i, i < δ → j i = i
def Weak (δ : O) := ∀ a, δ < a → ∃ b j, E a b j ∧ Critical j δ
def Discontinuous (k : O) (j : O → O) := ∃ d, d < j k ∧ ∀ i, i < k → j i < d
def D (Tall : O → Prop) (k : O) := ∀ b, ∃ t u j,
  b < t ∧ k < t ∧ Tall t ∧ E t u j ∧ Discontinuous k j

def Pass (η a : O) := ∃ b j, E a b j ∧ a ≤ j η
def Inside (r η a : O) := ∃ b j, b < r ∧ E a b j ∧ a ≤ j η
def Fail (Q : O → O → Prop) (η : O) := Least (fun a => η < a ∧ ¬ Q η a)

/-- Union handles the zero and limit clauses. At a successor the last
term dominates the earlier terms. -/
def Bounds (s : O → O) (x b : O) :=
  A.ω ≤ b ∧ ∀ y, y < x → s (A.next y) ≤ b

structure Rec (Q : O → O → Prop) (s : O → O) (k : O) : Prop where
  step : ∀ x, x ≤ k → Fail Q (s x) (s (A.next x))
  lub : ∀ x, x ≤ k → Least (Bounds A s x) (s x)

/-- Transfer is ordinary elementarity for the single fixed formula Rec.
No agreement between the source and image sequences is postulated. -/
structure RankFacts (Tall : O → Prop) : Prop where
  high : ∀ b, ∃ t, b < t ∧ Tall t
  height : ∀ {t u j}, Tall t → E t u j → t ≤ u
  mono : ∀ {t u j x y}, Tall t → E t u j → x < y → y < t → j x < j y
  restrict : ∀ {t u j a}, Tall t → E t u j → a < t → E a (j a) j
  critical : ∀ {t u j k}, Tall t → E t u j → k < t → k < j k →
    ∃ δ, δ ≤ k ∧ A.infCard δ ∧ Critical j δ
  transfer : ∀ {t u j k s}, Tall t → E t u j → k < t →
    (∀ x, x ≤ k → s x < t ∧ s (A.next x) < t) →
    Rec A (Inside E t) s k →
      ∃ s', Rec A (Inside E u) s' (j k) ∧ s' (j k) = j (s k)

variable {A E} {Tall : O → Prop}
omit [LawfulOrderLT O] in
theorem Ordinals.lt_next (A : Ordinals O) (x : O) : x < A.next x :=
  (A.succ_le _ _).mp (le_refl _)

theorem Ordinals.both (A : Ordinals O) (x y : O) :
    ∃ z, x < z ∧ y < z := by
  rcases (le_total : x ≤ y ∨ y ≤ x) with h|h
  · exact ⟨_, lt_of_le_of_lt h (A.lt_next y), A.lt_next y⟩
  · exact ⟨_, A.lt_next x, lt_of_le_of_lt h (A.lt_next x)⟩

theorem Rec.increasing {Q : O → O → Prop} {s k} (r : Rec A Q s k)
    {x y} (h : x < y) (h' : y ≤ k) : s x < s y :=
  lt_of_lt_of_le (r.step x (le_trans (le_of_lt h) h')).1.1 ((r.lub _ h').1.2 _ h)


/-- All choices here are of uniquely determined ordinals, with no
simultaneous selection of embeddings or models. -/
theorem make_rec (A : Ordinals O) (h : ∀ η, ¬ R E η) (k : O) :
    ∃ s, Rec A (Pass E) s k := by
  have fails (η) : ∃ a, Fail (Pass E) η a := by
    apply A.minimum
    apply Classical.byContradiction
    intro hex
    exact h η fun a ha => Classical.byContradiction fun bad => hex ⟨a,ha,bad⟩
  let F := fun η => (fails η).choose
  have hf : ∀ η, Fail (Pass E) η (F η) := fun η => (fails η).choose_spec
  let op := fun (x : O) (prev : ∀ y, y < x → O) =>
    (A.union x (fun y h => F (prev y h))).choose
  let s := A.wf.fix op
  have eq (x) : Least (fun b => A.ω ≤ b ∧ ∀ y, y < x → F (s y) ≤ b) (s x) := by
    have hx : s x = op x (fun y _ => s y) := WellFounded.fix_eq _ _ _
    rw [hx]
    exact (A.union x (fun y _ => F (s y))).choose_spec
  have next (x) : s (A.next x) = F (s x) := by
    have gt := (hf (s x)).1.1
    apply le_antisymm
    · refine (eq _).2 _ ⟨le_trans (eq x).1.1 (le_of_lt gt), fun y hy => ?_⟩
      by_cases hl : y < x
      · exact le_trans ((eq x).1.2 _ hl) (le_of_lt gt)
      have hxy : ¬ x < y := fun lt => not_lt_of_ge ((A.succ_le _ _).mpr lt) hy
      have he : y = x := by grind
      rw [he]
      exact le_refl _
    · exact (eq _).1.2 _ (A.lt_next _)
  refine ⟨s, fun x _ => by rw [next]; exact hf _, fun x _ => ?_⟩
  simp only [Least, Bounds, next]
  exact eq x


/-- Two bounded Collections retain all positive tests on the prefix.
A failed test is downward absolute for the immediate reason that an
internal witness would be external. -/
theorem accuracy {s k} (r : Rec A (Pass E) s k) :
    ∃ B, ∀ t, B < t → Rec A (Inside E t) s k := by
  let P := fun x b => ∀ a, a ≤ s (A.next x) → Pass E (s x) a → Inside E b (s x) a
  have localBound (x) : ∃ b, P x b := by
    obtain ⟨b,hb⟩ := A.collect (s (A.next x)) (fun a v => ∃ j, E a v j ∧ a ≤ j (s x))
    refine ⟨b, fun a ha hp => ?_⟩
    obtain ⟨v,hv,j,he,hm⟩ := hb a ha hp
    exact ⟨v,j,hv,he,hm⟩
  obtain ⟨B,hB⟩ := A.collect k P
  refine ⟨B, fun t ht => ⟨?_, r.lub⟩⟩
  intro x hx
  obtain ⟨b,hb,h⟩ := hB x hx (localBound x)
  have hF := r.step x hx
  refine ⟨⟨hF.1.1, ?_⟩, ?_⟩
  · rintro ⟨v,j,_,he,hm⟩
    exact hF.1.2 ⟨v,j,he,hm⟩
  · rintro a ⟨ha,hn⟩
    by_cases hy : s (A.next x) ≤ a
    · exact hy
    refine hF.2 a ⟨ha,fun hp => ?_⟩
    obtain ⟨v,j,hv,he,hm⟩ := h a (by grind) hp
    exact hn ⟨v,j,lt_trans hv (lt_trans hb ht),he,hm⟩

/-- Uniqueness is needed only at x and x+1 for x ≤ k, even when
the image recursion runs much further. -/
theorem agreement {Q : O → O → Prop} {s s' k k'} (r : Rec A Q s k) (r' : Rec A Q s' k')
    (h : k ≤ k') (x) (hx : x ≤ k) :
    s x = s' x ∧ s (A.next x) = s' (A.next x) := by
  induction x using A.wf.induction with
  | h x ih =>
    have he : Bounds A s x = Bounds A s' x := by
      funext b
      apply propext
      exact ⟨fun p => ⟨p.1, fun y hy => by
          rw [← (ih y hy (le_trans (le_of_lt hy) hx)).2]; exact p.2 _ hy⟩,
        fun p => ⟨p.1, fun y hy => by
          rw [(ih y hy (le_trans (le_of_lt hy) hx)).2]; exact p.2 _ hy⟩⟩
    have hl := r.lub x hx
    rw [he] at hl
    have eq := hl.unique (r'.lub _ (le_trans hx h))
    have hs := r.step x hx
    rw [eq] at hs
    exact ⟨eq, Least.unique hs (r'.step _ (le_trans hx h))⟩

theorem inflation (F : RankFacts A E Tall) {t u j x} (ht : Tall t) (he : E t u j)
    (hx : x < t) : x ≤ j x := by
  induction x using A.wf.induction with
  | h x ih =>
    by_cases h : j x < x
    · have hm := F.mono ht he h hx
      have hi := ih _ h (lt_trans h hx)
      grind
    · grind


/-- The obstruction of §2. The image need only move the marked index.
A bound on the critical point's image does not occur in this proof. -/
theorem obstruction (F : RankFacts A E Tall) {k} (hd : D E Tall k) :
    ∃ η, R E η := by
  apply Classical.byContradiction
  intro none
  obtain ⟨s,r⟩ := make_rec A (E := E) (fun η h => none ⟨η,h⟩) k
  obtain ⟨B,hB⟩ := accuracy r
  obtain ⟨b,hb,hend⟩ := A.both B (s (A.next k))
  obtain ⟨t,u,j,hbt,hkt,ht,he,d,hdj,bound⟩ := hd b
  have moved : k < j k := by
    by_cases h : d < k
    · exact False.elim (not_lt_of_ge (inflation F ht he (lt_trans h hkt)) (bound _ h))
    · grind
  have scope (x) (hx : x ≤ k) : s x < t ∧ s (A.next x) < t := by
    have first := (r.step x hx).1.1
    have e : s (A.next x) ≤ s (A.next k) := by
      by_cases eq : x = k
      · rw [eq]; exact le_refl _
      have h := (r.lub k (le_refl _)).1.2 x (by grind)
      exact le_trans h (le_of_lt (r.step k (le_refl _)).1.1)
    exact ⟨lt_trans first (lt_of_le_of_lt e (lt_trans hend hbt)),
      lt_of_le_of_lt e (lt_trans hend hbt)⟩
  have hb' := lt_trans hb hbt
  obtain ⟨s',r',image⟩ := F.transfer ht he hkt scope (hB _ hb')
  have accurate := hB u (lt_of_lt_of_le hb' (F.height ht he))
  have last := (agreement accurate r' (le_of_lt moved) k (le_refl _)).2
  have hit : s (A.next k) ≤ j (s k) := by
    rw [last, ← image]
    exact (r'.lub (j k) (le_refl _)).1.2 k moved
  exact (r.step k (le_refl _)).1.2 ⟨_,j,F.restrict ht he (scope _ (le_refl _)).2,hit⟩

theorem raise_index (F : RankFacts A E Tall) {η l} (h : R E η) (hl : η < l) :
    R E l := by
  intro a ha
  obtain ⟨t,hat,ht⟩ := F.high a
  obtain ⟨u,j,he,hm⟩ := h t (lt_trans hl (lt_trans ha hat))
  exact ⟨_,j,F.restrict ht he hat,
    le_trans (le_trans (le_of_lt hat) hm) (le_of_lt (F.mono ht he hl (lt_trans ha hat)))⟩

/-- A recurring critical point yields weak extendibility, with no claim
that its image exceeds the specified rank. -/
theorem recurring (F : RankFacts A E Tall) {η} (h : R E η) :
    ∃ δ, A.infCard δ ∧ Weak E δ := by
  apply Classical.byContradiction
  intro none
  obtain ⟨b,hb⟩ := A.collect η (fun δ a => δ < a ∧ ¬ ∃ u j, E a u j ∧ Critical j δ)
  obtain ⟨c,hc,hη⟩ := A.both b η
  obtain ⟨t,hct,ht⟩ := F.high c
  have hηt := lt_trans hη hct
  obtain ⟨u,j,he,hm⟩ := h t hηt
  obtain ⟨δ,hδ,hcard,hcrit⟩ := F.critical ht he hηt (lt_of_lt_of_le hηt hm)
  refine none ⟨δ,hcard,fun a ha => ?_⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,hz,_,fail⟩ := hb δ hδ ⟨a,ha,bad⟩
  exact fail ⟨_,j,F.restrict ht he (lt_trans hz (lt_trans hc hct)),hcrit⟩

theorem discontinuity (F : RankFacts A E Tall) {δ} (h : Weak E δ) : D E Tall δ := by
  intro b
  obtain ⟨c,hb,hδ⟩ := A.both b δ
  obtain ⟨t,hct,ht⟩ := F.high c
  obtain ⟨u,j,he,hm,hfix⟩ := h _ (lt_trans hδ hct)
  exact ⟨t,u,j,lt_trans hb hct,lt_trans hδ hct,ht,he,δ,hm,
    fun i hi => by rw [hfix i hi]; exact hi⟩


/-! ## The two diagrams and the image-theory step
The type of sentences depends on the vocabulary. No enumeration of
sentences is supplied. Smallness is *absence of a surjection*. -/
structure Logic where
  Sig : Type v
  Form : Sig → Type v
  Sat : ∀ L, (Form L → Prop) → Prop

variable (L : Logic.{v})
def Sub {X : Type v} (S T : X → Prop) := ∀ x, S x → T x
def Image {X Y : Type v} (f : X → Y) (T : X → Prop) := fun y => ∃ x, T x ∧ f x = y
def Stages {X : Type v} (k : O) (T : O → X → Prop) :=
  ∀ i j, i < j → j < k → Sub (T i) (T j)
def Total {X : Type v} (k : O) (T : O → X → Prop) := fun x => ∃ i, i < k ∧ T i x
def Small {X : Type v} (k : O) (S : X → Prop) :=
  ∀ f : X → O, ¬ ∀ i, i < k → ∃ x, S x ∧ f x = i

def Chain (k : O) := ∀ σ (T : O → L.Form σ → Prop),
  Stages k T → (∀ i, i < k → L.Sat σ (T i)) → L.Sat σ (Total k T)
def Local (k : O) (σ) (T : L.Form σ → Prop) :=
  ∀ S, Sub S T → Small k S → L.Sat σ S
def Compact (k : O) := ∀ σ (T : L.Form σ → Prop), Local L k σ T → L.Sat σ T

def InjOn {X Y : Type _} (P : X → Prop) (f : X → Y) :=
  ∀ x y, P x → P y → f x = f y → x = y

/-- Sentences with ordinal labels in I plus the fixed diagram. -/
def Diagram {X : Type v} (B : X → Prop) (q : O → X) (I : O → Prop) :=
  fun x => B x ∨ ∃ i, I i ∧ q i = x

/-- Separate logical inputs. These are the diagram semantics,
ordinal comparison, set-sized bounds and first-order transfer of
satisfaction used in §1. None asserts a compactness equivalence. -/
structure Semantics (A : Ordinals O) (E : Emb O) (Tall : O → Prop) : Prop where
  smallModel : ∀ {σ S T}, Sub S T → L.Sat σ T → L.Sat σ S
  chainDiag : ∀ {k t}, A.infCard k → Tall t → k < t →
    ∃ σ B, ∃ q : O → L.Form σ,
      (∀ a, a < k → L.Sat σ (Diagram B q (· < a))) ∧
      (L.Sat σ (Diagram B q (· < k)) → ∃ u j d, E t u j ∧
        d < j k ∧ ∀ i, i < k → j i < d)
  ordinaryDiag : ∀ {k χ t}, A.infCard k → A.infCard χ → k < χ → Tall t → χ < t →
    ∃ σ B, ∃ q : O → L.Form σ, InjOn (· < χ) q ∧
      (∀ I : O → Prop, Sub I (· < χ) → ∀ ξ, ξ < k → ∀ f : O → O,
        InjOn I f → (∀ i, I i → f i < ξ) → L.Sat σ (Diagram B q I)) ∧
      (L.Sat σ (Diagram B q (· < χ)) → ∃ u j ξ, ∃ f : O → O, E t u j ∧ ξ < j k ∧
        InjOn (· < χ) f ∧ ∀ i, i < χ → f i < ξ)
  dichotomy : ∀ {k χ} (I : O → Prop), A.infCard k → Sub I (· < χ) →
    (∃ ξ, ∃ f : O → O, ξ < k ∧ InjOn I f ∧ ∀ i, I i → f i < ξ) ∨
    (∃ f : O → O, InjOn (· < k) f ∧ ∀ i, i < k → I (f i))
  initial : ∀ {χ ξ} (f : O → O), A.infCard χ → InjOn (· < χ) f →
    (∀ i, i < χ → f i < ξ) → χ ≤ ξ
  lindenbaum : ∀ σ (T : L.Form σ → Prop), ∃ b : O, Small b T
  transferOrdinary : ∀ {k σ} (T : L.Form σ → Prop), Local L k σ T →
    ∃ B, ∀ t u j, B < t → k < t → Tall t → E t u j →
      ∃ τ, ∃ f : L.Form σ → L.Form τ, ∃ U : L.Form τ → Prop,
        Sub (Image f T) U ∧ Local L (j k) τ U ∧
        (L.Sat τ (Image f T) → L.Sat σ T)
  transferChain : ∀ {k σ} (T : O → L.Form σ → Prop), Stages k T →
    (∀ i, i < k → L.Sat σ (T i)) →
    ∃ B, ∀ t u j, B < t → k < t → Tall t → E t u j →
      ∃ τ, ∃ f : L.Form σ → L.Form τ, ∃ U : O → L.Form τ → Prop,
        Stages (j k) U ∧ (∀ i, i < j k → L.Sat τ (U i)) ∧
        (∀ i, i < k → Sub (Image f (T i)) (U (j i))) ∧
        (L.Sat τ (Image f (Total k T)) → L.Sat σ (Total k T))

variable {L}
omit [LE O] [IsLinearOrder O] [LawfulOrderLT O] in
theorem small_of_image {X Y : Type v} {T : X → Prop} {a b : O} (f : X → Y)
    (ha : Small a T) (h : ∀ i, i < a → i < b) : Small b (Image f T) := by
  intro g hg
  apply ha (g ∘ f)
  intro i hi
  obtain ⟨_,⟨x,hx,rfl⟩,e⟩ := hg i (h i hi)
  exact ⟨x,hx,e⟩

omit [LE O] [IsLinearOrder O] [LawfulOrderLT O] in
theorem no_injection {X : Type v} {S : X → Prop} {k : O} (h : Small k S)
    (f : O → X) (inj : InjOn (· < k) f) (im : ∀ i, i < k → S (f i)) : False := by
  classical
  let g := fun x => if h' : ∃ i, i < k ∧ f i = x then h'.choose else k
  apply h g
  intro i hi
  have he : ∃ y, y < k ∧ f y = f i := ⟨i,hi,rfl⟩
  refine ⟨f i,im i hi,?_⟩
  rw [show g (f i) = he.choose by simp only [g,dite_eq_left he]]
  exact inj _ _ he.choose_spec.1 hi he.choose_spec.2


variable (F : RankFacts A E Tall) (H : Semantics L A E Tall) {k : O}

include F H in
theorem chain_to_D (hk : A.infCard k) (h : Chain L k) : D E Tall k := by
  intro b
  obtain ⟨a,hb,hk'⟩ := A.both b k
  obtain ⟨t,hat,ht⟩ := F.high a
  have hkt := lt_trans hk' hat
  obtain ⟨σ,B,q,stages,full⟩ := H.chainDiag hk ht hkt
  have inc : Stages k (fun a => Diagram B q (· < a)) := by
    rintro i j hlt _ x (base | ⟨z,hz,he⟩)
    · exact .inl base
    · exact .inr ⟨z,lt_trans hz hlt,he⟩
  have model := h σ _ inc stages
  have incl : Sub (Diagram B q (· < k)) (Total k (fun a => Diagram B q (· < a))) := by
    rintro x (base | ⟨z,hz,he⟩)
    · have h₀ : ∃ i, i < k := by
        exact A.inhabited hk
      obtain ⟨i,hi⟩ := h₀
      exact ⟨i,hi,.inl base⟩
    · exact ⟨_,A.limit hk hz,.inr ⟨z,A.lt_next z,he⟩⟩
  obtain ⟨u,j,d,he,hd,hall⟩ := full (H.smallModel incl model)
  exact ⟨t,u,j,lt_trans hb hat,hkt,ht,he,d,hd,hall⟩

include F H in
theorem ordinary_to_R (hk : A.infCard k) (h : Compact L k) : R E k := by
  intro a ha
  obtain ⟨χ,hχ,hχa⟩ := A.unbounded a
  obtain ⟨t,hχt,ht⟩ := F.high χ
  obtain ⟨σ,B,q,inj,localSat,full⟩ := H.ordinaryDiag hk hχ (lt_trans ha hχa) ht hχt
  have model : L.Sat σ (Diagram B q (· < χ)) := by
    apply h
    intro S sub hs
    let I := fun i => i < χ ∧ S (q i)
    have hi : Sub I (· < χ) := fun _ h => h.1
    rcases H.dichotomy I hk hi with ⟨ξ,f,hξ,hf,rng⟩|⟨f,hf,rng⟩
    · refine H.smallModel ?_ (localSat I hi ξ hξ f hf rng)
      intro x hx
      rcases sub _ hx with base | ⟨z,hz,rfl⟩
      · exact .inl base
      · exact .inr ⟨z,⟨hz,hx⟩,rfl⟩
    · exact False.elim (no_injection hs (q ∘ f) (fun x y hx hy eq =>
        hf _ _ hx hy (inj _ _ (rng x hx).1 (rng y hy).1 eq)) (fun i hi => (rng i hi).2))
  obtain ⟨u,j,ξ,f,he,hξ,hf,rng⟩ := full model
  have le := H.initial f hχ hf rng
  exact ⟨_,j,F.restrict ht he (lt_trans hχa hχt),by grind⟩

include F H in
theorem R_to_ordinary (h : R E k) : Compact L k := by
  intro σ T loc
  obtain ⟨b,hb⟩ := H.lindenbaum _ T
  obtain ⟨B,hB⟩ := H.transferOrdinary T loc
  obtain ⟨d,hd,hd'⟩ := A.both b B
  obtain ⟨c,hc,hc'⟩ := A.both d k
  obtain ⟨t,hct,ht⟩ := F.high c
  have hkt := lt_trans hc' hct
  obtain ⟨u,j,he,hm⟩ := h t hkt
  obtain ⟨τ,f,U,sub,loc',back⟩ := hB t u j (lt_trans hd' (lt_trans hc hct)) hkt ht he
  exact back (loc' _ sub (small_of_image f hb (fun i hi => by grind)))

include H in
omit [IsLinearOrder O] [LawfulOrderLT O] in
theorem D_to_chain (h : D E Tall k) : Chain L k := by
  intro σ T inc models
  obtain ⟨B,hB⟩ := H.transferChain T inc models
  obtain ⟨t,u,j,hbt,hkt,ht,he,d,hd,bd⟩ := h B
  obtain ⟨τ,f,U,inc',models',im,back⟩ := hB t u j hbt hkt ht he
  apply back
  refine H.smallModel ?_ (models' _ hd)
  rintro y ⟨x,⟨i,hi,hx⟩,rfl⟩
  exact inc' _ _ (bd _ hi) hd _ (im i hi _ ⟨x,hx,rfl⟩)

include F H in
/-- The three assertions have existential, possibly different, indices. -/
theorem corrected :
    let C := ∃ k, A.infCard k ∧ Chain L k
    let K := ∃ l, A.infCard l ∧ Compact L l
    let W := ∃ δ, A.infCard δ ∧ Weak E δ
    (C ↔ K) ∧ (K ↔ W) := by
  have forward : (∃ k, A.infCard k ∧ Chain L k) → ∃ l, A.infCard l ∧ Compact L l := by
    rintro ⟨k,hk,h⟩
    obtain ⟨η,hη⟩ := obstruction F (chain_to_D F H hk h)
    obtain ⟨l,hl,lt⟩ := A.unbounded η
    exact ⟨l,hl,R_to_ordinary F H (raise_index F hη lt)⟩
  have middle : (∃ l, A.infCard l ∧ Compact L l) → ∃ δ, A.infCard δ ∧ Weak E δ := by
    rintro ⟨l,hl,h⟩
    exact recurring F (ordinary_to_R F H hl h)
  have back : (∃ δ, A.infCard δ ∧ Weak E δ) → ∃ k, A.infCard k ∧ Chain L k := by
    rintro ⟨δ,hδ,h⟩
    exact ⟨δ,hδ,D_to_chain H (discontinuity F h)⟩
  exact ⟨⟨forward,back ∘ middle⟩,⟨middle,forward ∘ back⟩⟩

end DKO
