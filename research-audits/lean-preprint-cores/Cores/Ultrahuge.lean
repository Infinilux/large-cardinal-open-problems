import Cores.Diagonal

/-!
# Tsaprounis 6.6, ultrahuge branch

The modules separate the two-stage generic construction from the final
mixed-seed argument. X denotes [θ]^κ, D denotes V_μ, C denotes V_ρ.
Finite tuples of rank generators are coded by one generator.
-/
namespace Ultrahuge
open Std
universe u v w x

/-! ## Reading old codes in the adjusted Cohen extension -/

structure Blocks (I T F : Type u) where
  encode : F → T → Bool
  decode : (T → Bool) → F
  inverse : ∀ f, decode (encode f) = f
  valid : (I → T → Option Bool) → Prop
  fresh : ∀ p, valid p → ∃ i, ∀ t, p i t = none
  append : ∀ p i, valid p → (∀ t, p i t = none) → ∀ h : T → Bool,
    ∃ q, valid q ∧ (∀ j t b, p j t = some b → q j t = some b) ∧
      ∀ t, q i t = some (h t)

def Ext {I T : Type u} (q p : I → T → Option Bool) :=
  ∀ i t b, p i t = some b → q i t = some b

/-- A meets-every-ground-dense-set hypothesis only on coded old
requirements. No new subsets are put into the ground enumeration. -/
theorem blocks {I T F : Type u} (B : Blocks I T F) (g : I → T → Bool)
    (generic : ∀ f : F, (∀ p, B.valid p → ∃ q, B.valid q ∧ Ext q p ∧
      ∃ i, ∀ t, q i t = some (B.encode f t)) →
      ∃ q : I → T → Option Bool, (∀ i t b, q i t = some b → g i t = b) ∧
        ∃ i, ∀ t, q i t = some (B.encode f t)) :
    ∃ enum : I → F, ∀ f, ∃ i, enum i = f := by
  refine ⟨fun i => B.decode (g i),fun f => ?_⟩
  have dense (p) (hp : B.valid p) : ∃ q, B.valid q ∧ Ext q p ∧
      ∃ i, ∀ t, q i t = some (B.encode f t) := by
    obtain ⟨i,hi⟩ := B.fresh p hp
    obtain ⟨q,hq,h₁,h₂⟩ := B.append p i hp hi (B.encode f)
    exact ⟨q,hq,h₁,i,h₂⟩
  obtain ⟨q,agree,i,h⟩ := generic f dense
  have e : g i = B.encode f := funext fun t => agree i t _ (h t)
  exact ⟨i, (congrArg B.decode e).trans (B.inverse f)⟩

/-! ## Full-universe representatives -/

variable {X D C V : Type u}

structure Rep (X D C V : Type u) where
  a : C
  f : X → D → V

/-- The two-coordinate trace means that the common seed satisfies
the image of the domain test. Pullback is ordinary elementarity applied
to a small sequence of tests. Functions taking values in the full
universe need not be in the source of the prefix lift. -/
structure Trace (X D C : Type u) where
  hit : C → C → (X → D → D → Prop) → Prop
  mono : ∀ a b P Q, hit a b P → (∀ x d e, P x d e → Q x d e) → hit a b Q
  pair : C → C → C
  left : D → D
  right : D → D
  rotate : ∀ a b P, hit a b P →
    hit b (pair a b) (fun x d e => P x (left e) d ∧ right e = d)
  old : (Nat → X → D → D → Prop) → Prop
  noNew : ∀ tests, old tests
  target : (Nat → C) → Prop
  rankClosed : ∀ a, target a
  reflect : ∀ (tests : Nat → X → D → D → Prop) (a : Nat → C), old tests → target a →
    (∀ n, hit (a n) (a (n+1)) (tests n)) →
    ∃ x, ∃ d : Nat → D, ∀ n, tests n x (d n) (d (n+1))

variable (T : Trace X D C) (mem : V → V → Prop)

def El (r s : Rep X D C V) :=
  T.hit s.a r.a (fun x d e => mem (r.f x e) (s.f x d))

def EqMod (r s : Rep X D C V) :=
  T.hit r.a s.a (fun x d e => r.f x d = s.f x e)

def Normal (A : V → Prop) (r : Rep X D C V) := ∀ x d, A (r.f x d)

/-- The countable test list contains only subsets of small domains.
Use one and the same X-coordinate in the reflected descent. -/
theorem no_descent (foundation : WellFounded mem) (r : Nat → Rep X D C V)
    (bad : ∀ n, El T mem (r (n+1)) (r n)) : False := by
  let Y := fun n x d e => mem ((r (n+1)).f x e) ((r n).f x d)
  obtain ⟨x,d,h⟩ := T.reflect Y (fun n => (r n).a) (T.noNew Y) (T.rankClosed _) bad
  let y := fun n => (r n).f x (d n)
  have impossible (v : V) : ∀ n, y n = v → False := by
    induction v using foundation.induction with
    | h v ih =>
      rintro n rfl
      exact ih _ (h n) (n+1) rfl
  exact impossible _ 0 rfl

theorem wellFounded (foundation : WellFounded mem) : WellFounded (El T mem) := by
  classical
  constructor
  intro r
  apply Classical.byContradiction
  intro hn
  let Bad := {s : Rep X D C V // ¬ Acc (El T mem) s}
  have next (s : Bad) : ∃ t : Bad, El T mem t.val s.val := by
    apply Classical.byContradiction
    intro none
    apply s.property
    constructor
    intro t ht
    exact Classical.byContradiction fun h => none ⟨⟨t,h⟩,ht⟩
  let seq : Nat → Bad := Nat.rec ⟨r,hn⟩ (fun _ a => (next a).choose)
  exact no_descent T mem foundation (fun n => (seq n).val) (fun n => (next (seq n)).choose_spec)


/-- A full representative below an old-valued one can be clipped on
a common support. On the measure-one set its value does not change.
Small-domain functions into A of bounded rank are old by distributivity. -/
theorem clip (A : V → Prop) (tr : ∀ x y, A y → mem x y → A x)
    {zero : V} (hz : A zero) {r s : Rep X D C V}
    (h : El T mem r s) (hs : Normal A s) :
    ∃ t, Normal A t ∧ EqMod T r t := by
  classical
  let t : Rep X D C V :=
    ⟨T.pair s.a r.a,fun x d =>
      if mem (r.f x (T.right d)) (s.f x (T.left d)) then r.f x (T.right d) else zero⟩
  refine ⟨t,?_,?_⟩
  · intro x d
    unfold t
    dsimp only
    split
    · rename_i hm
      exact tr _ _ (hs x _) hm
    · exact hz
  · have rotated := T.rotate s.a r.a (fun x d e => mem (r.f x e) (s.f x d)) h
    apply T.mono _ _ _ _ rotated
    intro x d e h₁
    change r.f x d = if mem (r.f x (T.right e)) (s.f x (T.left e)) then
      r.f x (T.right e) else zero
    rw [h₁.2,ite_eq_left h₁.1]

/-- Only standard properties of the well-founded collapse are needed.
The elementary factor on the old representatives is kept explicit. -/
structure Collapse where
  val : Rep X D C V → V
  congr : ∀ r s, EqMod T r s → val r = val s
  onto_mem : ∀ s x, mem x (val s) → ∃ r, El T mem r s ∧ val r = x
  A : V → Prop
  empty : ∃ x, A x
  trans : ∀ x y, A y → mem x y → A x
  ext : ∀ x y, (∀ z, mem z x ↔ mem z y) → x = y

variable {T mem} (U : Collapse T mem)

def Old (y : V) := ∃ r, Normal U.A r ∧ U.val r = y
def InQ (y : V) := ∃ r, U.val r = y

theorem old_in {y} (h : Old U y) : InQ U y := by
  obtain ⟨r,_,e⟩ := h
  exact ⟨r,e⟩

theorem downward {x y} (hy : Old U y) (hx : mem x y) : Old U x := by
  obtain ⟨s,hs,rfl⟩ := hy
  obtain ⟨r,hr,rfl⟩ := U.onto_mem _ _ hx
  obtain ⟨zero,hz⟩ := U.empty
  obtain ⟨t,ht,e⟩ := clip T mem U.A U.trans hz hr hs
  exact ⟨t,ht,(U.congr _ _ e).symm⟩

structure Factor where
  k : V → V
  inj : ∀ x y, Old U x → Old U y → k x = k y → x = y
  elem : ∀ x y, Old U x → Old U y → (mem (k x) (k y) ↔ mem x y)

variable {U} (K : Factor U)

/-- A transitive part of the factor range is fixed pointwise. Take
the cone to be V_ρ together with the ordinal ρ itself. -/
theorem fix_cone (wf : WellFounded mem) (cone : V → Prop)
    (tr : ∀ x y, cone y → mem x y → cone x)
    (onto : ∀ y, cone y → ∃ x, Old U x ∧ K.k x = y)
    (y : V) (hy : cone y) : Old U y ∧ K.k y = y := by
  induction y using wf.induction with
  | h y ih =>
    obtain ⟨x,hx,hxy⟩ := onto y hy
    have eq : x = y := by
      apply U.ext
      intro z
      constructor
      · intro hz
        have hold := downward U hx hz
        have hz' := (K.elem _ _ hold hx).mpr hz
        rw [hxy] at hz'
        obtain ⟨ho,hfix⟩ := ih _ hz' (tr _ _ hy hz')
        have e := K.inj z (K.k z) hold ho hfix.symm
        rwa [← e] at hz'
      · intro hz
        obtain ⟨ho,hfix⟩ := ih z hz (tr _ _ hy hz)
        exact (K.elem _ _ ho hx).mp (by rwa [hxy,hfix])
    subst x
    exact ⟨hx,hxy⟩


/-- Identify the collapsed X-seed by transfer, using downward closure
for the reverse inclusion. -/
theorem seed {Θ : Type u} {s : V} {J j : Θ → V} (hs : Old U s)
    (const : ∀ i, Old U (J i)) (factor : ∀ i, K.k (J i) = j i)
    (ground : ∀ x, mem x (K.k s) ↔ ∃ i, j i = x) :
    ∀ x, mem x s ↔ ∃ i, J i = x := by
  intro x
  constructor
  · intro hx
    have h := downward U hs hx
    obtain ⟨i,e⟩ := (ground _).mp ((K.elem _ _ h hs).mpr hx)
    exact ⟨i,K.inj _ _ (const _) h ((factor i).trans e)⟩
  · rintro ⟨i,rfl⟩
    exact (K.elem _ _ (const i) hs).mp ((ground _).mpr ⟨i,(factor i).symm⟩)

/-- The target can assemble a sequence by applying internal functions
coordinatewise. The old index set Θ has order type θ. The enumeration
of the image seed provides access to J(i) at coordinate i. -/
structure Packing (U : Collapse T mem) (Θ : Type u) where
  inside : (Θ → V) → Prop
  element : C → V
  index : Θ → V
  seed : V
  enumerate : InQ U seed → (∀ x, mem x seed ↔ ∃ i, index i = x) → inside index
  tuple : (∀ c, InQ U (element c)) → ∀ a : Θ → C, inside (fun i => element (a i))
  image : (Θ → X → D → V) → V
  image_in : ∀ F, InQ U (image F)
  eval : V → V → V → V → V
  replacement : ∀ (table s : V) (is as' : Θ → V), InQ U table → InQ U s →
    inside is → inside as' → inside (fun i => eval table (is i) s (as' i))
  entry : ∀ F i a, eval (image F) (index i) seed (element a) = U.val ⟨a,F i⟩

theorem theta_closed {Θ : Type u} (P : Packing U Θ)
    (hrank : ∀ c, InQ U (P.element c)) (hs : InQ U P.seed)
    (enum : ∀ x, mem x P.seed ↔ ∃ i, P.index i = x)
    (y : Θ → V) (hy : ∀ i, InQ U (y i)) : P.inside y := by
  let r := fun i => (hy i).choose
  let F := fun i => (r i).f
  let a := fun i => (r i).a
  have built := P.replacement _ _ _ _ (P.image_in F) hs (P.enumerate hs enum) (P.tuple hrank a)
  have eq : (fun i => P.eval (P.image F) (P.index i) P.seed (P.element (a i))) = y := by
    funext i
    exact (P.entry F i (a i)).trans (hy i).choose_spec
  rwa [eq] at built

/-- Input data after the set-sized lift. C is the V_ρ generator
domain. The rank cone is V_ρ ∪ {ρ}. The embedding from the prefix
is denoted by j. The final full-universe ultrapower gives J. -/
structure Lift (U : Collapse T mem) (Θ O : Type u) [LE O] [LT O] where
  factor : Factor U
  packing : Packing U Θ
  ordinal : O → V
  rank : O → V → Prop
  cone : V → Prop
  κ : O
  θ : O
  μ : O
  ρ : O
  requested : O
  order : κ ≤ requested ∧ requested < μ ∧ μ < θ
  J : O → O
  j : O → O
  fixed : ∀ α, α < κ → j α = α
  crit : j κ = θ
  long : j μ = ρ
  mono : ∀ α β, α ≤ β → j α ≤ j β
  ord_inj : Function.Injective ordinal
  rank_mono : ∀ α β, α ≤ β → ∀ y, rank α y → rank β y
  trans : ∀ x y, cone y → mem x y → cone x
  generators : ∀ c, cone (packing.element c)
  ranks : ∀ x, rank ρ x → cone x
  ordIn : ∀ α, α ≤ ρ → cone (ordinal α)
  project : ∀ y, cone y → ∃ x, Old U x ∧ factor.k x = y
  constants : ∀ α, α ≤ μ → Old U (ordinal (J α)) ∧
    factor.k (ordinal (J α)) = ordinal (j α)
  seedOld : Old U packing.seed
  prefixIndex : Θ → V
  indexOld : ∀ i, Old U (packing.index i)
  indexFactor : ∀ i, factor.k (packing.index i) = prefixIndex i
  imageSeed : ∀ x, mem x (factor.k packing.seed) ↔ ∃ i, prefixIndex i = x


variable {Θ O : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]

def Requirements (L : Lift U Θ O) :=
  (∀ α, α < L.κ → L.J α = α) ∧ L.J L.κ = L.θ ∧ L.requested < L.J L.κ ∧
  (∀ y, L.rank (L.J L.requested) y → InQ U y) ∧
  (∀ y : Θ → V, (∀ i, InQ U (y i)) → L.packing.inside y)

theorem recover (wf : WellFounded mem) (L : Lift U Θ O) :
    WellFounded (El T mem) ∧ Requirements L := by
  have fix := fix_cone L.factor wf L.cone L.trans L.project
  have e (α) (h : α ≤ L.μ) : L.J α = L.j α := by
    obtain ⟨hold,he⟩ := L.constants α h
    have le := L.mono α _ h
    rw [L.long] at le
    obtain ⟨ho,hfix⟩ := fix _ (L.ordIn _ le)
    exact L.ord_inj (L.factor.inj _ _ hold ho (he.trans hfix.symm))
  obtain ⟨h₀,h₁,h₂⟩ := L.order
  have hκ := le_trans h₀ (le_of_lt h₁)
  have crit := (e L.κ hκ).trans L.crit
  have seedEq := seed L.factor L.seedOld L.indexOld L.indexFactor L.imageSeed
  refine ⟨wellFounded T mem wf,fun α h => (e α (le_trans (le_of_lt h) hκ)).trans
    (L.fixed _ h),crit,by rw [crit]; exact lt_trans h₁ h₂,?_,?_⟩
  · intro y hy
    have hr := L.mono _ _ (le_of_lt h₁)
    rw [L.long] at hr
    rw [e _ (le_of_lt h₁)] at hy
    exact old_in U (fix _ (L.ranks _ (L.rank_mono _ _ hr y hy))).1
  · exact theta_closed L.packing (fun c => old_in U (fix _ (L.generators c)).1)
      (old_in U L.seedOld) seedEq

end Ultrahuge
