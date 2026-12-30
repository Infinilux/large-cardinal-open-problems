import Std

/-!
# Usuba, Question 3.12

Only the preservation argument used in the two-cardinal application.
A generic witness must land in an actual rank segment of an outer
extension. No preservation of generic extendibility by subcomplete
forcing is part of the interface.
-/
namespace TwoCardinals
open Std

universe u v
abbrev World (S : Type v) := S → Prop
structure Map (O : Type u) (S : Type v) where
  ord : O → O
  obj : S → S

variable {O : Type u} {S : Type v} [LT O] [LE O] [IsLinearOrder O] [LawfulOrderLT O]
abbrev Below (M V : World S) := ∀ x, M x → V x

/-- Predicates on set codes and transitive worlds. Maps are used on
their indicated domains only. The genericity tests use actual dense
subsets of the fixed poset. -/
structure Setting (O : Type u) (S : Type v) where
  rank : S → O
  first : World S → O
  second : World S → O
  tall : World S → O → Prop
  elem : World S → World S → Map O S → Prop
  ext : World S → World S → Prop
  adjoin : World S → S → World S
  val : S → S → S
  poset : World S → S → Prop
  cond : S → S → Prop
  filter : S → S → Prop
  contains : S → S → Prop
  dense : S → S → Prop
  meets : S → S → Prop
  inacc : World S → O → Prop
  unbounded : World S → Prop
  virtual : World S → O → Prop
  verifies : World S → S → O → Prop
  /-- The target of a Jensen test is L_τ[B], contains H_θ, and
  satisfies the required theory. -/
  target : World S → World S → S → O → Prop
  full : World S → World S → Prop
  /-- A code for the domain, target and graph of the map on that domain. -/
  graph : World S → World S → Map O S → S → Prop
  countable : World S → World S → Prop
  size : World S → World S → O → Prop

variable (A : Setting O S)

/-- The map on the displayed domain actually belongs to the indicated world. -/
def Setting.internal (Y M N : World S) (j : Map O S) :=
  ∃ s, Y s ∧ A.graph M N j s

omit [LT O] [LE O] [IsLinearOrder O] [LawfulOrderLT O] in
theorem internal_up {Y Y' M N : World S} {j : Map O S} (h : Below Y Y')
    (e : A.internal Y M N j) : A.internal Y' M N j := by
  obtain ⟨s, hs, g⟩ := e
  exact ⟨s, h s hs, g⟩

def Cut (V : World S) (a : O) : World S := fun x => V x ∧ A.rank x < a
def Gen (V : World S) (P g : S) :=
  A.filter P g ∧ ∀ D, V D → A.dense P D → A.meets g D
def Through (V : World S) (P g p : S) := Gen A V P g ∧ A.contains g p
def Small (V : World S) (P : S) (α : O) :=
  A.inacc V α ∧ A.poset V P ∧ A.rank P < α
def Critical (j : Map O S) (κ : O) := κ < j.ord κ ∧ ∀ i, i < κ → j.ord i = i

def AtRank (V : World S) (κ a : O) :=
  ∃ W b j, A.ext V W ∧ a < b ∧ A.elem (Cut A V a) (Cut A W b) j ∧
    A.internal W (Cut A V a) (Cut A W b) j ∧ Critical j κ ∧ a < j.ord κ

def GE (V : World S) (κ : O) := ∀ a, κ < a → AtRank A V κ a

/-- M = H_τ inside L[B]. f ranges over the functions of the fixed
higher H_δ whose domain is in M and whose values are in M. Index the
domain by an ordinal of L[B]. Regularity is used in L[B] only. -/
structure RangeData (M : World S) (τ : O) where
  eligible : S → Prop
  length : S → O
  values : S → O → S
  rangeSet : S → S
  hereditary : S → O
  domain : ∀ f, eligible f → length f < τ
  valuesIn : ∀ f, eligible f → ∀ i, i < length f → M (values f i)
  stage : ∀ x, M x ↔ hereditary x < τ
  /-- Regularity at τ for the internal sequence of hereditary sizes. -/
  uniform : ∀ f, eligible f → length f < τ →
    (∀ i, i < length f → hereditary (values f i) < τ) →
    ∃ b, b < τ ∧ ∀ i, i < length f → hereditary (values f i) ≤ b
  /-- The transitive closure of a range is covered by the union of
  the closures of its entries, together with the range itself. -/
  unionSize : ∀ f, eligible f → ∀ b, b < τ → length f < τ →
    (∀ i, i < length f → hereditary (values f i) ≤ b) → hereditary (rangeSet f) < τ

omit [IsLinearOrder O] [LawfulOrderLT O] in
theorem range_regular {M : World S} {τ : O} (R : RangeData M τ) :
    ∀ f, R.eligible f → M (R.rangeSet f) := by
  intro f hf
  have len := R.domain f hf
  obtain ⟨b,lt,ub⟩ := R.uniform f hf len
    (fun i hi => (R.stage _).mp (R.valuesIn f hf i hi))
  exact (R.stage _).mpr (R.unionSize f hf b lt len ub)

/-- The data chosen before taking j. The countable source of the
Jensen test has not yet become countable. -/
structure Preparation (V : World S) (P : S) (θ κ a : O) where
  α : O
  τ : O
  γ : O
  M : World S
  above : a < α
  gap : α < τ
  room : τ < γ
  large : A.inacc V γ
  small : Small A V P α
  lower : Below (Cut A V α) M
  upper : Below M V
  height : A.tall M α
  verifierIn : A.tall M θ
  first : A.first M = κ
  firstCut : A.first (Cut A V γ) = κ
  forcing : A.poset M P
  target : A.target (Cut A V γ) M P θ
  ranges : RangeData M τ
  /-- L_δ(M), its functions and satisfaction are absolute. Only the
  regularity test on that fixed set model remains to prove. -/
  recognize : ∀ W β, A.ext V W → γ < β →
    (∀ f, ranges.eligible f → M (ranges.rangeSet f)) → A.full (Cut A W β) M
  bijection : ∀ W β, A.ext V W → γ < β → A.size (Cut A W β) M τ

/-- Only the elementary images of the prepared data. In particular
there is no modified embedding or generic filter here. -/
structure Image (W Z N : World S) (j : Map O S) (P : S) (θ α : O) : Prop where
  target : A.target Z N (j.obj P) (j.ord θ)
  inW : Below N W
  small : Small A W (j.obj P) (j.ord α)
  forcing : A.poset N (j.obj P)
  forcingZ : A.poset Z (j.obj P)
  lower : Below (Cut A W (j.ord α)) N

/-- The ingredients of the lifting argument. In the Jensen clause
the verifier, the countable source and the initial map all live in Z.
It does not ask whether the outer W regards the forcing as subcomplete. -/
structure Rules : Prop where
  wf : WellFounded (α := O) (· < ·)
  genExt : ∀ {V P g}, A.poset V P → Gen A V P g → A.ext V (A.adjoin V g)
  compose : ∀ {V W Y}, A.ext V W → A.ext W Y → A.ext V Y
  intermediate : ∀ {V W Y}, A.ext V W → A.ext V Y → Below W Y → A.ext W Y
  adjoinIn : ∀ {V P g W}, A.poset V P → Gen A V P g → A.ext V W → W g →
    Below (A.adjoin V g) W
  extIn : ∀ {V W}, A.ext V W → Below V W
  mono : ∀ {M W j b}, A.elem M W j → A.tall M b → ∀ i a, i < a → a ≤ b → j.ord i < j.ord a
  restrict : ∀ {M W j b}, A.elem M W j → A.tall M b → ∀ a, a ≤ b →
    A.elem (Cut A M a) (Cut A W (j.ord a)) j
  restrictGraph : ∀ {Y M W j b}, A.internal Y M W j → A.elem M W j → A.tall M b →
    ∀ a, a ≤ b → A.internal Y (Cut A M a) (Cut A W (j.ord a)) j
  height : ∀ {M P g b}, A.poset M P → Gen A M P g → A.tall M b → A.tall (A.adjoin M g) b
  /-- Applying the image of a countable enumeration introduces no new
  elements in an ordinal below the domain's ω₁. -/
  countEnum : ∀ {M W j b}, A.elem M W j → A.tall M b → ∀ i, i < A.first M → i < b →
    ∀ y, y < j.ord i → ∃ z, z < i ∧ j.ord z = y
  denseRank : ∀ {V P α D}, Small A V P α → V D → A.dense P D → A.rank D < α
  /-- Name bounds for small forcing at an inaccessible. -/
  names : ∀ {V P α g}, Small A V P α → Gen A V P g →
    ∀ x, Cut A (A.adjoin V g) α x → ∃ n, Cut A V α n ∧ A.val n g = x
  eval : ∀ {M P g}, A.poset M P → Gen A M P g → ∀ n, M n → A.adjoin M g (A.val n g)
  subextension : ∀ {M V P g}, Below M V → A.poset M P → A.poset V P →
    Gen A M P g → Gen A V P g → Below (A.adjoin M g) (A.adjoin V g)
  /-- Bounded coding, hereditary stages and inaccessible bounds of §1. -/
  prepare : ∀ {V P θ}, A.unbounded V → A.verifies V P θ →
    ∀ a, A.first V < a → Nonempty (Preparation A V P θ (A.first V) a)
  localize : ∀ {V P θ a} (B : Preparation A V P θ (A.first V) a),
    A.inacc V B.γ → A.verifies V P θ → A.verifies (Cut A V B.γ) P θ
  transfer : ∀ {X Y P θ j}, A.elem X Y j → A.verifies X P θ → A.verifies Y (j.obj P) (j.ord θ)
  firstImage : ∀ {X Y j}, A.elem X Y j → A.first Y = j.ord (A.first X)
  /-- Restriction of j to a set and transfer of the rank and poset
  parameters. The target rank is full in W. -/
  image : ∀ {V P θ a W β j} (B : Preparation A V P θ (A.first V) a),
    A.ext V W → B.γ < β → A.elem (Cut A V B.γ) (Cut A W β) j →
    A.internal W (Cut A V B.γ) (Cut A W β) j →
    A.target (Cut A V B.γ) B.M P θ → ∃ N, A.elem B.M N j ∧ A.internal (Cut A W β) B.M N j ∧
      Image A W (Cut A W β) N j P θ B.α
  collapseSize : ∀ {Z M τ}, A.size Z M τ → τ < A.first Z → A.countable Z M
  /-- Rasiowa–Sikorski inside Z, and outer generic existence. -/
  countGen : ∀ {Z M P}, A.countable Z M → A.poset M P →
    ∀ p, A.cond P p → ∃ g, Z g ∧ Through A M P g p
  outerGen : ∀ {W P}, A.poset W P → ∀ q, A.cond P q → ∃ G, Through A W P G q
  jensen : ∀ {Z M N j P θ g}, A.verifies Z (j.obj P) (j.ord θ) →
    A.target Z N (j.obj P) (j.ord θ) → A.full Z M → A.countable Z M →
    A.elem M N j → A.internal Z M N j → A.tall M θ → A.poset M P → Z g → Gen A M P g →
    ∀ κ α, κ < α → A.tall M α →
    ∃ q, A.cond (j.obj P) q ∧ ∀ G, Through A Z (j.obj P) G q →
      ∃ e, A.elem M N e ∧ A.internal (A.adjoin Z G) M N e ∧ e.obj P = j.obj P ∧ e.ord θ = j.ord θ ∧
        e.ord κ = j.ord κ ∧ e.ord α = j.ord α ∧ ∀ x, A.contains g x → A.contains G (e.obj x)
  /-- The ordinary name-by-name lift, performed in Z[G] using g ∈ Z. -/
  lift : ∀ {Z M N e P Q g G}, A.elem M N e → A.internal (A.adjoin Z G) M N e →
    A.poset Z Q → Z g → Gen A Z Q G → A.poset M P → A.poset N Q → e.obj P = Q →
    Gen A M P g → Gen A N Q G → (∀ x, A.contains g x → A.contains G (e.obj x)) →
    ∃ k, A.elem (A.adjoin M g) (A.adjoin N G) k ∧
      A.internal (A.adjoin Z G) (A.adjoin M g) (A.adjoin N G) k ∧
      ∀ b, A.tall M b → ∀ i, i ≤ b → k.ord i = e.ord i
  preserveFirst : ∀ {V P θ g}, A.verifies V P θ → Gen A V P g → A.first (A.adjoin V g) = A.first V
  /-- The forcing theorem, for a decided ordinal witnessing failure. -/
  decideFailure : ∀ {V P g κ a}, A.poset V P → Gen A V P g →
    ¬ AtRank A (A.adjoin V g) κ a →
    ∃ p, A.cond P p ∧ ∀ h, Through A V P h p → ¬ AtRank A (A.adjoin V h) κ a

variable {A} (R : Rules A)
variable {M N V W : World S} {P g : S} {κ a α θ : O}

omit [LT O] [LE O] [IsLinearOrder O] [LawfulOrderLT O] in
theorem down {A : Setting O S} (mv : Below M V) (h : Gen A V P g) : Gen A M P g :=
  ⟨h.1, fun D d => h.2 D (mv D d)⟩

include R in
omit [IsLinearOrder O] [LawfulOrderLT O] in
theorem ground_generic (s : Small A V P α) (cov : Below (Cut A V α) M) (h : Gen A M P g) :
    Gen A V P g :=
  ⟨h.1, fun D d dense => h.2 D (cov D ⟨d,R.denseRank s d dense⟩) dense⟩

include R in
omit [IsLinearOrder O] [LawfulOrderLT O] in
/-- The rank cut of the lifted set model is the real rank cut of
the forcing extension. Used separately on each side of the lift. -/
theorem exact_cut (mv : Below M V) (cov : Below (Cut A V α) M)
    (small : Small A V P α) (pm : A.poset M P) (gen : Gen A V P g) :
    Cut A (A.adjoin M g) α = Cut A (A.adjoin V g) α := by
  have h := down mv gen
  funext x
  apply propext
  refine ⟨fun hx => ⟨R.subextension mv pm small.2.1 h gen x hx.1,hx.2⟩, ?_⟩
  intro hx
  obtain ⟨n, hn, ev⟩ := R.names small gen x hx
  have mem := R.eval pm h n (cov n hn)
  rw [ev] at mem
  exact ⟨mem,hx.2⟩

include R in
/-- The modified map need not agree with j on all of M. Countability
below the actual first uncountable ordinal suffices. -/
theorem fix_below {e : Map O S} (el : A.elem M N e) (height : A.tall M α)
    (lt : A.first M < α) (i : O) (small : i < A.first M) : e.ord i = i := by
  induction i using R.wf.induction with
  | h i ih =>
    have low := lt_trans small lt
    have eq (t : O) (h : t < i) := ih t h (lt_trans h small)
    have mono := R.mono el height
    have pred := R.countEnum el height i small low
    by_cases left : i < e.ord i
    · obtain ⟨t, ti, val⟩ := pred _ left
      have := eq t ti
      grind
    by_cases right : e.ord i < i
    · have u := eq _ right
      have v := mono _ _ right (le_of_lt low)
      grind
    grind

omit [LE O] [IsLinearOrder O] [LawfulOrderLT O] in
private theorem nested {α a : O} (lt : ∀ x, x < a → x < α) :
    Cut A (Cut A V α) a = Cut A V a := by
  funext x
  exact propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,lt _ h.2⟩, h.2⟩⟩

private theorem trim {α a : O} (h : a < α) (eq : Cut A M α = Cut A V α) :
    Cut A M a = Cut A V a := by
  have less (x : O) (hx : x < a) := lt_trans hx h
  rw [← nested (A := A) (V := M) less,eq]
  exact nested less

include R in
/-- A condition-by-condition witness in the actual outer rank, with
Jensen's modification applied in Z alone. -/
theorem witness (unbd : A.unbounded V) (sc : A.verifies V P θ)
    (ge : GE A V (A.first V)) (ka : A.first V < a) (p : S) (hp : A.cond P p) :
    ∃ g, Through A V P g p ∧ AtRank A (A.adjoin V g) (A.first V) a := by
  obtain ⟨B⟩ := R.prepare unbd sc a ka
  have kα := lt_trans ka B.above
  have aγ := lt_trans B.above (lt_trans B.gap B.room)
  obtain ⟨W,β,j,vw,γβ,el,ownedJ,_,big⟩ := ge B.γ (lt_trans ka aγ)
  let Z := Cut A W β
  have zw : Below Z W := fun _ hx => hx.1
  have first : A.first Z = j.ord (A.first V) := (R.firstImage el).trans (congrArg j.ord B.firstCut)
  have full := B.recognize W β vw γβ (range_regular B.ranges)
  have size := B.bijection W β vw γβ
  have count : A.countable Z B.M :=
    R.collapseSize size (by rw [first]; exact lt_trans B.room big)
  have verifier : A.verifies Z (j.obj P) (j.ord θ) := R.transfer el (R.localize B B.large sc)
  obtain ⟨N,res,inZ,T⟩ := R.image B vw γβ el ownedJ B.target
  obtain ⟨g,zg,hg⟩ := R.countGen count B.forcing p hp
  have vg := ground_generic R B.small B.lower hg.1
  obtain ⟨q,pq,modified⟩ := R.jensen verifier T.target full count res inZ B.verifierIn B.forcing
    zg hg.1 _ _ kα B.height
  obtain ⟨G,outer⟩ := R.outerGen T.small.2.1 q pq
  have targetGen := down T.inW outer.1
  have zGen := down zw outer.1
  obtain ⟨e,ee,ownedE,ep,_,ek,ea,filt⟩ := modified G ⟨zGen,outer.2⟩
  obtain ⟨k,ke,ownedK,agree⟩ := R.lift ee ownedE T.forcingZ zg zGen B.forcing
    T.forcing ep hg.1 targetGen filt
  have incl := R.subextension zw T.forcingZ T.small.2.1 zGen outer.1
  have outerK := internal_up A incl ownedK
  have initial := R.genExt B.small.2.1 vg
  have last := R.genExt T.small.2.1 outer.1
  have composite := R.compose vw last
  have mid := R.intermediate initial composite
    (R.adjoinIn B.small.2.1 vg composite (R.extIn last g (zw g zg)))
  have αeq := (agree _ B.height _ (le_refl _)).trans ea
  have kk := (agree _ B.height _ (le_of_lt kα)).trans ek
  have ht := R.height B.forcing hg.1 B.height
  have mono := R.mono ke ht
  have ia := mono _ _ ka (le_of_lt B.above)
  have iα := mono _ _ B.above (le_refl _)
  have moved : a < k.ord (A.first V) := by rw [kk]; exact lt_trans aγ big
  have endmap := R.restrict ke ht _ (le_of_lt B.above)
  have endgraph := R.restrictGraph outerK ke ht _ (le_of_lt B.above)
  -- Restrict the exact α-cut to a. Only ordinals ≤ α are prescribed.
  rw [αeq] at iα
  rw [trim B.above (exact_cut R B.upper B.lower B.small B.forcing vg),
      trim iα (exact_cut R T.inW T.lower T.small T.forcing outer.1)] at endmap endgraph
  refine ⟨g,⟨vg,hg.2⟩,_,_,k,mid,lt_trans moved ia,endmap,endgraph,⟨lt_trans ka moved,?_⟩,moved⟩
  intro i hi
  have sm : i < A.first B.M := by rwa [B.first]
  have up : A.first B.M < B.α := by rwa [B.first]
  exact (agree _ B.height i (le_of_lt (lt_trans hi kα))).trans (fix_below R ee B.height up i sm)


include R in
/-- A failed instance in any generic extension would be forced below
one condition. The witness constructed through that condition refutes it. -/
theorem preserve (unbd : A.unbounded V) (sc : A.verifies V P θ) (pv : A.poset V P)
    (ge : GE A V (A.first V)) (generic : Gen A V P g) :
    GE A (A.adjoin V g) (A.first V) := by
  intro a ka
  apply Classical.byContradiction
  intro fail
  obtain ⟨p,hp,bad⟩ := R.decideFailure pv generic fail
  obtain ⟨h,through,ok⟩ := witness R unbd sc ge ka p hp
  exact bad h through ok

/-- Usuba's two separate forcing constructions and the preservation
of the *larger virtual* cardinal by the small initial collapse. -/
structure Inputs (A : Setting O S) where
  collapse : ∀ V κ, A.virtual V κ → ∃ Y, A.ext V Y ∧ A.first Y = κ ∧ GE A Y κ ∧
    ∀ lam : O, κ < lam → A.virtual V lam → A.virtual Y lam
  heights : ∀ V lam, A.virtual V lam → A.unbounded V
  iteration : ∀ V lam, A.virtual V lam → ∃ P θ g, A.poset V P ∧ A.verifies V P θ ∧
    Gen A V P g ∧ A.second (A.adjoin V g) = lam ∧ GE A (A.adjoin V g) lam

include R in
theorem q312 (U : Inputs A) {lam : O} (lt : κ < lam)
    (v₁ : A.virtual V κ) (v₂ : A.virtual V lam) :
    ∃ Y, A.ext V Y ∧ A.first Y = κ ∧ A.second Y = lam ∧
      GE A Y (A.first Y) ∧ GE A Y (A.second Y) := by
  obtain ⟨M,vm,fst,ge,larger⟩ := U.collapse V κ v₁
  have virt := larger _ lt v₂
  obtain ⟨P,θ,g,pm,sc,gen,snd,upper⟩ := U.iteration M _ virt
  have low := preserve R (U.heights M _ virt) sc pm (by rwa [fst]) gen
  have eq := R.preserveFirst sc gen
  exact ⟨_, R.compose vm (R.genExt pm gen), eq.trans fst, snd,
    by rw [eq]; exact low, by rw [snd]; exact upper⟩

#print axioms internal_up
#print axioms range_regular
#print axioms ground_generic
#print axioms exact_cut
#print axioms fix_below
#print axioms witness
#print axioms preserve
#print axioms q312
end TwoCardinals
