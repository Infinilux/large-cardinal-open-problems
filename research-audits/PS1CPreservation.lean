import PS1CNameCounts
import PS1CSingularLimitCheck

/-!
# PS1C §2: the regular, singular and inactive limit cases

Compile after PS1CCodingIteration, PS1CNameCounts and the earlier
PS1CSingularLimitCheck (each needs its .olean on LEAN_PATH).

The arguments on functions are interpreted in the *current* extension
at a cut; ordinal lines of separate cuts are local, not a claim that
all maps between ground sets in the final universe belong to earlier
models. We pass existence of cofinal maps between cuts only via explicit
factorization and local preservation hypotheses. This is a check of the
paper-level argument, not a construction of forcing semantics.

No prefix is assumed to preserve cardinals. The proof uses ground
regularity for tables of possible values, the local stage rule,
closed-tail factorization, and presentation size estimates. The second
part derives the estimates from the name-counting file.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PS1CCodingIteration.Preservation
open Std NameCounts
universe u

variable {C : Type u} [LE C] [LT C] (R : Ranks C)

/-- The lines used here are infinite limit ordinals. Successor
ordinals have fixed cofinality one and require no argument. -/
structure Line where
  U : Type u
  lt : U → U → Prop
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  tri : ∀ x y, lt x y ∨ x = y ∨ lt y x
  asymm : ∀ {x y}, lt x y → ¬ lt y x
  later : ∀ x, ∃ y, lt x y
  point : U

def Unbounded {I : Type u} (L : Line.{u}) (f : I → L.U) : Prop :=
  @PS1CSingularLimit.Cofinal _ ⟨L.lt⟩ _ f

def Surj {I J : Type u} (f : I → J) : Prop := ∀ j, ∃ i, f i = j

/-- `reg` is ground regularity. Existing ground retractions to smaller
cardinals, cofinal sequences at singulars and injections of proper
initial segments into smaller cardinals remain available even in a
possibly collapsing extension. -/
structure View (reg : C → Prop) where
  ord : C → Line.{u}
  down : ∀ a b, a ≤ b → ∃ f : (ord b).U → (ord a).U, Surj f
  singular : ∀ a, ¬ reg a → ∃ d, d < a ∧
    ∃ f : (ord d).U → (ord a).U, Unbounded (ord a) f
  init : ∀ a, ¬ reg a → ∀ i : (ord a).U, ∃ d, d < a ∧
    ∃ f : {j : (ord a).U // (ord a).lt j i} → (ord d).U, Inj f

variable {reg : C → Prop}
def Short (Y : View reg) (d r : C) : Prop :=
  ∃ f : (Y.ord d).U → (Y.ord r).U, Unbounded (Y.ord r) f

def Preserves (Y : View reg) : Prop := ∀ r, reg r → ∀ d, d < r → ¬ Short Y d r

theorem enlarge_domain {I J : Type u} (L : Line.{u}) (e : I → J) (he : Inj e)
    (f : I → L.U) (hf : Unbounded L f) : ∃ g : J → L.U, Unbounded L g := by
  classical
  let g j := if h : ∃ i, e i = j then f (Classical.choose h) else L.point
  refine ⟨g,?_⟩
  intro x
  obtain ⟨i,h⟩ := hf x
  have hex : ∃ k, e k = e i := ⟨i,rfl⟩
  refine ⟨e i,?_⟩
  unfold g
  rw [dite_eq_left hex, he _ i (Classical.choose_spec hex)]
  exact h

/-- Handle the delicate τ-to-τ⁺ case. There is no monotonicity
assumption on the given sequence. No shortening is postulated. -/
theorem singular_exclusion (Y : View reg) {a r : C} (hs : ¬ reg a)
    (shorter : ∀ d, d < a → ¬ Short Y d r) : ¬ Short Y a r := by
  rintro ⟨f,hf⟩
  obtain ⟨d,hd,s,hcof⟩ := Y.singular a hs
  apply shorter d hd
  refine @PS1CSingularLimit.shorten_cofinal (Y.ord d).U (Y.ord a).U (Y.ord r).U
    ⟨(Y.ord a).lt⟩ ⟨(Y.ord r).lt⟩ (Y.ord r).trans f hf s hcof ?_ (Y.ord r).tri
  intro i hi
  obtain ⟨k,hk,g,hg⟩ := Y.init a hs i
  exact shorter k hk (enlarge_domain (Y.ord r) g hg (fun j => f j.val) hi)

variable [IsLinearOrder C] [LawfulOrderLT C]

/-- Every old cardinal remains a cardinal: even a collapse of a
singular b onto a < b would collapse the old regular a⁺. -/
theorem no_collapse (successors : ∀ a, reg (R.succ a)) {Y : View reg}
    (good : Preserves Y) {a b : C} (h : a < b)
    (f : (Y.ord a).U → (Y.ord b).U) : ¬ Surj f := by
  intro hs
  obtain ⟨p,hp⟩ := Y.down _ _ (R.least h)
  apply good _ (successors a) a (R.advance a)
  refine ⟨fun i => p (f i),?_⟩
  intro x
  obtain ⟨y,hy⟩ := (Y.ord (R.succ a)).later x
  obtain ⟨z,hz⟩ := hp y
  obtain ⟨i,hi⟩ := hs z
  exact ⟨i,by change (Y.ord (R.succ a)).lt x (p (f i)); rw [hi,hz]; exact hy⟩

/-- An arbitrary old cofinality cannot decrease. Take the old increasing
cofinal enumeration and for each new term choose an old index strictly
above it. The resulting index sequence is cofinal. -/
theorem no_cf_drop {Y : View reg} (good : Preserves Y) {r d : C} (hr : reg r)
    (hd : d < r) (L : Line.{u}) (old : (Y.ord r).U → L.U)
    (mono : ∀ i j, (Y.ord r).lt i j → L.lt (old i) (old j)) (cof : Unbounded L old)
    (f : (Y.ord d).U → L.U) : ¬ Unbounded L f := by
  intro hf
  let g (x : (Y.ord d).U) := Classical.choose (cof (f x))
  have hg (x) : L.lt (f x) (old (g x)) := Classical.choose_spec (cof (f x))
  apply good r hr d hd
  refine ⟨g,?_⟩
  intro i
  obtain ⟨j,hj⟩ := hf (old i)
  have h := L.trans hj (hg j)
  refine ⟨j,?_⟩
  rcases (Y.ord r).tri i (g j) with h' | h' | h'
  · exact h'
  · rw [← h'] at h; exact (L.asymm h h).elim
  · exact (L.asymm h (mono _ _ h')).elim

/-- If a dense presentation has size p, a name for a d-sequence into r
is bounded coordinatewise by an old d×p table: each condition decides
at most one value per argument. Unused entries may be padded. Ground
regularity bounds each ground table whose two dimensions are < r.
The table predicate prevents silently applying old regularity to a
new family of ordinals. -/
structure Decisions (Y : View reg) (p : C) where
  old : ∀ d r, ((Y.ord d).U → (Y.ord p).U → (Y.ord r).U) → Prop
  possible : ∀ d r (f : (Y.ord d).U → (Y.ord r).U),
    ∃ F, old d r F ∧ ∀ i, ∃ j, f i = F i j
  regular : ∀ d r, reg r → d < r → p < r → ∀ F, old d r F →
    ∃ b, ∀ i j, ¬ (Y.ord r).lt b (F i j)

theorem cc {Y : View reg} {p r d : C} (N : Decisions Y p) (h : reg r)
    (hd : d < r) (hp : p < r) : ¬ Short Y d r := by
  rintro ⟨f,hf⟩
  obtain ⟨F,old,cover⟩ := N.possible d r f
  obtain ⟨b,hb⟩ := N.regular d r h hd hp F old
  obtain ⟨i,hi⟩ := hf b
  obtain ⟨j,hj⟩ := cover i
  rw [hj] at hi
  exact hb i j hi

def Accumulates (A : C → C → Prop) (a : C) : Prop :=
  ∀ d, d < a → ∃ s t, d < s ∧ s < a ∧ A s t

theorem ends_below {A : C → C → Prop} (gaps : Gaps A) {a : C}
    (lim : Accumulates A a) {s t : C} (hs : s < a) (h : A s t) : t < a := by
  obtain ⟨b,z,hb,he,hz⟩ := lim s hs
  exact lt_trans (gaps.2.2 h hz hb) he

/-- `cut` transfers a cofinal d-sequence to an earlier cut if all stages
from that cut to the given cut are strictly above d. -/
structure Process (R : Ranks C) (reg : C → Prop) (A : C → C → Prop) (size : C → C) where
  atCut : C → View reg
  last : View reg
  decisions : ∀ a, Decisions (atCut a) (size a)
  trivial : ∀ a, (∀ s t, s < a → ¬ A s t) → Preserves (atCut a)
  cut : ∀ a b, a ≤ b → ∀ d r, (∀ s t, a ≤ s → s < b → A s t → d < s) →
    Short (atCut b) d r → Short (atCut a) d r
  tail : ∀ a d r, (∀ s t, a ≤ s → A s t → d < s) →
    Short last d r → Short (atCut a) d r

/-- At the inner level this is the *single* Add preservation result.
At the outer level it is proved below, not assumed for ordinary blocks. -/
def OneStep {A : C → C → Prop} {size : C → C} (P : Process R reg A size) : Prop :=
  ∀ s t, A s t → Preserves (P.atCut s) → Preserves (P.atCut (R.succ s))

/-- The two bounds used only at proper limits of active stages. -/
structure Widths (R : Ranks C) (reg : C → Prop) (A : C → C → Prop)
    (size : C → C) : Prop where
  regular : ∀ a, Accumulates A a → (∃ d, d < a) → reg a → size a ≤ a
  general : ∀ a, Accumulates A a → (∃ d, d < a) → size a ≤ R.succ a

section Induction
variable {A : C → C → Prop} {size : C → C}
  (P : Process R reg A size) (W : Widths R reg A size) (one : OneStep R P)

include W one in
theorem prefix_regular (a : C) : Preserves (P.atCut a) := by
  classical
  induction a using R.wf.induction with
  | h a ih =>
    by_cases earlier : ∃ d, d < a
    · by_cases acc : Accumulates A a
      · intro r hr d hdr
        have no_short (e : C) (he : e < a) (her : e < r) :
            ¬ Short (P.atCut a) e r := by
          obtain ⟨s,_,hes,hsa,_⟩ := acc e he
          exact fun bad => ih s hsa r hr e her
            (P.cut s a (le_of_lt hsa) e r (fun _ _ h _ _ => lt_of_lt_of_le hes h) bad)
        rcases lt_trichotomy d a with h | h | h
        · exact no_short d h hdr
        · subst d
          by_cases regular : reg a
          · exact cc (P.decisions a) hr hdr (lt_of_le_of_lt (W.regular a acc earlier regular) hdr)
          · -- The only hard boundary (target a⁺); shortening actually
            -- works for every target above the singular cut.
            exact singular_exclusion _ regular (fun e he => no_short e he (lt_trans he hdr))
        · exact cc (P.decisions a) hr hdr
            (lt_of_le_of_lt (le_trans (W.general a acc earlier) (R.least h)) hdr)
      · -- The active indices are bounded. The potential last index b
        -- may itself be active. Factor on the correct side of it.
        have hb : ∃ b, b < a ∧ ¬ ∃ s t, b < s ∧ s < a ∧ A s t := by
          by_cases he : ∃ b, b < a ∧ ¬ ∃ s t, b < s ∧ s < a ∧ A s t
          · exact he
          · apply False.elim; apply acc; intro d hd
            exact Classical.byContradiction (fun hn => he ⟨d,hd,hn⟩)
        obtain ⟨b,hba,hn⟩ := hb
        intro r hr d hd bad
        by_cases act : ∃ t, A b t
        · obtain ⟨t,ht⟩ := act
          exact one b t ht (ih b hba) r hr d hd
            (P.cut _ a (R.least hba) d r (fun s z hs he h =>
              (hn ⟨s,z,lt_of_lt_of_le (R.advance b) hs,he,h⟩).elim) bad)
        · refine ih b hba r hr d hd (P.cut b a (le_of_lt hba) d r ?_ bad)
          intro s z hs he h
          rcases le_iff_lt_or_eq.mp hs with hbs | hbs
          · exact (hn ⟨s,z,hbs,he,h⟩).elim
          · subst s; exact (act ⟨z,h⟩).elim
    · exact P.trivial _ (fun s _ hs => (earlier ⟨s,hs⟩).elim)

include W one in
theorem final_regular : Preserves P.last := by
  intro r hr d hd bad
  exact prefix_regular R P W one (R.succ d) r hr d hd
    (P.tail _ d r (fun _ _ hs _ => lt_of_lt_of_le (R.advance d) hs) bad)
end Induction

/-! ### The size estimates at limits of active stages -/

variable (D : Coding R) (K : Scale R)
  {A : C → C → Prop} {size : C → C} {W : State R}

/-- Easton support at regular accumulation cuts in addition to the
active cuts. The arrays code only conditions, over the ground W of
the segment. No power-set enumerations from later extensions are needed. -/
structure Supports (W : State R) (reg : C → Prop) (A : C → C → Prop) (size : C → C) where
  H : Histories R A size
  ground : InGround R D H W
  regular : ∀ a, Accumulates A a → (∃ d, d < a) → reg a → ∀ p,
    ∃ y, y < a ∧ ∀ s z q v, H.entry a p s z q v → s ≤ y

section Estimates
variable (J : Supports R D W reg A size) (gaps : Gaps A)
  (high : ∀ s t, A s t → ∀ n, s ≤ n → GCH R W n)

variable (env : Envelope R W A)

include gaps J in
theorem support_at_limit (a : C) (lim : Accumulates A a)
    (nonempty : ∃ d, d < a) (ha : reg a) (p : R.U (size a)) :
    ∃ z, z < a ∧ Fits R J.H z a p := by
  obtain ⟨y,hy,hs⟩ := J.regular a lim nonempty ha p
  obtain ⟨z,t,hz,hza,hzt⟩ := lim y hy
  exact ⟨z,hza,fun s k q v he => le_of_lt (gaps.2.2
    (J.H.legal _ _ _ _ _ _ he).2 hzt (lt_of_le_of_lt (hs s k q v he) hz))⟩

include K J gaps high env in
theorem width_at_regular_limit (a : C) (lim : Accumulates A a)
    (nonempty : ∃ d, d < a) (ha : reg a) : size a ≤ a := by
  rcases J.H.presentation a with small | ext
  · exact small a
  have sh : Smaller (A := A) (size := size) a :=
    fun s t _ h => active_size R D J.H K gaps J.ground env s t h
  -- For each condition choose its own active bound z<a above the
  -- support, then encode (z, index of its incidence set below z).
  have fit (p : R.U (size a)) :
      ∃ z, z < a ∧ Fits R J.H z a p ∧ W.cont z ≤ a := by
    obtain ⟨y,hy,hyf⟩ := support_at_limit R D J gaps a lim nonempty ha p
    obtain ⟨z,t,hyz,hza,ht⟩ := lim y hy
    exact ⟨z,hza,fun s k q v h => le_trans (hyf s k q v h) (le_of_lt hyz),
      le_trans (le_of_eq (high z t ht z (le_refl _))) (R.least hza)⟩
  let z p := Classical.choose (fit p)
  have hz (p) : z p < a ∧ Fits R J.H (z p) a p ∧ W.cont (z p) ≤ a :=
    Classical.choose_spec (fit p)
  have hex p := (W.complete _ _).mp (J.ground (z p) a p)
  let num p := Classical.choose (hex p)
  have hn p : W.list (z p) (num p) = packed R D J.H (z p) a p :=
    Classical.choose_spec (hex p)
  let f (p : R.U (size a)) := D.pair a
    (D.idx a ⟨z p,(hz p).1⟩,D.up (hz p).2.2 (num p))
  have drop {x y : C} (he : x = y) {u : R.U (W.cont x)} {v : R.U (W.cont y)}
      {b : W.cont x ≤ a} {b' : W.cont y ≤ a}
      (eq : D.up b u = D.up b' v) {p q : R.U (size a)}
      (hp : Fits R J.H x a p) (hq : Fits R J.H y a q)
      (hu : W.list x u = packed R D J.H x a p)
      (hv : W.list y v = packed R D J.H y a q) : p = q := by
    subst y
    exact recover R D J.H gaps sh hp hq
      (hu.symm.trans ((congrArg (W.list x) (D.up_inj b _ _ eq)).trans hv)) ext
  refine (K.compare _ _).mpr ⟨f,?_⟩
  intro p q he
  have hpair := Prod.mk.inj (D.pair_inj a _ _ he)
  have hez : z p = z q := congrArg Subtype.val (D.idx_inj a _ _ hpair.1)
  exact drop hez hpair.2 (hz p).2.1 (hz q).2.1 (hn p) (hn q)

include K J gaps high env in
theorem calculated_widths : Widths R reg A size := by
  refine ⟨width_at_regular_limit R D K J gaps high env,?_⟩
  intro a ha he
  obtain ⟨d,hd⟩ := he
  obtain ⟨s,t,_,hs,ht⟩ := ha d hd
  have bound := bounded_size R D J.H K gaps J.ground env a a
    (fun _ _ h h' => le_of_lt (ends_below gaps ha h h'))
  rw [high s t ht a (le_of_lt hs)] at bound
  exact bound
end Estimates
/-! ### Two levels of the preservation induction -/

/-- For Add(s,s⁺⁺), closure settles short sequences. For long ones,
the s⁺-chain condition lets each deciding antichain be listed with
only s entries, even though the forcing has size s⁺⁺. -/
structure CohenStep (P : Process R reg A size) : Prop where
  closed : ∀ s t, A s t → Preserves (P.atCut s) → ∀ d r, d < s →
    Short (P.atCut (R.succ s)) d r → Short (P.atCut s) d r
  antichains : ∀ s t, A s t → Preserves (P.atCut s) →
    Nonempty (Decisions (P.atCut (R.succ s)) s)

theorem cohen_preserves (P : Process R reg A size) (F : CohenStep R P) :
    OneStep R P := by
  intro s t h good r hr d hd bad
  rcases le_total (a := r) (b := s) with hle | hge
  · exact good r hr d hd (F.closed s t h good d r (lt_of_lt_of_le hd hle) bad)
  · rcases le_iff_lt_or_eq.mp hge with hlt | he
    · obtain ⟨N⟩ := F.antichains s t h good
      exact cc N hr hd hlt bad
    · subst s; exact good r hr d hd (F.closed r t h good d r hd bad)

variable (S : Suprema R) (L : Plan R)

/-- On infinite exponents. Finite nonzero exponents of any infinite
cardinal are already the cardinal itself. -/
def SmallPowers (X : State R) (r : C) := ∀ n, n < r → X.exp r n = r

theorem powers_of_pred {X : State R} {p r : C}
    (hr : r = R.succ p) (h : GCH R X p) : SmallPowers R X r := by
  intro n hn
  have hnp : n ≤ p := not_lt.mp (fun hp => not_le_of_gt hn
    (le_trans (le_of_eq hr) (R.least hp)))
  have hv : X.cont p = r := h.trans hr.symm
  rw [← hv,X.expPower hnp]

/-- This is the standard single-step input in its conditional form:
the r⁺-cc bound for Add(r,r⁺⁺) is usable only once r^<r = r has
been established. In particular, `cc_if` is not an unconditional
claim about the intermediate universes. -/
structure AddBackground (X : State R) {l : C} (d : Bits R l)
    {width : C → C} (P : Process R reg (Slots R S l d) width) : Prop where
  closed : ∀ s t, Slots R S l d s t → Preserves (P.atCut s) → ∀ a b, a < s →
    Short (P.atCut (R.succ s)) a b → Short (P.atCut s) a b
  cc_if : ∀ s t, Slots R S l d s t → Preserves (P.atCut s) →
    ∃ Z : State R, (∀ n, Nonempty (Nice R D X Z (width s) n)) ∧
        (SmallPowers R Z s → Nonempty (Decisions (P.atCut (R.succ s)) s))

/-- The local Add iteration, for *any* binary array. Preservation
therefore does not rely on the list already being complete. -/
structure Block (X : State R) (l : C) (out : View reg) where
  bits : Bits R l
  width : C → C
  stages : Process R reg (Slots R S l bits) width
  same : stages.last = out
  supports : Supports R D X reg (Slots R S l bits) width
  adds : AddBackground R D S X bits stages

include K in
theorem verify_adds {l : C} {Y : View reg} (I : Block R D S W l Y)
    (high : ∀ n, beginAt R S l ≤ n → GCH R W n) :
    CohenStep R I.stages := by
  refine ⟨I.adds.closed,?_⟩
  intro s t ha pre
  obtain ⟨Z,names,cc_if⟩ := I.adds.cc_if s t ha pre
  apply cc_if
  obtain ⟨i,hs,ht⟩ := ha
  subst s
  apply powers_of_pred R (slot_succ R S l i (I.bits i))
  have bound := bounded_size R D I.supports.H K (slot_gaps R S I.bits)
    I.supports.ground (slot_envelope R S I.bits high) _ _ (earlier_slots R S I.bits i)
  rw [high _ (begin_cut R S l i)] at bound
  let p := predSlot R S l i (I.bits i)
  have gap : R.succ (cut R S l i) < p := slot_gap R S l i _
  have hb : beginAt R S l ≤ p := le_trans (begin_cut R S l i)
    (le_of_lt (lt_trans (R.advance _) gap))
  obtain ⟨N⟩ := names p
  exact le_antisymm (le_trans (count_nice R D K N (le_refl p)
    (le_trans bound (le_of_lt gap))) (le_of_eq (high p hb))) (Z.cantor p)

include K in
theorem block_preserves {l : C} {Y : View reg} (I : Block R D S W l Y)
    (high : ∀ n, beginAt R S l ≤ n → GCH R W n) :
    Preserves Y := by
  have h (s t : C) (hs : Slots R S l I.bits s t) (n : C) (hn : s ≤ n) :=
    high n (le_trans (le_of_lt (slots_above R S I.bits hs)) hn)
  have widths := calculated_widths R D K I.supports (slot_gaps R S I.bits) h
    (slot_envelope R S I.bits high)
  rw [← I.same]
  exact final_regular R I.stages widths
    (cohen_preserves R I.stages (verify_adds R D K S I high))

/-- Ordinary stages give the ordinary block presentation over the
intermediate universe X and its nice names over the original ground.
Only accepted *preparatory* stages are tested for preservation. -/
structure Rules (W : State R) (P : Process R reg (Live R S L) size) : Prop where
  ordinary : ∀ l, Active R S L (beginAt R S l) l →
    Preserves (P.atCut (beginAt R S l)) →
    ∃ X : State R, (∀ n, Nonempty (Nice R D W X (size (beginAt R S l)) n)) ∧
      Nonempty (Block R D S X l (P.atCut (R.succ (beginAt R S l))))
  prep : ∀ a t, Active R S L a t → L.pick a = some t →
    Preserves (P.atCut a) → Preserves (P.atCut (R.succ a))

section Integrated
variable (P : Process R reg (Live R S L) size)
    (J : Supports R D W reg (Live R S L) size)
    (gch : ∀ n, GCH R W n) (rules : Rules R D S L W P)

include K J gch rules in
theorem outer_step : OneStep R P := by
  rintro a _ ⟨l,ha,_⟩ good
  rcases ((active_iff R S L a l).mp ha).1 with he | hp
  · subst a
    obtain ⟨X,nice,⟨I⟩⟩ := rules.ordinary l ha good
    have bound := bounded_size R D J.H K (live_gaps R S L) J.ground
      (live_envelope R S L gch) (beginAt R S l) (startBound R S l)
      (by
        rintro a _ hs ⟨k,hk,rfl⟩
        exact (ordinary_prior R S L ha hk hs).2)
    rw [gch] at bound
    apply block_preserves R D K S I
    intro n hn
    obtain ⟨N⟩ := nice n
    have small := le_trans bound (le_trans (le_of_lt (begin_gap R S l)) hn)
    exact le_antisymm (le_trans (count_nice R D K N (le_refl n) small)
      (le_of_eq (gch n))) (X.cantor n)
  · exact rules.prep _ _ ha hp good

include K J gch rules in
theorem all_regular : (∀ a, Preserves (P.atCut a)) ∧ Preserves P.last := by
  have width := calculated_widths R D K J (live_gaps R S L)
    (fun _ _ _ n _ => gch n) (live_envelope R S L gch)
  have step := outer_step R D K S L P J gch rules
  exact ⟨prefix_regular R P width step,final_regular R P width step⟩

include K J gch rules in
theorem all_cardinals (successors : ∀ a, reg (R.succ a)) :
    ∀ a b, a < b → ∀ f : (P.last.ord a).U → (P.last.ord b).U, ¬ Surj f := by
  intro a b h f
  exact no_collapse R successors (all_regular R D K S L P J gch rules).2 h f

include K J gch rules in
theorem all_cofinalities {r d : C} (hr : reg r) (hd : d < r)
    (U : Line.{u}) (old : (P.last.ord r).U → U.U)
    (mono : ∀ i j, (P.last.ord r).lt i j → U.lt (old i) (old j)) (cof : Unbounded U old)
    (f : (P.last.ord d).U → U.U) : ¬ Unbounded U f :=
  no_cf_drop (all_regular R D K S L P J gch rules).2 hr hd U old mono cof f

end Integrated

#print axioms singular_exclusion
#print axioms no_collapse
#print axioms no_cf_drop
#print axioms prefix_regular
#print axioms width_at_regular_limit
#print axioms calculated_widths
#print axioms cohen_preserves
#print axioms powers_of_pred
#print axioms verify_adds
#print axioms block_preserves
#print axioms outer_step
#print axioms all_regular
#print axioms all_cardinals
#print axioms all_cofinalities

end PS1CCodingIteration.Preservation
