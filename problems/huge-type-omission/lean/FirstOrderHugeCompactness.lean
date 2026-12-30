import Mathlib.ModelTheory.Ultraproducts
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Boney–Osinski, Question 4.7. The language below is genuinely finitary;
the sole omitted type has exactly one free variable. -/
namespace HugeOmission
open FirstOrder FirstOrder.Language Set Filter Cardinal
universe u

variable {A J : Type u}

/-- The subtheory local to an index is the union of the pieces it indexes. -/
def piece {L : Language} (T : A → L.Theory) (s : Set A) : L.Theory :=
  {φ | ∃ a ∈ s, φ ∈ T a}

def total {L : Language} (T : A → L.Theory) (idx : J → Set A) : L.Theory :=
  {φ | ∃ j, φ ∈ piece T (idx j)}

def Omits {L : Language} (p : A → L.Formula Unit) (s : Set A)
    (M : Type u) [L.Structure M] : Prop :=
  ∀ x : M, ∃ a ∈ s, ¬ (p a).Realize (fun _ => x)

def HasOmittingModel {L : Language.{u,u}} (T : L.Theory)
    (p : A → L.Formula Unit) (s : Set A) : Prop :=
  ∃ (M : Type u) (_ : Nonempty M) (str : L.Structure M),
    (∀ φ ∈ T, @Sentence.Realize L M str φ) ∧ @Omits A L p s M str

/-- Pair arguments are unordered and distinct, implemented by symmetry. -/
def ContainsStrongClub (κ : Cardinal.{u}) (idx : J → Set A) (C : Set J) : Prop :=
  ∃ G : A → A → Set A, (∀ a b, G a b = G b a) ∧
    (∀ a b, #(G a b) < κ) ∧
    ∀ j, (idx j).Infinite → (∀ a ∈ idx j, ∀ b ∈ idx j, a ≠ b → G a b ⊆ idx j) → j ∈ C

/-- Single-universe version of Definition 4.1(iv), with arbitrary theory pieces. -/
def Compact (κ : Cardinal.{u}) (idx : J → Set A) : Prop :=
  ∀ (L : Language.{u,u}) (T : A → L.Theory) (p : A → L.Formula Unit),
    ContainsStrongClub κ idx {j | HasOmittingModel (piece T (idx j)) p (idx j)} →
    HasOmittingModel (total T idx) p univ

inductive Fn (J A : Type u) : Nat → Type u
| name (f : J → A) : Fn J A 0
inductive Rel (J A : Type u) : Nat → Type u
| flag (X : Set J) : Rel J A 0
| miss (a : A) : Rel J A 1

abbrev lang (J A : Type u) : Language.{u,u} := ⟨Fn J A, Rel J A⟩

def flag (X : Set J) : (lang J A).Sentence :=
  Relations.formula (L := lang J A) (Rel.flag X) Fin.elim0

def predF {β : Type} (a : A) (t : (lang J A).Term β) : (lang J A).Formula β :=
  Relations.formula₁ (L := lang J A) (Rel.miss a) t

def name (f : J → A) : (lang J A).Term Empty :=
  .func (.name f) Fin.elim0

def ty (a : A) : (lang J A).Formula Unit := predF a (.var ())

@[instance_reducible] def atPoint (idx : J → Set A) (j : J) : (lang J A).Structure (J → A) where
  funMap := fun {_} f => match f with
    | .name g => fun _ => g
  RelMap := fun {_} r => match r with
    | .flag X => fun _ => j ∈ X
    | .miss a => fun t => t 0 j ∈ idx j ∧ t 0 j ≠ a

def Base (idx : J → Set A) : (lang J A).Theory :=
  {φ | ∀ j, @Sentence.Realize _ (J → A) (atPoint idx j) φ}

def block (idx : J → Set A) (initial : A → Set A) (a : A) : (lang J A).Theory :=
  Base idx ∪ {flag {j | a ∈ idx j}, flag {j | initial a ⊆ idx j}}

private theorem point_flag (idx : J → Set A) (j : J) (X : Set J) :
    @Sentence.Realize _ (J → A) (atPoint idx j) (flag X) ↔ j ∈ X := Iff.rfl

private theorem point_ty (idx : J → Set A) (j : J) (a : A) (f : J → A) :
    @Formula.Realize _ (J → A) (atPoint idx j) _ (ty a) (fun _ => f) ↔
       f j ∈ idx j ∧ f j ≠ a := Iff.rfl

private theorem strong_local [Nonempty A] (idx : J → Set A) (κ : Cardinal)
    (hk : ℵ₀ ≤ κ) (initial : A → Set A) (hsmall : ∀ a, #(initial a) < κ) :
    ContainsStrongClub κ idx {j | HasOmittingModel (piece (block idx initial) (idx j))
      ty (idx j)} := by
  classical
  refine ⟨fun a b => initial a ∪ initial b, fun _ _ => union_comm _ _,
    fun a b => (mk_union_le _ _).trans_lt (add_lt_of_lt hk (hsmall a) (hsmall b)), ?_⟩
  intro j hinf hclosed
  refine ⟨J → A, inferInstance, atPoint idx j, ?_, ?_⟩
  · rintro φ ⟨a, ha, h | h⟩
    · exact h j
    · rcases h with h | h
      · exact h ▸ (point_flag idx j _).2 ha
      · obtain ⟨b, hb, hba⟩ := hinf.nontrivial.exists_ne a
        exact (Set.mem_singleton_iff.mp h) ▸ (point_flag idx j _).2
          (fun _ hx => hclosed a ha b hb hba.symm (Or.inl hx))
  · intro f
    by_cases hf : f j ∈ idx j
    · exact ⟨f j, hf, fun h => ((point_ty idx j _ _).1 h).2 rfl⟩
    · obtain ⟨a, ha⟩ := hinf.nonempty
      exact ⟨a, ha, fun h => hf ((point_ty idx j _ _).1 h).1⟩

/-- A measurement-theoretic conclusion, using mathlib's actual Ultrafilter. -/
def Fine (idx : J → Set A) (U : Ultrafilter J) : Prop :=
  ∀ a, {j | a ∈ idx j} ∈ U
def Normal (idx : J → Set A) (U : Ultrafilter J) : Prop :=
  ∀ f : J → A, {j | f j ∈ idx j} ∈ U → ∃ a, {j | f j = a} ∈ U

private theorem get_measure [Nonempty A] (κ : Cardinal) (hk : ℵ₀ ≤ κ)
    (idx : J → Set A) (cover : ∀ a, ∃ j, a ∈ idx j)
    (hc : Compact κ idx) (initial : A → Set A) (hsmall : ∀ a, #(initial a) < κ) :
    ∃ U : Ultrafilter J, Fine idx U ∧ Normal idx U ∧
      ∀ a, {j | initial a ⊆ idx j} ∈ U := by
  classical
  obtain ⟨M, _, str, hT, hp⟩ := hc _ _ _ (strong_local idx κ hk initial hsmall)
  let := str
  have hblock (a : A) (φ : (lang J A).Sentence) (hφ : φ ∈ block idx initial a) :
      M ⊨ φ := by
    obtain ⟨j, hj⟩ := cover a
    exact hT φ ⟨j, a, hj, hφ⟩
  have diag (φ : (lang J A).Sentence) (hφ : φ ∈ Base idx) : M ⊨ φ :=
    hblock (Classical.arbitrary A) φ (Or.inl hφ)
  let yes (X : Set J) : Prop := M ⊨ flag (A := A) X
  have hy : yes univ := diag _ (fun _ => (point_flag _ _ _).2 trivial)
  have hm {X Y : Set J} (hxy : X ⊆ Y) : yes X → yes Y := by
    apply (Sentence.realize_imp M).1 (diag ((flag X).imp (flag Y)) ?_)
    intro j; let := atPoint idx j
    apply (Sentence.realize_imp (J → A)).2
    exact fun h => hxy (a := j) h
  have hi (X Y : Set J) : yes X → yes Y → yes (X ∩ Y) := by
    have hs := diag ((flag X).imp ((flag Y).imp (flag (X ∩ Y)))) (by
      intro j; let := atPoint idx j
      simp only [Sentence.realize_imp]
      exact fun x y => ⟨x,y⟩)
    simpa only [Sentence.realize_imp] using hs
  have hn (X : Set J) : yes Xᶜ ↔ ¬yes X := by
    have hs := diag ((flag Xᶜ).iff (flag X).not) (by
      intro j; let := atPoint idx j
      simp only [Sentence.realize_iff, Sentence.realize_not]
      exact Iff.rfl)
    simpa only [Sentence.realize_iff, Sentence.realize_not] using hs
  let F : Filter J := {
    sets := {X | yes X}
    univ_sets := hy
    sets_of_superset := fun hx h => hm h hx
    inter_sets := fun hx hy => hi _ _ hx hy }
  let U := Ultrafilter.ofComplNotMemIff F (fun X => (hn X).not.trans not_not)
  refine ⟨U, fun a => hblock a _ (Or.inr (Or.inl rfl)), ?_,
    fun a => hblock a _ (Or.inr (Or.inr rfl))⟩
  intro f hreg
  let x := (name f).realize (default : Empty → M)
  obtain ⟨a, _, hmiss⟩ := hp x
  refine ⟨a, ?_⟩
  have hs := diag ((flag {j | f j ∈ idx j}).imp
    ((predF a (name f)).not.imp (flag {j | f j = a}))) (by
      intro j; let := atPoint idx j
      simp only [Sentence.realize_imp, Sentence.realize_not]
      change f j ∈ idx j → ¬ (f j ∈ idx j ∧ f j ≠ a) → f j = a
      exact fun h h' => by_contra (fun hn => h' ⟨h, hn⟩))
  simp only [Sentence.realize_imp, Sentence.realize_not] at hs
  have hx : (ty (J := J) a).Realize (fun _ => x) ↔ M ⊨ predF a (name f) := by
    unfold ty predF Sentence.Realize
    rw [Formula.realize_rel₁ (L := lang J A), Formula.realize_rel₁ (L := lang J A)]
    rfl
  exact hs hreg (hmiss ∘ hx.mpr)


/-- Compactness itself rules out missing labels, even if the index set was not
initially assumed to cover the whole target. An everywhere-true type is not omissible. -/
theorem compact_cover (κ : Cardinal) (hk : ℵ₀ ≤ κ) (idx : J → Set A)
    (hc : Compact κ idx) (a : A) : ∃ j, a ∈ idx j := by
  classical
  by_contra h
  let L := lang J A
  let T : A → L.Theory := fun _ => ∅
  let p : A → L.Formula Unit := fun _ => ⊤
  obtain ⟨M,hM,str,_,hp⟩ := hc L T p (by
    refine ⟨fun _ _ => {a}, fun _ _ => rfl, ?_, ?_⟩
    · intro x y; simpa using one_lt_aleph0.trans_le hk
    · intro j hi hC
      obtain ⟨x,hx⟩ := hi.nonempty
      obtain ⟨y,hy,hyx⟩ := hi.nontrivial.exists_ne x
      exact (h ⟨j, hC x hx y hy hyx.symm (mem_singleton a)⟩).elim)
  obtain ⟨b,_,hb⟩ := hp (Classical.choice hM)
  let := str
  exact hb (Formula.realize_top.mpr trivial)

def Complete (κ : Cardinal.{u}) (U : Ultrafilter J) : Prop :=
  ∀ (B : Type u), #B < κ → ∀ X : B → Set J, (∀ b, X b ∈ U) → (⋂ b, X b) ∈ U

private theorem complete_of_cones [Nonempty A] (idx : J → Set A) (κ : Cardinal)
    (U : Ultrafilter J) (normal : Normal idx U)
    (cones : ∀ (B : Type u), #B < κ →
      ∃ e : B ↪ A, {j | range e ⊆ idx j} ∈ U) : Complete κ U := by
  classical
  intro B hb X hX
  by_contra hn
  obtain ⟨e,he⟩ := cones B hb
  have hbad : (⋂ b, X b)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hn
  let f : J → A := fun j => if h : ∃ b, j ∉ X b then e h.choose else Classical.arbitrary A
  have bad (j : J) (hj : j ∈ (⋂ b, X b)ᶜ) : ∃ b, j ∉ X b := by
    simpa [Set.mem_compl_iff, Set.mem_iInter] using hj
  have hr : {j | f j ∈ idx j} ∈ U := by
    filter_upwards [he, hbad] with j hj hnot
    simpa [f, dite_eq_left (bad j hnot)] using hj ⟨(bad j hnot).choose, rfl⟩
  obtain ⟨a,ha⟩ := normal f hr
  have hh := inter_mem ha hbad
  obtain ⟨j, hja, hj⟩ := Filter.nonempty_of_mem hh
  let b := (bad j hj).choose
  have hbval : e b = a := by simpa [f, dite_eq_left (bad j hj), b] using hja
  obtain ⟨t, ⟨hta,ht⟩, htb⟩ := Filter.nonempty_of_mem (inter_mem hh (hX b))
  have htval : e (bad t ht).choose = a := by simpa [f, dite_eq_left (bad t ht)] using hta
  have heq := e.injective (htval.trans hbval.symm)
  exact (bad t ht).choose_spec (heq ▸ htb)

/-- The difficult direction of Question 4.7, in the equivalent huge-measure
form used immediately before Fact 4.3, for any index family on a target of
size at least κ. No normality, completeness or closure is presupposed. -/
theorem measure_of_omission [Nonempty A] (idx : J → Set A) (κ : Cardinal)
    (hk : ℵ₀ ≤ κ) (hA : κ ≤ #A) (hc : Compact κ idx) :
    ∃ U : Ultrafilter J, Fine idx U ∧ Normal idx U ∧ Complete κ U := by
  classical
  let K := κ.ord.ToType
  have hK : #K = κ := by simp [K]
  have hne : Nonempty K := Cardinal.mk_ne_zero_iff.mp (hK ▸ (aleph0_pos.trans_le hk).ne')
  let := hne
  obtain ⟨mark : K ↪ A⟩ := (Cardinal.le_def K A).mp (hK ▸ hA)
  let back := Function.invFun mark
  have left : Function.LeftInverse back mark := Function.leftInverse_invFun mark.injective
  let init (a : A) : Set A := mark '' Iio (back a)
  have hs (a : A) : #(init a) < κ := by
    have hl : #(Iio (back a)) < #K := mk_Iio_lt _ (by simp [K])
    exact mk_image_le.trans_lt (hl.trans_eq hK)
  obtain ⟨U,hf,hn,hcone⟩ := get_measure κ hk idx (compact_cover κ hk idx hc) hc init hs
  refine ⟨U, hf, hn, complete_of_cones idx κ U hn ?_⟩
  intro B hb
  have ho : (#B).ord < Ordinal.type (α := K) (· < ·) := by simpa [K] using Cardinal.ord_lt_ord.mpr hb
  let t : K := Ordinal.enum (α := K) (· < ·) ⟨(#B).ord,ho⟩
  have ht : #(Iio t) = #B := by
    rw [← Ordinal.card_type (r := (· < · : Iio t → Iio t → Prop)),
      Ordinal.type_Iio_lt, Ordinal.typein_enum, Cardinal.card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp ht.symm
  let g : B ↪ A := (e.toEmbedding.trans (Function.Embedding.subtype _)).trans mark
  refine ⟨g, Filter.mem_of_superset (hcone (mark t)) ?_⟩
  intro j hj x hx
  obtain ⟨b,rfl⟩ := hx
  apply hj
  exact ⟨(e b).val, (left t).symm ▸ (e b).property,rfl⟩


/-- Normality turns pointwise almost-everywhere truth into simultaneous truth
for all labels belonging to the local index. -/
private theorem diagonal [Nonempty A] (idx : J → Set A) (U : Ultrafilter J)
    (hN : Normal idx U) (P : J → A → Prop)
    (h : ∀ a, {j | P j a} ∈ U) : {j | ∀ a ∈ idx j, P j a} ∈ U := by
  classical
  by_contra hno
  have hb := Ultrafilter.compl_mem_iff_notMem.mpr hno
  let BW (j : J) := ∃ a ∈ idx j, ¬ P j a
  have bw : {j | BW j} ∈ U := by
    filter_upwards [hb] with j hj
    simpa [BW, Set.mem_compl_iff] using hj
  let f (j : J) := if h : BW j then h.choose else Classical.arbitrary A
  have hr : {j | f j ∈ idx j} ∈ U := by
    filter_upwards [bw] with j hj
    simpa [f, hj] using (show BW j from hj).choose_spec.1
  obtain ⟨a,ha⟩ := hN f hr
  obtain ⟨j,⟨hj,he⟩,hp⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem bw ha) (h a))
  have hw := (show BW j from hj).choose_spec.2
  have heq : (show BW j from hj).choose = a := by simpa [f, show BW j from hj] using he
  exact hw (heq ▸ hp)

private theorem club_mem [Nonempty A] (κ : Cardinal) (idx : J → Set A)
    (hi : ∀ j, (idx j).Infinite) (U : Ultrafilter J)
    (hf : Fine idx U) (hn : Normal idx U) (hκ : Complete κ U)
    {C : Set J} (hC : ContainsStrongClub κ idx C) : C ∈ U := by
  rcases hC with ⟨G, _, hsize, hcl⟩
  have fix (a b : A) : {j | G a b ⊆ idx j} ∈ U := by
    have h := hκ (G a b) (hsize a b) (fun x => {j | x.1 ∈ idx j}) (fun x => hf x.val)
    filter_upwards [h] with j hj
    exact fun x hx => Set.mem_iInter.mp hj ⟨x,hx⟩
  have h := diagonal idx U hn
    (fun j a => ∀ b ∈ idx j, G a b ⊆ idx j)
    (fun a => diagonal idx U hn (fun j b => G a b ⊆ idx j) (fix a))
  filter_upwards [h] with j hj
  exact hcl j (hi j) fun a ha b hb _ => hj a ha b hb

/-- The converse direction is the actual first-order ultraproduct construction.
In particular we do not assume an abstract compactness or preservation principle. -/
theorem omission_of_measure [Nonempty A] (κ : Cardinal) (idx : J → Set A)
    (hi : ∀ j, (idx j).Infinite) (U : Ultrafilter J)
    (hf : Fine idx U) (hn : Normal idx U) (hκ : Complete κ U) : Compact κ idx := by
  classical
  intro L T p hC
  let Good (j : J) := HasOmittingModel (piece T (idx j)) p (idx j)
  have good : {j | Good j} ∈ U := club_mem κ idx hi U hf hn hκ hC
  obtain ⟨j₀,hj₀⟩ := Filter.nonempty_of_mem good
  have models (j : J) : ∃ (M : Type u) (_ : Nonempty M) (str : L.Structure M), Good j →
      (∀ φ ∈ piece T (idx j), @Sentence.Realize _ M str φ) ∧
        @Omits _ L p (idx j) M str := by
    by_cases h : Good j
    · obtain ⟨M,e,s,hm⟩ := h; exact ⟨M,e,s,fun _ => hm⟩
    · obtain ⟨M,e,s,_⟩ := (show Good j₀ from hj₀)
      exact ⟨M,e,s,fun h' => (h h').elim⟩
  choose M ne st hmodel using models
  let _ : ∀ j, L.Structure (M j) := st
  let _ : ∀ j, Nonempty (M j) := ne
  let V := (U : Filter J).Product M
  refine ⟨V, inferInstance, inferInstance, ?_, ?_⟩
  · rintro φ ⟨j,a,_,hφ⟩
    apply (Ultraproduct.sentence_realize (M := M) (u := U) φ).2
    filter_upwards [good, hf a] with i hgood ha
    exact (hmodel i hgood).1 φ ⟨a,ha,hφ⟩
  · intro x
    induction x using Quotient.inductionOn with
    | _ g =>
      let bad (j : J) (a : A) := a ∈ idx j ∧ ¬ (p a).Realize (fun _ => g j)
      have pick (j : J) (hj : Good j) : ∃ a, bad j a := (hmodel j hj).2 (g j)
      let f (j : J) := if h : Good j then (pick j h).choose else Classical.arbitrary A
      have sel : {j | bad j (f j)} ∈ U := by
        filter_upwards [good] with j hj
        simpa [f, show Good j from hj] using (pick j hj).choose_spec
      have hr : {j | f j ∈ idx j} ∈ U := Filter.mem_of_superset sel fun j hj => hj.1
      obtain ⟨a,ha⟩ := hn f hr
      refine ⟨a, trivial, ?_⟩
      intro H
      have Hlos := (Ultraproduct.realize_formula_cast (M := M) (u := U) (p a) (fun _ => g)).1 H
      obtain ⟨j,⟨hj,he⟩,hpos⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem sel ha) Hlos)
      exact hj.2 ((show f j = a from he).symm ▸ hpos)

/-- Exactly the starred λ-index from §4: order type κ (not just size κ), with
at least one element outside κ. Ordinals are their canonical small well-orders. -/
def Star (κ μ : Cardinal.{u}) : Set (Set μ.ord.ToType) :=
  {s | Ordinal.type (α := s) (· < ·) = κ.ord ∧ ∃ a ∈ s, κ.ord ≤ a.toOrd.val}

/-- The huge-measure criterion at the **specified target** μ recalled in
Boney–Osinski, §4, immediately before Fact 4.3 (Kanamori, Theorem 24.8).
This is not a new Lean proof of the equivalence with the class-embedding
definition of huge cardinal. -/
def HugeMeasure (κ μ : Cardinal.{u}) : Prop :=
  ∃ U : Ultrafilter (Star κ μ), Fine Subtype.val U ∧ Normal Subtype.val U ∧ Complete κ U

/-- Answer to Question 4.7 in its published, equivalent huge-measure formulation. -/
theorem question4_7 (κ μ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) (hlt : κ < μ) :
    Compact κ (Subtype.val : Star κ μ → Set μ.ord.ToType) ↔ HugeMeasure κ μ := by
  have targetSize : #μ.ord.ToType = μ := by simp
  have ne : Nonempty μ.ord.ToType := Cardinal.mk_ne_zero_iff.mp (targetSize.trans_ne
    (aleph0_pos.trans_le (hk.trans hlt.le)).ne')
  let := ne
  constructor
  · exact measure_of_omission _ κ hk (by simpa using hlt.le)
  · rintro ⟨U,hf,hn,hc⟩
    apply omission_of_measure κ _ _ U hf hn hc
    intro j
    have htype := j.property.1
    have hcard : #j.val = κ := by
      simpa using congrArg Ordinal.card htype
    exact Set.infinite_coe_iff.mp (Cardinal.aleph0_le_mk_iff.mp (hk.trans_eq hcard.symm))

#print axioms question4_7
end HugeOmission

