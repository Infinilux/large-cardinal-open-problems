import KYFiniteRowTransfer

/-! The negative orbit argument on an entire internally coded index
set, including all of a model's internal ω rather than externally
standard numerals. Only eight ordinary membership formulas are transported. -/

namespace KYGroundModel.FiniteRowTransfer

open scoped Classical
universe u v
variable {A : Type u} {B : Type v} {R : A → A → Prop}
variable {S : B → B → Prop} {e : A → B}

theorem cofinal (h : Preserves R S e) {a k : A} (hco : Cofinal R a k) :
    Cofinal S (e a) (e k) :=
  transfer h .cofinal ![a,k] hco

theorem functional (h : Preserves R S e) {f : A} (hf : Functional R f) :
    Functional S (e f) :=
  transfer h .functional ![f] hf

theorem rows (h : Preserves R S e) {a c i : A} (hr : AllRows R a c i) :
    AllRows S (e a) (e c) (e i) :=
  transfer h .rows ![a,c,i] hr

theorem selector (h : Preserves R S e) {a c f i : A} (hs : Selector R a c f i) :
    Selector S (e a) (e c) (e f) (e i) :=
  transfer h .selector ![a,c,f,i] hs

theorem tail (h : Preserves R S e) {f g a b : A} (ht : Tail R f g a b) :
    Tail S (e f) (e g) (e a) (e b) :=
  transfer h .tail ![f,g,a,b] ht

/-- The critical clause of the exact global sentence supplies this gap
by actual membership κ∈e(κ). It need not be recovered by comparing
ambient ordinal ranks. -/
theorem high_from_literal_gap (h : Preserves R S e) {a k : A} (hco : Cofinal R a k)
    {κ : B} (hgap : S κ (e k)) : ∃ η, S η (e a) ∧ (S κ η ∨ κ=η) :=
  cofinal h hco κ hgap

/-- The two values read from an active branch and the unshifted
selector coincide by one tail instance and two functionality instances. -/
theorem high_values_eq (h : Preserves R S e) {f g a b : A} {η x y : B}
    (hη : S η (e a)) (hhigh : S (e b) η ∨ e b=η)
    (hf : Functional R f) (hg : Functional R g) (ht : Tail R f g a b)
    (hx : Edge S (e f) η x) (hy : Edge S (e g) η y) : x=y := by
  obtain ⟨z,hz,hz'⟩ := tail h ht η hη hhigh
  exact (functional h hf η x z hx hz).trans (functional h hg η z y hz' hy)

def Transitive (R : A → A → Prop) (N : A → Prop) : Prop :=
  ∀ ⦃x y⦄, R x y → N y → N x

abbrev On {N : A → Prop} (R : A → A → Prop) (x y : Subtype N) : Prop :=
  R x.val y.val

variable {N : A → Prop}

theorem pair_members (tN : Transitive R N) {p a b : A} (hp : N p)
    (h : NativePair R p a b) : N a ∧ N b := by
  obtain ⟨s,t,hs,ht,h⟩ := h
  have hs' := tN ((h s).mpr (.inl rfl)) hp
  have ht' := tN ((h t).mpr (.inr rfl)) hp
  exact ⟨tN ((hs a).mpr rfl) hs',tN ((ht b).mpr (.inr rfl)) ht'⟩

theorem pair_subtype_iff (tN : Transitive R N) (p a b : Subtype N) :
    NativePair (On R) p a b ↔ NativePair R p.val a.val b.val := by
  constructor
  · rintro ⟨s,t,hs,ht,h⟩
    refine ⟨s.val,t.val,fun x => ?_,fun x => ?_,fun x => ?_⟩
    · exact ⟨fun hx => congrArg Subtype.val ((hs ⟨x,tN hx s.property⟩).mp hx),
        fun hx => (hs ⟨x,hx.symm ▸ a.property⟩).mpr (Subtype.ext hx)⟩
    · exact ⟨fun hx => ((ht ⟨x,tN hx t.property⟩).mp hx).imp
        (congrArg Subtype.val) (congrArg Subtype.val),fun hx => by
        rcases hx with hxa|hxb
        · exact (ht ⟨x,hxa.symm ▸ a.property⟩).mpr (.inl (Subtype.ext hxa))
        · exact (ht ⟨x,hxb.symm ▸ b.property⟩).mpr (.inr (Subtype.ext hxb))⟩
    · exact ⟨fun hx => ((h ⟨x,tN hx p.property⟩).mp hx).imp
        (congrArg Subtype.val) (congrArg Subtype.val),fun hx => by
        rcases hx with hxs|hxt
        · exact (h ⟨x,hxs.symm ▸ s.property⟩).mpr (.inl (Subtype.ext hxs))
        · exact (h ⟨x,hxt.symm ▸ t.property⟩).mpr (.inr (Subtype.ext hxt))⟩
  · rintro ⟨s,t,hs,ht,h⟩
    let s' : Subtype N := ⟨s,tN ((h s).mpr (.inl rfl)) p.property⟩
    let t' : Subtype N := ⟨t,tN ((h t).mpr (.inr rfl)) p.property⟩
    have eq (x y : Subtype N) : x.val=y.val ↔ x=y :=
      ⟨Subtype.ext,congrArg Subtype.val⟩
    refine ⟨s',t',fun x => (hs x.val).trans (eq x a),fun x => ?_,fun x => ?_⟩
    · exact (ht x.val).trans (or_congr (eq x a) (eq x b))
    · exact (h x.val).trans (or_congr (eq x s') (eq x t'))

theorem edge_subtype_iff (tN : Transitive R N) (f a b : Subtype N) :
    Edge (On R) f a b ↔ Edge R f.val a.val b.val := by
  exact ⟨fun ⟨p,hp,h⟩ => ⟨p.val,hp,(pair_subtype_iff tN p a b).mp h⟩,
    fun ⟨p,hp,h⟩ => ⟨⟨p,tN hp f.property⟩,hp,(pair_subtype_iff tN _ a b).mpr h⟩⟩

/-- Exact set-coded sequence on a particular internal index set.
There is no enumeration of the indices by external natural numbers. -/
structure GraphOn (R : A → A → Prop) (i w : A) : Prop where
  entries : ∀ p, R p w → ∃ n y, R n i ∧ NativePair R p n y
  total : ∀ n, R n i → ∃ y, Edge R w n y
  functional : Functional R w

def ClosedAt (R : A → A → Prop) (N : A → Prop) (ω : A) : Prop :=
  ∀ w, GraphOn R ω w → (∀ i y, Edge R w i y → N y) → N w

abbrev Index (R : A → A → Prop) (ω : A) := {i : A // R i ω}

/-- A genuine orbit graph already coded in the source. For every
actual edge the evaluated value is a value on an active translated
selector, and the source tail-agreement bound lands below η. This
interface gives no target choice or equality of branches as a premise. -/
structure LiteralOrbit (R : A → A → Prop) (N : A → Prop) (e : A → Subtype N)
    (a ω w : A) (η : Subtype N) (f : Index R ω → A) : Prop where
  graph : GraphOn R ω w
  values : ∀ i y, Edge R w i y → N y
  active : ∀ (i : Index R ω) y, Edge R w i.val y →
    ∃ g b : A, Functional R g ∧ Tail R (f i) g a b ∧
      (R (e b).val η.val ∨ e b=η) ∧ Edge R (e g).val η.val y

/-- The executable logical splice from the actual supported graph to
the universal nonclosure claim. It is valid for arbitrary first-order
membership structures and for all members of any internal ω. -/
theorem not_closed_of_literal_orbit {e : A → Subtype N}
    (tN : Transitive R N) (h : Preserves R (On R) e)
    {a c ω w : A} {η d : Subtype N} {f : Index R ω → A}
    (hη : R η.val (e a).val) (hd : Edge R (e c).val η.val d.val)
    (hω : (e ω).val=ω)
    (hfix : ∀ i : Index R ω, (e i.val).val=i.val)
    (hf : ∀ i, Functional R (f i)) (hc : Functional R c)
    (hs : ∀ i, Selector R a c (f i) i.val)
    (hr : AllRows R a c ω) (G : LiteralOrbit R N e a ω w η f) :
    ¬ ClosedAt R N ω := by
  let S : Subtype N → Subtype N → Prop := On R
  have hη' : S η (e a) := hη
  have hd' := (edge_subtype_iff tN (e c) η d).mpr hd
  have hc' := functional h hc
  obtain ⟨d',hD,hDom,hDfun,hNo⟩ := rows h hr η hη'
  have he : d'=d := hc' η d' d hD hd'
  subst d'
  have hwIdx (i : Index R ω) : N i.val := by
    apply tN _ (e ω).property
    rw [hω]
    exact i.property
  have correct (i : Index R ω) (y : A) (hy : Edge R w i.val y) :
      ∃ b : Subtype N, Edge S d ⟨i.val,hwIdx i⟩ b ∧ R y b.val := by
    obtain ⟨d',b,x,hd'',hn,hx,hxb⟩ := selector h (hs i) η hη'
    have de : d'=d := hc' η _ _ hd'' hd'
    have ie : e i.val=⟨i.val,hwIdx i⟩ := Subtype.ext (hfix i)
    obtain ⟨g,v,hg,ht,hv,ha⟩ := G.active i y hy
    let y' : Subtype N := ⟨y,G.values _ _ hy⟩
    have ha' := (edge_subtype_iff tN (e g) η y').mpr ha
    have ey : x=y' := high_values_eq h hη' hv (hf i) hg ht hx ha'
    change R x.val b.val at hxb
    rw [ey] at hxb
    exact ⟨b,ie ▸ de ▸ hn,hxb⟩
  intro hcl
  let w' : Subtype N := ⟨w,hcl w G.graph G.values⟩
  apply hNo
  refine ⟨w',?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,y,hi,hp'⟩ := G.graph.entries p.val hp
    have hy : Edge R w i y := ⟨p.val,hp,hp'⟩
    let n : Index R ω := ⟨i,hi⟩
    let i' : Subtype N := ⟨i,hwIdx n⟩
    let y' : Subtype N := ⟨y,G.values _ _ hy⟩
    obtain ⟨b,hb,hyb⟩ := correct n y hy
    exact ⟨i',b,y',(pair_subtype_iff tN p i' y').mpr hp',hb,hyb⟩
  · intro i b hb
    have hi : R i.val ω := hω ▸ hDom i b hb
    obtain ⟨y,hy⟩ := G.graph.total i.val hi
    obtain ⟨b',hb',hyb'⟩ := correct ⟨i.val,hi⟩ y hy
    have he : b'=b := hDfun _ _ _ hb' hb
    let y' : Subtype N := ⟨y,G.values _ _ hy⟩
    exact ⟨y',he ▸ hyb',(edge_subtype_iff tN w' i y').mpr hy⟩
  · intro i x y hx hy
    exact Subtype.ext (G.graph.functional i.val x.val y.val
      ((edge_subtype_iff tN w' i x).mp hx) ((edge_subtype_iff tN w' i y).mp hy))

#print axioms pair_subtype_iff
#print axioms not_closed_of_literal_orbit

end KYGroundModel.FiniteRowTransfer
