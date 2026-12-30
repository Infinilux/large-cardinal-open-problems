import Mitchell.Application

/-!
# Bounded seed semantics

Represent a binary predicate on the rank segment by a single seed b
and a single ternary ground predicate H. For the extender we use the
full family of bounded tests (a,A) ↦ a ∈ e(A), also called the derived
seed system. No predicate for a putative Mitchell relation is supplied.
-/
namespace Mitchell
universe u
variable {X : Type u} [Rank X] {e f g : X → X}

def Graph (e : X → X) (x y : X) : Prop := e x = y
def Ext (e : X → X) (a A : X) : Prop := a ∈ᵣ e A

theorem ext_injective (h : Ext e = Ext f) : e = f := by
  funext x
  exact Rank.ext (fun a => Iff.of_eq (congrFun (congrFun h a) x))

/-- Code the restriction to L[n] cubed, with no extraneous tuples. -/
theorem box_exists (H : X → X → X → Prop) (n : Nat) :
    ∃ Z : X, Z ∈ᵣ L[n+1] ∧ ∀ b x y, ⟪⟪b, x⟫, y⟫ ∈ᵣ Z ↔
      b ∈ᵣ L[n] ∧ x ∈ᵣ L[n] ∧ y ∈ᵣ L[n] ∧ H b x y := by
  obtain ⟨Z, hz, he⟩ := Rank.subsets n (fun z : X => ∃ b x y,
    z = ⟪⟪b, x⟫, y⟫ ∧ b ∈ᵣ L[n] ∧ x ∈ᵣ L[n] ∧ y ∈ᵣ L[n] ∧ H b x y) (by
      rintro _ ⟨b, x, y, rfl, hb, hx, hy, _⟩
      exact Rank.closed (Rank.closed hb hx) hy)
  refine ⟨Z, hz, fun b x y => ?_⟩
  rw [he]
  constructor
  · rintro ⟨c, u, v, h, h'⟩
    obtain ⟨hbc, rfl⟩ := pair_inj h
    obtain ⟨rfl, rfl⟩ := pair_inj hbc
    exact h'
  · exact fun h => ⟨_, _, _, rfl, h⟩

noncomputable def box (H : X → X → X → Prop) (n : Nat) : X := (box_exists H n).choose

theorem box_small (H : X → X → X → Prop) (n : Nat) : box H n ∈ᵣ L[n+1] :=
  (box_exists H n).choose_spec.1

theorem box_spec (H : X → X → X → Prop) (n : Nat) (b x y : X) :
    ⟪⟪b, x⟫, y⟫ ∈ᵣ box H n ↔ b ∈ᵣ L[n] ∧ x ∈ᵣ L[n] ∧ y ∈ᵣ L[n] ∧ H b x y :=
  (box_exists H n).choose_spec.2 b x y

/-- A single ground relation, the same for every cut and every argument. -/
def InUlt (g : X → X) (P : X → X → Prop) : Prop :=
  ∃ (b : X) (H : X → X → X → Prop), ∀ (n : Nat), b ∈ᵣ g L[n] →
    ∀ x y, x ∈ᵣ g L[n] → y ∈ᵣ g L[n] →
      (⟪⟪b, x⟫, y⟫ ∈ᵣ g (box H n) ↔ P x y)

def Below (e g : X → X) : Prop := InUlt g (Ext e)

/-- The weak consequence used for exclusion. The table Z may vary with
the cut, but the seed may not. We only request entries when both arguments
of the graph belong to the image cut. -/
def Readable (g e : X → X) : Prop :=
  ∃ b : X, ∀ n, b ∈ᵣ g L[n] → ∃ Z : X, Z ∈ᵣ L[n+1] ∧
    ∀ x, x ∈ᵣ g L[n] → e x ∈ᵣ g L[n] → g Z •ᵣ ⟪b, x⟫ = e x

/-- Both positive representations are literal application images. -/
theorem image_below (hg : Map g) (hf : Elementary f) :
    Below (g ⋆ f) g ∧ InUlt g (Graph (g ⋆ f)) := by
  let E := fun (_ : X) x y => x ∈ᵣ f y
  let G := fun (_ : X) x y => f x = y
  have he (n) (b x y : X) (hb : b ∈ᵣ g L[n]) (hx : x ∈ᵣ g L[n]) (hy : y ∈ᵣ g L[n]) :
      (⟪⟪b, x⟫, y⟫ ∈ᵣ g (box E n) ↔ x ∈ᵣ (g ⋆ f) y) ∧
      (⟪⟪b, x⟫, y⟫ ∈ᵣ g (box G n) ↔ (g ⋆ f) x = y) := by
    obtain ⟨F, hF⟩ := graph_on hf L[n]
    have hp : FO (fun z : X => ∀ a u v, a ∈ᵣ π₁ (π₁ z) → u ∈ᵣ π₁ (π₁ z) →
        v ∈ᵣ π₁ (π₁ z) →
        (⟪⟪a, u⟫, v⟫ ∈ᵣ π₁ (π₂ z) ↔ u ∈ᵣ (π₂ (π₁ z) •ᵣ v)) ∧
        (⟪⟪a, u⟫, v⟫ ∈ᵣ π₂ (π₂ z) ↔ π₂ (π₁ z) •ᵣ u = v)) := by first_order
    have ht := hg.transfer hp ⟪⟪L[n], F⟫, ⟪box E n, box G n⟫⟫
    simp only [hg.pair, Rank.left_pair, Rank.right_pair] at ht
    rw [applies hg hf hF x hx, applies hg hf hF y hy]
    refine ht.mpr ?_ b x y hb hx hy
    intro a u v ha hu hv
    simp only [box_spec, ha, hu, hv, hF v hv, hF u hu, E, G, true_and, iff_self, and_self]
  exact ⟨⟨L[0], E, fun n hb x y hx hy => (he n _ _ _ hb hx hy).1⟩,
    ⟨L[0], G, fun n hb x y hx hy => (he n _ _ _ hb hx hy).2⟩⟩

/-- Compression into a small table. An arbitrary first-order test on
image parameters and three variables in g(L[n]) can be made before
applying g, and the ground table need only lie in L[n+1]. -/
def TableFormula (P : X → X → X → X → Prop) : Prop :=
  FO (fun z : X => P (π₁ (π₁ z)) (π₂ (π₁ z)) (π₁ (π₂ z)) (π₂ (π₂ z)))

theorem compress (hg : Elementary g) {P : X → X → X → X → Prop}
    (hp : TableFormula P) (a : X) (n : Nat) :
    ∃ Z : X, Z ∈ᵣ L[n+1] ∧ ∀ b x y, ⟪⟪b, x⟫, y⟫ ∈ᵣ g Z ↔
      b ∈ᵣ g L[n] ∧ x ∈ᵣ g L[n] ∧ y ∈ᵣ g L[n] ∧ P (g a) b x y := by
  have hq : FO (fun z : X => ∀ b x y, ⟪⟪b, x⟫, y⟫ ∈ᵣ π₁ (π₁ z) ↔
      b ∈ᵣ π₂ (π₁ z) ∧ x ∈ᵣ π₂ (π₁ z) ∧ y ∈ᵣ π₂ (π₁ z) ∧ P (π₂ z) b x y) := by
    apply FO.all
    apply FO.all
    apply FO.all
    apply FO.iff
    · first_order
    apply FO.and
    · first_order
    apply FO.and
    · first_order
    apply FO.and
    · first_order
    have ht : Term (fun z : X =>
      ⟪⟪π₂ (π₁ (π₁ (π₁ z))), π₂ (π₁ (π₁ z))⟫, ⟪π₂ (π₁ z), π₂ z⟫⟫) := by first_order
    unfold TableFormula at hp
    simpa only [Rank.left_pair, Rank.right_pair] using hp.subst ht
  have h := hg.transfer hq ⟪⟪box (P a) n, L[n]⟫, a⟫
  simp only [hg.pair, Rank.left_pair, Rank.right_pair] at h
  exact ⟨_, box_small (P a) n, h.mpr (box_spec (P a) n)⟩

theorem read_table (hg : Elementary g) {P : X → X → X → X → Prop}
    (hp : TableFormula P) (a b : X) (n : Nat) (hb : b ∈ᵣ g L[n])
    (h : ∀ x, x ∈ᵣ g L[n] → e x ∈ᵣ g L[n] → ∀ y, y ∈ᵣ g L[n] →
      (P (g a) b x y ↔ y = e x)) :
    ∃ Z : X, Z ∈ᵣ L[n+1] ∧ ∀ x, x ∈ᵣ g L[n] → e x ∈ᵣ g L[n] →
      g Z •ᵣ ⟪b, x⟫ = e x := by
  obtain ⟨Z, hz, he⟩ := compress hg hp a n
  refine ⟨Z, hz, fun x hx hx' => Rank.eval_of_graph fun y => ?_⟩
  rw [he]
  constructor
  · exact fun hh => (h x hx hx' y hh.2.2.1).mp hh.2.2.2
  · rintro rfl
    exact ⟨hb, hx, hx', (h x hx hx' _ hx').mpr rfl⟩

theorem read_ext (hg : Elementary g) (he : Below e g) : Readable g e := by
  obtain ⟨b, H, hH⟩ := he
  refine ⟨b, fun n hb => ?_⟩
  let P := fun A c x y : X => ∀ z, z ∈ᵣ y ↔ z ∈ᵣ π₁ A ∧ ⟪⟪c, z⟫, x⟫ ∈ᵣ π₂ A
  have hp : TableFormula P := by unfold TableFormula P; first_order
  apply read_table hg hp ⟪L[n], box H n⟫ b n hb
  intro x hx hex y _
  simp only [P, hg.pair, Rank.left_pair, Rank.right_pair]
  have e' (z : X) : (z ∈ᵣ g L[n] ∧ ⟪⟪b, z⟫, x⟫ ∈ᵣ g (box H n)) ↔ z ∈ᵣ e x := by
    constructor
    · exact fun h => (hH n hb z x h.1 hx).mp h.2
    · intro h
      have hz := elementary_level hg n _ hex _ h
      exact ⟨hz, (hH n hb z x hz hx).mpr h⟩
  exact ⟨fun h => Rank.ext (fun z => (h z).trans (e' z)),
    fun eq z => by rw [eq]; exact (e' z).symm⟩

theorem read_graph (hg : Elementary g) (he : InUlt g (Graph e)) : Readable g e := by
  obtain ⟨b, H, hH⟩ := he
  refine ⟨b, fun n hb => ?_⟩
  let P := fun A c x y : X => ⟪⟪c, x⟫, y⟫ ∈ᵣ A
  have hp : TableFormula P := by unfold TableFormula P; first_order
  apply read_table hg hp (box H n) b n hb
  exact fun x hx _ y hy => (hH n hb x y hx hy).trans eq_comm

end Mitchell

namespace Mitchell
universe u
variable {X : Type u} [Rank X] {g : X → X}

/-- A local version of the inverse-image argument. If g can read its own
graph, it can read any elementary h. On an image cut compare
g(y) with the value of the image of a bounded restriction of h at g(x).
We use this only for the diagonal, without an irreflexivity postulate. -/
theorem Readable.universal (hg : Map g) (self : Readable g g)
    {h : X → X} (hh : Elementary h) : Readable g h := by
  obtain ⟨b, H⟩ := self
  refine ⟨b, fun n hb => ?_⟩
  obtain ⟨k, hk⟩ := Rank.covers (g L[n])
  obtain ⟨m, hm⟩ := hg.cover b
  let t := max (max k m) n
  have hbt := hg.growImage (show m ≤ t by unfold t; omega) hm
  have cut : g L[n] ∈ᵣ L[t] := grow (show k ≤ t by unfold t; omega) hk
  obtain ⟨Z, _, hz⟩ := H t hbt
  have read (x : X) (hx : x ∈ᵣ g L[n]) : g Z •ᵣ ⟪b, x⟫ = g x := by
    have hxt := Rank.trans cut hx
    exact hz x (hg.growImage (Nat.le_max_right _ _) hx) (hg.mem.mpr hxt)
  obtain ⟨F, hF⟩ := graph_on hh L[t]
  let P := fun A c x y : X => π₁ A •ᵣ (π₂ A •ᵣ ⟪c, x⟫) = π₂ A •ᵣ ⟪c, y⟫
  have hp : TableFormula P := by unfold TableFormula P; first_order
  apply read_table hg.toElementary hp ⟪F, Z⟫ b n hb
  intro x hx _ y hy
  simp only [P, hg.pair, Rank.left_pair, Rank.right_pair, read x hx, read y hy]
  rw [← hg.ev, hF _ (Rank.trans cut hx)]
  exact ⟨fun e => (hg.inj e).symm, fun e => congrArg g e.symm⟩

end Mitchell
