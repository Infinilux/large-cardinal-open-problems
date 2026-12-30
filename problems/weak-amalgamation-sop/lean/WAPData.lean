import Mathlib.ModelTheory.Fraisse
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Powerset

open Set Function
open scoped Classical
namespace HiddenClique
noncomputable section

/-- The three visible binary relations, one visible unary relation,
and the hidden bit of each finite clique. -/
structure Data (A : Type) where
  G : A → A → Prop
  S : A → A → Prop
  T : A → A → Prop
  U : A → Prop
  P : Set A → Prop

variable {A : Type}

def Clique (d : Data A) (R : Set A) : Prop :=
  ∀ x∈R, ∀ y∈R, x≠y → d.G x y

/-- The same distinct-root, distinct-marker certificate as the paper
proof: the union is a G-clique, the S-arcs give a directed cycle, and
T pairs each marker with its root. -/
structure Cert (d : Data A) {n : ℕ} (r z : Fin n ↪ A) (b : Bool) : Prop where
  size : 3 ≤ n
  separate : Disjoint (range r) (range z)
  clique : Clique d (range r ∪ range z)
  cycle : ∀ i, d.S (z i) (z (finRotate n i))
  matching : ∀ i, d.T (z i) (r i)
  sign : ∀ i, d.U (z i) ↔ b=true

/-- Legality is the hereditary rule: hidden bits only on cliques of
size at least 3; a certificate must have its rooted clique's bit. -/
structure Valid (d : Data A) : Prop where
  symm : ∀ {x y}, d.G x y → d.G y x
  irrefl : ∀ x, ¬d.G x x
  support : ∀ R, d.P R → R.Finite ∧ 3 ≤ R.ncard ∧ Clique d R
  rule : ∀ {n} (r z : Fin n ↪ A) (b : Bool), Cert d r z b → (d.P (range r) ↔ b=true)

/-- All positive relational facts have their arguments inside D. -/
structure Supported (d : Data A) (D : Set A) : Prop where
  G : ∀ {x y}, d.G x y → x∈D ∧ y∈D
  S : ∀ {x y}, d.S x y → x∈D ∧ y∈D
  T : ∀ {x y}, d.T x y → x∈D ∧ y∈D
  U : ∀ {x}, d.U x → x∈D
  P : ∀ {R}, d.P R → R⊆D

/-- Exact agreement on a set of labels, including every hidden bit there. -/
structure Agree (d e : Data A) (D : Set A) : Prop where
  G : ∀ x∈D, ∀ y∈D, d.G x y ↔ e.G x y
  S : ∀ x∈D, ∀ y∈D, d.S x y ↔ e.S x y
  T : ∀ x∈D, ∀ y∈D, d.T x y ↔ e.T x y
  U : ∀ x∈D, d.U x ↔ e.U x
  P : ∀ R⊆D, d.P R ↔ e.P R

theorem agree_refl (d : Data A) (D : Set A) : Agree d d D :=
  ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem Agree.symm {d e : Data A} {D : Set A} (h : Agree d e D) : Agree e d D :=
  ⟨fun x hx y hy => (h.G x hx y hy).symm,fun x hx y hy => (h.S x hx y hy).symm,
    fun x hx y hy => (h.T x hx y hy).symm,fun x hx => (h.U x hx).symm,fun R hR => (h.P R hR).symm⟩

theorem Agree.mono {d e : Data A} {D F : Set A} (h : Agree d e D) (hF : F⊆D) : Agree d e F :=
  ⟨fun x hx y hy => h.G x (hF hx) y (hF hy),fun x hx y hy => h.S x (hF hx) y (hF hy),
    fun x hx y hy => h.T x (hF hx) y (hF hy),fun x hx => h.U x (hF hx),fun R hR => h.P R (hR.trans hF)⟩

theorem Agree.trans {d e f : Data A} {D : Set A} (h : Agree d e D) (k : Agree e f D) : Agree d f D :=
  ⟨fun x hx y hy => (h.G x hx y hy).trans (k.G x hx y hy),fun x hx y hy => (h.S x hx y hy).trans (k.S x hx y hy),
    fun x hx y hy => (h.T x hx y hy).trans (k.T x hx y hy),fun x hx => (h.U x hx).trans (k.U x hx),
    fun R hR => (h.P R hR).trans (k.P R hR)⟩

theorem Cert.subset_of_supported {d : Data A} {D : Set A} {n : ℕ} {r z : Fin n ↪ A} {b : Bool}
    (h : Cert d r z b) (hs : Supported d D) : range r ∪ range z ⊆ D := by
  have h0 : 0<n := by have := h.size; omega
  let i0 : Fin n := ⟨0,h0⟩
  intro x hx
  rcases hx with hx|hx
  · have hz : z i0 ∈ range r ∪ range z := Or.inr (mem_range_self i0)
    have hn : x≠z i0 := fun he => Set.disjoint_left.mp h.separate hx (he ▸ mem_range_self i0)
    exact (hs.G (h.clique x (Or.inl hx) (z i0) hz hn)).1
  · have hr : r i0 ∈ range r ∪ range z := Or.inl (mem_range_self i0)
    have hn : x≠r i0 := fun he => Set.disjoint_left.mp h.separate (mem_range_self i0) (he ▸ hx)
    exact (hs.G (h.clique x (Or.inr hx) (r i0) hr hn)).1

theorem Clique.transfer {d e : Data A} {D R : Set A} (h : Clique d R) (ha : Agree d e D) (hR : R⊆D) : Clique e R :=
  fun x hx y hy hn => (ha.G x (hR hx) y (hR hy)).mp (h x hx y hy hn)

theorem Cert.transfer {d e : Data A} {D : Set A} {n : ℕ} {r z : Fin n ↪ A} {b : Bool}
    (h : Cert d r z b) (ha : Agree d e D) (hD : range r ∪ range z ⊆ D) : Cert e r z b := by
  have hr (i : Fin n) : r i∈D := hD (Or.inl (mem_range_self i))
  have hz (i : Fin n) : z i∈D := hD (Or.inr (mem_range_self i))
  exact ⟨h.size,h.separate,h.clique.transfer ha hD,
    fun i => (ha.S _ (hz i) _ (hz _)).mp (h.cycle i),
    fun i => (ha.T _ (hz i) _ (hr i)).mp (h.matching i),
    fun i => (ha.U _ (hz i)).symm.trans (h.sign i)⟩

/-- Restrict to the labels D, with all predicates outside D false. -/
def restrict (d : Data A) (D : Set A) : Data A where
  G := fun x y => x∈D ∧ y∈D ∧ d.G x y
  S := fun x y => x∈D ∧ y∈D ∧ d.S x y
  T := fun x y => x∈D ∧ y∈D ∧ d.T x y
  U := fun x => x∈D ∧ d.U x
  P := fun R => R⊆D ∧ d.P R

theorem restrict_supported (d : Data A) (D : Set A) : Supported (restrict d D) D :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2.1⟩,fun h => h.1,fun h => h.1⟩

theorem restrict_agree (d : Data A) (D : Set A) : Agree (restrict d D) d D := by
  constructor
  · intro x hx y hy; simp [restrict,hx,hy]
  · intro x hx y hy; simp [restrict,hx,hy]
  · intro x hx y hy; simp [restrict,hx,hy]
  · intro x hx; simp [restrict,hx]
  · intro R hR; simp [restrict,hR]

theorem valid_restrict {d : Data A} (h : Valid d) (D : Set A) : Valid (restrict d D) := by
  have ha := restrict_agree d D
  refine ⟨fun {_ _} hg => ⟨hg.2.1,hg.1,h.symm hg.2.2⟩,fun x hg => h.irrefl x hg.2.2,?_,?_⟩
  · intro R hp
    obtain ⟨hf,hc,hcl⟩ := h.support R hp.2
    exact ⟨hf,hc,hcl.transfer ha.symm hp.1⟩
  · intro n r z b hc
    have hd := hc.subset_of_supported (restrict_supported d D)
    exact (ha.P _ ((subset_union_left : range r ⊆ range r ∪ range z).trans hd)).trans
      (h.rule r z b (hc.transfer ha hd))

/-- Free union of two legal conditions, adding no crossing edges or bits. -/
def union (d e : Data A) : Data A where
  G := fun x y => d.G x y ∨ e.G x y
  S := fun x y => d.S x y ∨ e.S x y
  T := fun x y => d.T x y ∨ e.T x y
  U := fun x => d.U x ∨ e.U x
  P := fun R => d.P R ∨ e.P R

theorem union_supported {d e : Data A} {D E : Set A} (hd : Supported d D) (he : Supported e E) :
    Supported (union d e) (D∪E) := by
  constructor
  · intro x y h; rcases h with h|h
    · exact ⟨Or.inl (hd.G h).1,Or.inl (hd.G h).2⟩
    · exact ⟨Or.inr (he.G h).1,Or.inr (he.G h).2⟩
  · intro x y h; rcases h with h|h
    · exact ⟨Or.inl (hd.S h).1,Or.inl (hd.S h).2⟩
    · exact ⟨Or.inr (he.S h).1,Or.inr (he.S h).2⟩
  · intro x y h; rcases h with h|h
    · exact ⟨Or.inl (hd.T h).1,Or.inl (hd.T h).2⟩
    · exact ⟨Or.inr (he.T h).1,Or.inr (he.T h).2⟩
  · intro x h; rcases h with h|h
    · exact Or.inl (hd.U h)
    · exact Or.inr (he.U h)
  · intro R h; rcases h with h|h
    · exact (hd.P h).trans subset_union_left
    · exact (he.P h).trans subset_union_right

theorem union_agree_left {d e : Data A} {D E : Set A} (he : Supported e E) (ha : Agree d e (D∩E)) : Agree (union d e) d D := by
  constructor
  · intro x hx y hy; constructor
    · rintro (h|h); exact h; exact (ha.G x ⟨hx,(he.G h).1⟩ y ⟨hy,(he.G h).2⟩).mpr h
    · exact Or.inl
  · intro x hx y hy; constructor
    · rintro (h|h); exact h; exact (ha.S x ⟨hx,(he.S h).1⟩ y ⟨hy,(he.S h).2⟩).mpr h
    · exact Or.inl
  · intro x hx y hy; constructor
    · rintro (h|h); exact h; exact (ha.T x ⟨hx,(he.T h).1⟩ y ⟨hy,(he.T h).2⟩).mpr h
    · exact Or.inl
  · intro x hx; constructor
    · rintro (h|h); exact h; exact (ha.U x ⟨hx,he.U h⟩).mpr h
    · exact Or.inl
  · intro R hR; constructor
    · rintro (h|h); exact h; exact (ha.P R (fun x hx => ⟨hR hx,he.P h hx⟩)).mpr h
    · exact Or.inl

theorem union_comm (d e : Data A) : union d e = union e d := by
  cases d; cases e; unfold union; congr 1 <;> funext <;> apply propext <;> exact or_comm

theorem union_agree_right {d e : Data A} {D E : Set A} (hd : Supported d D) (ha : Agree d e (D∩E)) : Agree (union d e) e E := by
  rw [union_comm]
  exact union_agree_left hd (by rw [inter_comm]; exact ha.symm)

/-- A clique in the free union lies entirely in one side: no edges
cross the two new parts. -/
theorem union_clique_side {d e : Data A} {D E R : Set A} (hd : Supported d D) (he : Supported e E)
    (hR : R⊆D∪E) (hcl : Clique (union d e) R) : R⊆D ∨ R⊆E := by
  classical
  by_contra h
  have hD : ¬R⊆D := fun hd => h (Or.inl hd)
  have hE : ¬R⊆E := fun he => h (Or.inr he)
  obtain ⟨x,hx,hxd⟩ := Set.not_subset.mp hD
  obtain ⟨y,hy,hye⟩ := Set.not_subset.mp hE
  have hxe : x∈E := (hR hx).resolve_left hxd
  have hyd : y∈D := (hR hy).resolve_right hye
  have hxy : x≠y := fun he => hxd (he.symm ▸ hyd)
  rcases hcl x hx y hy hxy with hh|hh
  · exact hxd (hd.G hh).1
  · exact hye (he.G hh).2

theorem valid_union {d e : Data A} {D E : Set A} (hd : Valid d) (he : Valid e)
    (hsd : Supported d D) (hse : Supported e E) (ha : Agree d e (D∩E)) : Valid (union d e) := by
  have hleft := union_agree_left hse ha
  have hright := union_agree_right hsd ha
  refine ⟨fun {_ _} h => h.elim (fun h => Or.inl (hd.symm h)) (fun h => Or.inr (he.symm h)),
    fun x h => h.elim (hd.irrefl x) (he.irrefl x),?_,?_⟩
  · intro R h
    rcases h with h|h
    · obtain ⟨hf,hc,hcl⟩ := hd.support R h; exact ⟨hf,hc,hcl.transfer hleft.symm (hsd.P h)⟩
    · obtain ⟨hf,hc,hcl⟩ := he.support R h; exact ⟨hf,hc,hcl.transfer hright.symm (hse.P h)⟩
  · intro n r z b hc
    have hR := hc.subset_of_supported (union_supported hsd hse)
    rcases union_clique_side hsd hse hR hc.clique with hD|hE
    · exact (hleft.P _ (subset_union_left.trans hD)).trans (hd.rule r z b (hc.transfer hleft hD))
    · exact (hright.P _ (subset_union_left.trans hE)).trans (he.rule r z b (hc.transfer hright hE))

#print axioms valid_restrict
#print axioms valid_union
end
end HiddenClique
