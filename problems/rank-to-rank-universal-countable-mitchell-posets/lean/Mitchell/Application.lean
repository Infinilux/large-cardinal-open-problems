import Mitchell.Rank

/-! # Bounded graphs and application of rank maps -/

namespace Mitchell
universe u
variable {X : Type u} [Rank X]

def On (F a : X) (g : X → X) : Prop := ∀ x, x ∈ᵣ a → F •ᵣ x = g x

theorem graph_on {g : X → X} (hg : Elementary g) (a : X) : ∃ F, On F a g := by
  obtain ⟨n, ha, hga⟩ := bound2 a (g a)
  obtain ⟨F, _, hF⟩ := Rank.subsets n (fun z : X => ∃ x, x ∈ᵣ a ∧ z = ⟪x, g x⟫)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact Rank.closed (Rank.trans ha hx) (Rank.trans hga (hg.mem.mpr hx)))
  refine ⟨F, fun x hx => Rank.eval_of_graph fun w => ?_⟩
  rw [hF]
  constructor
  · rintro ⟨y, _, h⟩
    obtain ⟨rfl, e⟩ := pair_inj h
    exact e
  · rintro rfl
    exact ⟨x, hx, rfl⟩

def TransSet (a : X) : Prop := ∀ x, x ∈ᵣ a → ∀ y, y ∈ᵣ x → y ∈ᵣ a

theorem elementary_level {f : X → X} (hf : Elementary f) (n : Nat) :
    TransSet (f L[n]) := by
  have hp : FO (@TransSet X _) := by unfold TransSet; first_order
  exact (hf.transfer hp L[n]).mpr (fun _ ha _ hb => Rank.trans ha hb)

/-- Cofinality is only used to cover a point or a bounded set by an image. -/
structure Map (f : X → X) : Prop extends Elementary f where
  cover (x : X) : ∃ n, x ∈ᵣ f L[n]

namespace Map
variable {f g k : X → X} (hf : Map f) (hg : Map g)

theorem identity : Map (@id X) := ⟨Elementary.identity, Rank.covers⟩

theorem comp (h₁ : Map g) (h₂ : Map f) : Map (g ∘ f) where
  toElementary := h₁.toElementary.comp h₂.toElementary
  cover x := by
    obtain ⟨i, hi⟩ := h₁.cover x
    obtain ⟨k, hk⟩ := h₂.cover L[i]
    exact ⟨k, elementary_level (h₁.toElementary.comp h₂.toElementary) k
      (g L[i]) (h₁.mem.mpr hk) x hi⟩

include hf in
theorem growImage {i k : Nat} (h : i ≤ k) {x : X} (hx : x ∈ᵣ f L[i]) :
    x ∈ᵣ f L[k] := hf.incl (fun _ => grow h) x hx

include hf in
theorem cover3 (x y z : X) : ∃ n, x ∈ᵣ f L[n] ∧ y ∈ᵣ f L[n] ∧ z ∈ᵣ f L[n] := by
  obtain ⟨i, hi⟩ := hf.cover x
  obtain ⟨l, hl⟩ := hf.cover y
  obtain ⟨m, hm⟩ := hf.cover z
  exact ⟨i+l+m, hf.growImage (by omega) hi, hf.growImage (by omega) hl,
    hf.growImage (by omega) hm⟩

end Map

/-- The image of each bounded restriction of g gives the corresponding
restriction of k. This defines Laver application on cofinal maps. -/
def Applies (f g k : X → X) : Prop :=
  ∀ {F a : X}, On F a g → ∀ x, x ∈ᵣ f a → k x = f F •ᵣ x

variable {f g k : X → X}

theorem application_exists (hf : Map f) (hg : Elementary g) : ∃ k, Applies f g k := by
  have pick (x : X) : ∃ y, ∀ F a, On F a g → x ∈ᵣ f a → y = f F •ᵣ x := by
    obtain ⟨n, hn⟩ := hf.cover x
    obtain ⟨G, hG⟩ := graph_on hg L[n]
    refine ⟨f G •ᵣ x, fun F a hF hx => ?_⟩
    have hp : FO (fun z : X => ∀ w, w ∈ᵣ π₁ (π₁ z) → w ∈ᵣ π₂ (π₁ z) →
      π₁ (π₂ z) •ᵣ w = π₂ (π₂ z) •ᵣ w) := by first_order
    have h := hf.transfer hp ⟪⟪L[n], a⟫, ⟪G, F⟫⟫
    simp only [hf.pair, Rank.left_pair, Rank.right_pair] at h
    exact h.mpr (fun w hw hw' => (hG w hw).trans (hF w hw').symm) x hn hx
  exact ⟨fun x => (pick x).choose, fun h x hx => (pick x).choose_spec _ _ h hx⟩

/-- A total notation, used with proofs of the hypotheses in `applies`. -/
noncomputable def app (f g : X → X) : X → X :=
  open Classical in
  if h : Map f ∧ Elementary g then (application_exists h.1 h.2).choose else id

scoped infixr:80 " ⋆ " => Mitchell.app

theorem applies (hf : Map f) (hg : Elementary g) : Applies f g (f ⋆ g) := by
  unfold app
  rw [dite_eq_left (And.intro hf hg)]
  exact (application_exists hf hg).choose_spec

theorem applies_unique {l : X → X} (hf : Map f) (hg : Elementary g)
    (hk : Applies f g k) (hl : Applies f g l) : k = l := by
  funext x
  obtain ⟨n, hn⟩ := hf.cover x
  obtain ⟨F, hF⟩ := graph_on hg L[n]
  exact (hk hF x hn).trans (hl hF x hn).symm

theorem braid (hf : Map f) (hg : Elementary g) (x : X) :
    (f ⋆ g) (f x) = f (g x) := by
  obtain ⟨n, hn⟩ := Rank.covers x
  obtain ⟨F, hF⟩ := graph_on hg L[n]
  rw [applies hf hg hF (f x) (hf.mem.mpr hn), ← hf.ev, hF x hn]

theorem app_elem (hf : Map f) (hg : Elementary g) : Elementary (f ⋆ g) where
  pair x y := by
    obtain ⟨n, hx, hy, hz⟩ := hf.cover3 x y ⟪x, y⟫
    obtain ⟨F, hF⟩ := graph_on hg L[n]
    have hp : FO (fun z : X => ∀ a b, a ∈ᵣ π₁ z → b ∈ᵣ π₁ z → ⟪a, b⟫ ∈ᵣ π₁ z →
      π₂ z •ᵣ ⟪a, b⟫ = ⟪π₂ z •ᵣ a, π₂ z •ᵣ b⟫) := by first_order
    have h := hf.transfer hp ⟪L[n], F⟫
    simp only [hf.pair, Rank.left_pair, Rank.right_pair] at h
    rw [applies hf hg hF x hx, applies hf hg hF y hy, applies hf hg hF _ hz]
    exact h.mpr (fun a b ha hb hab => by
      rw [hF _ hab, hF _ ha, hF _ hb, hg.pair]) x y hx hy hz
  transfer {p} hp x := by
    obtain ⟨n, hn⟩ := hf.cover x
    obtain ⟨F, hF⟩ := graph_on hg L[n]
    have hq : FO (fun z : X => ∀ a, a ∈ᵣ π₁ z → (p (π₂ z •ᵣ a) ↔ p a)) := by
      apply FO.all
      apply FO.imp
      · first_order
      apply FO.iff
      · exact hp.subst (.ev (.right (.left .var)) (.right .var))
      · exact hp.subst (.right .var)
    have h := hf.transfer hq ⟪L[n], F⟫
    simp only [hf.pair, Rank.left_pair, Rank.right_pair] at h
    rw [applies hf hg hF x hn]
    exact h.mpr (fun a ha => by rw [hF _ ha]; exact hg.transfer hp a) x hn

theorem Map.application (hf : Map f) (hg : Map g) : Map (f ⋆ g) where
  toElementary := app_elem hf hg.toElementary
  cover x := by
    obtain ⟨i, hi⟩ := hf.cover x
    obtain ⟨m, hm⟩ := hg.cover L[i]
    obtain ⟨n, hn⟩ := Rank.covers (f L[m])
    have hk := app_elem hf hg.toElementary
    refine ⟨n, elementary_level hk n _ (hk.mem.mpr hn) x ?_⟩
    rw [braid hf hg.toElementary]
    exact elementary_level (hf.toElementary.comp hg.toElementary) m
      (f L[i]) (hf.mem.mpr hm) x hi

theorem comp_app (hf : Map f) (hg : Map g) (hk : Elementary k) :
    (f ∘ g) ⋆ k = f ⋆ (g ⋆ k) := by
  apply applies_unique (hf.comp hg) hk (applies (hf.comp hg) hk)
  intro F a hF x hx
  exact applies hf (app_elem hg hk) (F := g F) (a := g a)
    (fun y hy => (applies hg hk hF y hy).symm) x hx

theorem ld (hf : Map f) (hg : Map g) (hk : Elementary k) :
    (f ⋆ g) ⋆ (f ⋆ k) = f ⋆ (g ⋆ k) := by
  have h : (f ⋆ g) ∘ f = f ∘ g := funext (braid hf hg.toElementary)
  rw [← comp_app (hf.application hg) hf hk, h, comp_app hf hg hk]

end Mitchell
