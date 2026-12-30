import Mitchell.UniversalHost

/-! # A single host for every countably separating, countably coloured order

Successive stages encode the earlier masks of all weak successors of each
colour. Within the vertex's own colour, only the vertex itself can supply
such data. Thus reverse inclusion of all masks is impossible between
distinct comparable vertices of the same colour. No increasing grading or
well-foundedness of the source order is required.
-/
namespace Mitchell
open V
universe u v

namespace ColoredHost

def tag (c k : Nat) (b : Bool) := Slots.cell c (2*k + Branch.bit b)

theorem tag_inj {c k c' k' : Nat} {b b' : Bool} (h : tag c k b = tag c' k' b') :
    c = c' ∧ k = k' ∧ b = b' := by
  have e := Slots.cell_inj h
  refine ⟨e.1,?_⟩
  have eq := e.2
  cases b <;> cases b' <;> simp [Branch.bit] at eq
  · exact ⟨by omega,rfl⟩
  · omega
  · omega
  · exact ⟨by omega,rfl⟩

structure Vertex where
  color : Nat
  mask : Nat → Nat → Bool
  own : ∀ n k b, mask (n+1) (tag color k b) = true ↔ mask n k = b

def includes (s t : Vertex) : Prop :=
  ∀ n k, t.mask n k = true → s.mask n k = true

def order (s t : Vertex) : Prop := includes s t ∧ s.mask ≠ t.mask

theorem includes_trans {s t u : Vertex} (h : includes s t) (k : includes t u) :
    includes s u := fun n i e => h n i (k n i e)

theorem masks_equal {s t : Vertex} (h : includes s t) (k : includes t s) : s.mask = t.mask := by
  funext n i
  cases hs : s.mask n i <;> cases ht : t.mask n i
  · rfl
  · exact False.elim (Bool.false_ne_true (hs.symm.trans (h n i ht)))
  · exact False.elim (Bool.false_ne_true (ht.symm.trans (k n i hs)))
  · rfl

theorem strict : Strict order where
  irrefl _ h := h.2 rfl
  trans := by
    intro s t u h k
    refine ⟨includes_trans h.1 k.1,?_⟩
    intro e
    apply h.2
    apply masks_equal h.1
    intro n i hs
    exact k.1 n i (e ▸ hs)

theorem same_color {s t : Vertex} (hc : s.color = t.color) (h : includes s t) :
    s.mask = t.mask := by
  funext n i
  have ht := (t.own n i (t.mask n i)).mpr rfl
  have hs := h _ _ ht
  rw [← hc] at hs
  exact (s.own n i _).mp hs

theorem vertex_eq {s t : Vertex} (hc : s.color = t.color) (hm : s.mask = t.mask) : s = t := by
  cases s
  cases t
  dsimp only at hc hm
  subst_vars
  rfl

def test (m : Nat) (x : Vertex) : Prop :=
  (∃ n k, m = 2 * Slots.cell n k ∧ x.mask n k = true) ∨
  (∃ c u, m = 2*c+1 ∧ u.color = c ∧ (x = u ∨ order x u))

def cuts : Cuts order where
  color := Vertex.color
  apart := fun h e => h.2 (same_color e h.1)
  test := test
  down := by
    intro m s t h ht
    rcases ht with ⟨n,k,e,hk⟩ | ⟨c,u,e,hu,htu⟩
    · exact .inl ⟨n,k,e,h.1 n k hk⟩
    · exact .inr ⟨c,u,e,hu,.inr (htu.elim (fun e => e ▸ h) (strict.trans h))⟩
  split := by
    intro s t hn h
    by_cases hi : includes s t
    · have he : s.mask = t.mask := Classical.byContradiction fun he => h ⟨hi,he⟩
      have hc : s.color ≠ t.color := fun h => hn (vertex_eq h he)
      refine ⟨2*t.color+1,.inr ⟨t.color,t,rfl,rfl,.inl rfl⟩,?_⟩
      rintro (⟨n,k,e,_⟩ | ⟨c,u,e,hu,hsu⟩)
      · omega
      have ec : t.color = c := by omega
      have htu : t.color = u.color := ec.trans hu.symm
      rcases hsu with e | hsu
      · exact hc (e.trans rfl ▸ htu.symm)
      · have htu' : order t u := by
          refine ⟨fun n k h => ?_,?_⟩
          · rw [← he]
            exact hsu.1 n k h
          · intro h
            exact hsu.2 (he.trans h)
        exact htu'.2 (same_color htu htu'.1)
    · have ex : ∃ n k, t.mask n k = true ∧ s.mask n k ≠ true :=
        Classical.byContradiction fun h => hi (fun n k ht => Classical.byContradiction fun hs => h ⟨n,k,ht,hs⟩)
      obtain ⟨n,k,ht,hs⟩ := ex
      refine ⟨2*Slots.cell n k,.inl ⟨n,k,rfl,ht⟩,?_⟩
      rintro (⟨n',k',e,h⟩ | ⟨c,u,e,hu,hu'⟩)
      · have he : Slots.cell n k = Slots.cell n' k' := by omega
        obtain ⟨rfl,rfl⟩ := Slots.cell_inj he
        exact hs h
      · omega

variable {P : Type v} {r : P → P → Prop}

noncomputable def masks (C : Cuts r) : Nat → P → Nat → Bool
  | 0, s, k => open Classical in decide (C.test k s)
  | n+1, s, k => open Classical in decide
      (∃ c i b t, k = tag c i b ∧ (s = t ∨ r s t) ∧ C.color t = c ∧ masks C n t i = b)

theorem masks_zero (C : Cuts r) (s : P) (k : Nat) :
    masks C 0 s k = true ↔ C.test k s := by
  classical
  simp [masks]

theorem masks_succ (C : Cuts r) (n : Nat) (s : P) (k : Nat) :
    masks C (n+1) s k = true ↔
      ∃ c i b t, k = tag c i b ∧ (s = t ∨ r s t) ∧ C.color t = c ∧ masks C n t i = b := by
  classical
  simp [masks]

theorem masks_own (C : Cuts r) (n : Nat) (s : P) (k : Nat) (b : Bool) :
    masks C (n+1) s (tag (C.color s) k b) = true ↔ masks C n s k = b := by
  rw [masks_succ]
  constructor
  · rintro ⟨c,i,b',t,e,h,hc,hm⟩
    obtain ⟨rfl,rfl,rfl⟩ := tag_inj e
    have he : s = t := h.elim id (fun h => False.elim (C.apart h hc.symm))
    exact he.symm ▸ hm
  · intro h
    exact ⟨C.color s,k,b,s,rfl,.inl rfl,rfl,h⟩

theorem masks_down (C : Cuts r) (hr : Strict r) {s t : P} (hst : r s t) :
    ∀ n k, masks C n t k = true → masks C n s k = true := by
  intro n k h
  cases n with
  | zero => exact (masks_zero C s k).mpr (C.down hst ((masks_zero C t k).mp h))
  | succ n =>
    obtain ⟨c,i,b,u,e,htu,hc,hm⟩ := (masks_succ C n t k).mp h
    exact (masks_succ C n s k).mpr
      ⟨c,i,b,u,e,.inr (htu.elim (fun e => e ▸ hst) (hr.trans hst)),hc,hm⟩

noncomputable def encode (C : Cuts r) (s : P) : Vertex :=
  ⟨C.color s,fun n k => masks C n s k,fun n k b => masks_own C n s k b⟩

theorem encode_order (C : Cuts r) (hr : Strict r) (s t : P) :
    order (encode C s) (encode C t) ↔ r s t := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have e : s ≠ t := fun he => by subst t; exact h.2 rfl
    obtain ⟨n,ht,hs⟩ := C.split e hn
    exact hs ((masks_zero C s n).mp (h.1 0 n ((masks_zero C t n).mpr ht)))
  · intro h
    refine ⟨masks_down C hr h,?_⟩
    intro e
    have hne : t ≠ s := fun e => hr.irrefl s (e ▸ h)
    have hn : ¬ r t s := fun h' => hr.irrefl s (hr.trans h h')
    obtain ⟨n,hs,ht⟩ := C.split hne hn
    have he := congrFun (congrFun e 0) n
    change masks C 0 s n = masks C 0 t n at he
    exact ht ((masks_zero C t n).mp (he.symm.trans ((masks_zero C s n).mpr hs)))

theorem encode_injective (C : Cuts r) (_hr : Strict r) : Function.Injective (encode C) := by
  intro s t h
  apply Classical.byContradiction
  intro hne
  have hc : C.color s = C.color t := congrArg Vertex.color h
  have hn : ¬ r s t := fun he => (C.apart he) hc
  obtain ⟨n,ht,hs⟩ := C.split hne hn
  have he := congrArg (fun x : Vertex => x.mask 0 n) h
  exact hs ((masks_zero C s n).mp (he.trans ((masks_zero C t n).mpr ht)))

/-- The universal host has at most continuum many labels. -/
noncomputable def bits (x : Vertex) : Branch :=
  open Classical in fun n => decide
    ((∃ k, n = 2*k ∧ x.color = k) ∨
      ∃ i k, n = 2*Slots.cell i k+1 ∧ x.mask i k = true)

theorem bits_color (x : Vertex) (k : Nat) :
    bits x (2*k) = true ↔ x.color = k := by
  classical
  simp only [bits,decide_eq_true_eq]
  constructor
  · rintro (⟨i,e,h⟩ | ⟨i,j,e,h⟩)
    · have : i = k := by omega
      rwa [this] at h
    · omega
  · exact fun h => .inl ⟨k,rfl,h⟩

theorem bits_mask (x : Vertex) (i k : Nat) :
    bits x (2*Slots.cell i k+1) = true ↔ x.mask i k = true := by
  classical
  simp only [bits,decide_eq_true_eq]
  constructor
  · rintro (⟨j,e,h⟩ | ⟨j,l,e,h⟩)
    · omega
    · have he : Slots.cell i k = Slots.cell j l := by omega
      obtain ⟨rfl,rfl⟩ := Slots.cell_inj he
      exact h
  · exact fun h => .inr ⟨i,k,rfl,h⟩

theorem bits_injective : Function.Injective bits := by
  intro s t e
  have hc : s.color = t.color := by
    have h := (bits_color s s.color).mpr rfl
    rw [e] at h
    exact ((bits_color t s.color).mp h).symm
  have hm : s.mask = t.mask := by
    funext i k
    have he := congrFun e (2*Slots.cell i k+1)
    cases hs : s.mask i k <;> cases ht : t.mask i k
    · rfl
    · have h := (bits_mask t i k).mpr ht
      rw [← he] at h
      exact False.elim (Bool.false_ne_true (hs.symm.trans ((bits_mask s i k).mp h)))
    · have h := (bits_mask s i k).mpr hs
      rw [he] at h
      exact False.elim (Bool.false_ne_true (ht.symm.trans ((bits_mask t i k).mp h)))
    · rfl
  exact vertex_eq hc hm

/-- The universal host also has at least continuum many vertices (already
in the left antichain of one two-level input). -/
noncomputable def branchEmbed (x : Branch) : Vertex :=
  encode (TwoLevel.cuts (fun _ (_ : Branch) => False) (fun _ (_ : Branch) => False)
    id id (fun _ _ h => h) (fun _ _ h => h)) (.inl x)

theorem branchEmbed_injective : Function.Injective branchEmbed := by
  intro x y e
  have h := encode_injective
    (TwoLevel.cuts (fun _ (_ : Branch) => False) (fun _ (_ : Branch) => False)
       id id (fun _ _ h => h) (fun _ _ h => h))
    (TwoLevel.strict (fun _ (_ : Branch) => False) (fun _ (_ : Branch) => False)) e
  exact Sum.inl.inj h

def discreteCuts : Cuts (fun _ _ : Nat => False) where
  color := id
  apart := False.elim
  test n x := n = x
  down := fun h => False.elim h
  split := fun {_s t} h _ => ⟨t,rfl,Ne.symm h⟩

theorem colors_surjective : ∀ n : Nat, ∃ x : Vertex, x.color = n :=
  fun n => ⟨encode discreteCuts n,rfl⟩

end ColoredHost

/-- A single family, with countably many critical-point classes, is
universal for the whole class of countably separated and countably
antichain-coloured strict posets. This includes arbitrary well-founded or
ill-founded orders in that class; no natural-number grading is imposed. -/
theorem one_universal_colored_family {lam : V.{u}} (E₀ : RankExtender lam) :
    ∃ (F : ColoredHost.Vertex → RankExtender lam) (E : ColoredHost.Vertex → V.{u}),
      (∀ s, E s = (F s).A.groupedCode (F s).good) ∧ Function.Injective E ∧
      (∀ s t, (F s).crit = (F t).crit ↔ s.color = t.color) ∧
      ∀ {P : Type v} {r : P → P → Prop} (_hr : Strict r) (C : Cuts r),
        ∃ i : P → ColoredHost.Vertex, Function.Injective i ∧
          (∀ s, (i s).color = C.color s) ∧
          (∀ s t, (F (i s)).crit = (F (i t)).crit ↔ C.color s = C.color t) ∧
          ∀ s t, (F (i t)).target (E (i s)) ↔ r s t := by
  obtain ⟨F,E,hE,hinj,hcrit,hord⟩ :=
    grouped_from_separating_downsets E₀ ColoredHost.strict ColoredHost.cuts
  exact ⟨F,E,hE,hinj,hcrit,fun hr C =>
    ⟨ColoredHost.encode C,ColoredHost.encode_injective C hr,fun _ => rfl,
      fun s t => hcrit _ _,fun s t => (hord _ _).trans (ColoredHost.encode_order C hr s t)⟩⟩

/-- A precise obstruction to the countable-downset *method*: the
standard two-level example a_i < b_j iff i ≠ j requires an injective
choice of a separating downset for every index i. This does not assert
that the order cannot be realized by other Mitchell constructions. -/
theorem standard_example_requires_countable {I : Type v}
    (C : Cuts (TwoLevel.fromEdge (fun x y : I => x ≠ y))) :
    AtMostCountable I := by
  classical
  have ex (i : I) : ∃ n, C.test n (.inr i) ∧ ¬ C.test n (.inl i) :=
    C.split (s := .inl i) (t := .inr i) (by intro e; cases e) (fun h => h rfl)
  let f (i : I) := (ex i).choose
  have hf (i : I) := (ex i).choose_spec
  refine ⟨f,?_⟩
  intro i j h
  apply Classical.byContradiction
  intro hn
  have ht := (hf j).1
  change C.test (f j) (.inr j) at ht
  rw [← h] at ht
  exact (hf i).2 (C.down (s := .inl i) (t := .inr j) hn ht)

/-- The very same host works simultaneously for every cylinder-closed
strict order equipped with a countable antichain colouring. -/
theorem one_universal_closed_family {lam : V.{u}} (E₀ : RankExtender lam) :
    ∃ (F : ColoredHost.Vertex → RankExtender lam) (E : ColoredHost.Vertex → V.{u}),
      (∀ s, E s = (F s).A.groupedCode (F s).good) ∧ Function.Injective E ∧
      (∀ s t, (F s).crit = (F t).crit ↔ s.color = t.color) ∧
      ∀ {P : Type v} {r : P → P → Prop} (_hr : Strict r) (c : P → Branch)
        (_h : ClosedOrder r c) (color : P → Nat)
        (_apart : ∀ ⦃s t⦄, r s t → color s ≠ color t),
        ∃ i : P → ColoredHost.Vertex, Function.Injective i ∧
          (∀ s, (i s).color = color s) ∧
          (∀ s t, (F (i s)).crit = (F (i t)).crit ↔ color s = color t) ∧
          ∀ s t, (F (i t)).target (E (i s)) ↔ r s t := by
  obtain ⟨F,E,hF,hinj,hcrit,hu⟩ := one_universal_colored_family E₀
  exact ⟨F,E,hF,hinj,hcrit,fun hr c h color apart =>
    hu hr (ClosedOrder.cuts hr h color apart)⟩

end Mitchell

#print axioms Mitchell.one_universal_colored_family

#print axioms Mitchell.ColoredHost.bits_injective
#print axioms Mitchell.ColoredHost.branchEmbed_injective
#print axioms Mitchell.standard_example_requires_countable

#print axioms Mitchell.one_universal_closed_family

#print axioms Mitchell.ColoredHost.colors_surjective
