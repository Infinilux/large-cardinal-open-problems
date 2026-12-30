import Mitchell.Answer

/-!
# Countably many downsets and antichain colours

The same colour may be used for arbitrarily many incomparable vertices.
Even columns encode the downward closure of each colour class. Odd
columns encode the separating downsets. Each column is repeated cofinally.
-/
namespace Mitchell
universe u v

/-- A countable family of downward closed sets separating each ordered
non-comparison of distinct points, and a countable antichain colouring.
In particular P itself need not inject into the naturals. -/
structure Cuts {P : Type v} (r : P → P → Prop) where
  color : P → Nat
  apart {s t} : r s t → color s ≠ color t
  test : Nat → P → Prop
  down {n s t} : r s t → test n t → test n s
  split {s t} : s ≠ t → ¬ r s t → ∃ n, test n t ∧ ¬ test n s

namespace Cuts
open Slots
variable {P : Type v} {r : P → P → Prop} (C : Cuts r)

def tag (s : P) : Nat := cell (2 * C.color s) 0

def column (s : P) (k : Nat) : Prop :=
  (∃ u, (s = u ∨ r s u) ∧ k = 2 * C.color u) ∨
  (∃ n, C.test n s ∧ k = 2 * n + 1)

def allSlots (s : P) : Mask := fun i =>
  ∃ k n, C.column s k ∧ i = cell k n

def chosen (s : P) : Mask := fun i => C.allSlots s i ∧ i ≠ C.tag s

theorem own (s : P) : C.allSlots s (C.tag s) :=
  ⟨_, 0, .inl ⟨s, .inl rfl, rfl⟩, rfl⟩

theorem absent (s : P) : ¬ C.chosen s (C.tag s) := fun h => h.2 rfl

theorem many (s : P) (n : Nat) : ∃ i, n < i ∧ C.chosen s i := by
  refine ⟨cell (2 * C.color s) (n+1), cell_high _ _, ?_, ?_⟩
  · exact ⟨_,_,.inl ⟨s,.inl rfl,rfl⟩,rfl⟩
  · intro e
    exact Nat.succ_ne_zero _ (cell_inj e).2

theorem nest (hr : Strict r) {s t : P} (h : r s t) :
    ∀ i, C.allSlots t i → C.chosen s i := by
  rintro _ ⟨k,n,(⟨u,hu,rfl⟩|⟨m,hm,rfl⟩),rfl⟩
  · have hsu : r s u := hu.elim (fun e => e ▸ h) (hr.trans h)
    refine ⟨⟨_,_,.inl ⟨u,.inr hsu,rfl⟩,rfl⟩,fun he => C.apart hsu ?_⟩
    have e := (cell_inj he).1
    omega
  · refine ⟨⟨_,_,.inr ⟨m,C.down h hm,rfl⟩,rfl⟩,fun he => ?_⟩
    have e := (cell_inj he).1
    omega

theorem missed {s t : P} (hne : s ≠ t) (h : ¬ r s t) (n : Nat) :
    ∃ i, n < i ∧ C.chosen t i ∧ ¬ C.chosen s i := by
  obtain ⟨m,ht,hs⟩ := C.split hne h
  refine ⟨cell (2*m+1) (n+1),cell_high _ _,⟨⟨_,_,.inr ⟨m,ht,rfl⟩,rfl⟩,?_⟩,?_⟩
  · exact fun he => Nat.succ_ne_zero _ (cell_inj he).2
  · rintro ⟨⟨k,a,(⟨u,_,rfl⟩|⟨l,hl,rfl⟩),he⟩,_⟩
    · have := (cell_inj he).1
      omega
    · have := (cell_inj he).1
      exact hs (by rwa [show m = l by omega])

variable {X : Type u} [Rank X] {j : X → X}
noncomputable def map (j : X → X) (s : P) :=
  anchor j (C.chosen s) (C.tag s)

theorem good (hj : Start j) (s : P) : Good (C.map j s) := hj.anchorGood _ _

theorem exact_read (hj : Start j) {s t : P} (h : Readable (C.map j t) (C.map j s)) :
    r s t := by
  by_cases e : s = t
  · subst t
    exact False.elim (hj.diagonal (C.tag s) (C.many s) h)
  · by_cases hs : r s t
    · exact hs
    · exact False.elim (hj.separated _ _ (C.missed e hs) h)

theorem edge (hj : Start j) (hr : Strict r) {s t : P} (h : r s t) :
    ∃ k, Good k ∧ C.map j s = C.map j t ⋆ k :=
  hj.literal (C.own t) (fun _ => Iff.rfl) (C.nest hr h) (C.tag s)

theorem comparison (hj : Start j) (hr : Strict r) (s t : P) :
    Below (C.map j s) (C.map j t) ↔ r s t := by
  refine ⟨fun h => C.exact_read hj (read_ext (C.good hj t).toElementary h), ?_⟩
  intro h
  obtain ⟨k,hk,e⟩ := C.edge hj hr h
  rw [e]
  exact (image_below (C.good hj t).toMap hk.toElementary).1

/-- Even when the critical points agree, a single missing column
distinguishes the maps on some level of the original ladder. -/
theorem differs (hj : Start j) {s t : P} (hne : s ≠ t) (hn : ¬ r s t) :
    C.map j s ≠ C.map j t := by
  obtain ⟨i,hi,ht,hs⟩ := C.missed hne hn (C.tag s + C.tag t)
  have a := hj.jump (C.chosen s) (show C.tag s < i by omega)
  have b := hj.jump (C.chosen t) (show C.tag t < i by omega)
  rw [ite_eq_right hs] at a
  rw [ite_eq_left ht] at b
  intro he
  have e := congrFun he L[mark i - 1]
  unfold map at e
  rw [a,b] at e
  have := level_eq.mp e
  omega

theorem injective (hj : Start j) (hr : Strict r) :
    Function.Injective (fun s => Ext (C.map j s)) := by
  intro s t eq
  have em : C.map j s = C.map j t := ext_injective eq
  by_cases e : s = t
  · exact e
  by_cases h : r s t
  · exact False.elim (C.differs hj (Ne.symm e) (fun h' => hr.irrefl s (hr.trans h h')) em.symm)
  · exact False.elim (C.differs hj e h em)

end Cuts
end Mitchell

namespace Mitchell
universe u v
variable {P : Type v} {r : P → P → Prop} {j : V.{u} → V.{u}} {M} {κ lam : V.{u}}

namespace I2
variable (H : I2 j M κ lam) (C : Cuts r)

noncomputable def scaled (s : P) : RankExtender lam where
  A := H.ladder
  height := rfl
  f := C.map H.embedding.restrict s
  good := C.good H.start s
  crit := H.ladder.κ (mark (C.tag s))
  rankToRank := H.ladder.J_i2 (C.good H.start s) H.ordinal
    (H.start.critical (C.absent s)) (H.start.anchorOrbit (C.absent s))

theorem scaled_order (hr : Strict r) (s t : P) :
    (H.scaled C s).Mitchell (H.scaled C t) ↔ r s t := by
  unfold RankExtender.Mitchell
  rw [RankExtender.code_eq]
  exact (membership_iff H.ladder.founded (H.scaled C t).good _).trans
    (C.comparison H.start hr s t)

theorem scaled_injective (hr : Strict r) :
    Function.Injective (fun s => (H.scaled C s).code) := by
  intro s t h
  change (H.scaled C s).code = (H.scaled C t).code at h
  rw [RankExtender.code_eq,RankExtender.code_eq] at h
  exact C.injective H.start hr (pack_inj H.ladder.founded h)

theorem scaled_color (s t : P) :
    (H.scaled C s).crit = (H.scaled C t).crit ↔ C.color s = C.color t := by
  constructor
  · intro h
    have e : H.ladder.level (mark (C.tag s)) =
        H.ladder.level (mark (C.tag t)) := congrArg V.stage h
    rw [← H.ladder.inc_level, ← H.ladder.inc_level] at e
    have ee := (Slots.cell_inj (mark_inj (level_eq.mp (H.ladder.inc_inj e)))).1
    omega
  · intro h
    change H.ladder.κ (mark (Slots.cell (2*C.color s) 0)) =
      H.ladder.κ (mark (Slots.cell (2*C.color t) 0))
    rw [h]

end I2

/-- One rank-to-rank extender realizes the entire order simultaneously.
Colour equality, including between different vertices, is equivalent to
equality of the critical points of the assigned extenders. -/
theorem from_separating_downsets (E₀ : RankExtender lam) (hr : Strict r) (C : Cuts r) :
    ∃ E : P → RankExtender lam,
      Function.Injective (fun s => (E s).code) ∧
      (∀ s t, (E s).crit = (E t).crit ↔ C.color s = C.color t) ∧
      ∀ s t, (E s).Mitchell (E t) ↔ r s t :=
  ⟨E₀.rankToRank.scaled C, E₀.rankToRank.scaled_injective C hr,
    E₀.rankToRank.scaled_color C, E₀.rankToRank.scaled_order C hr⟩

end Mitchell
