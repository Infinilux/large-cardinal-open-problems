import Mitchell.Complete
import Mitchell.Seed

/-!
# Tests at arbitrary seeds

Star f P s means that the seed s belongs to the extension of P. Only
the bounded membership bits Ext f s A are inspected. Parameters of a
term are carried along by f while the seed need not be in the range.
-/
namespace Mitchell
universe u
variable {X : Type u} [Rank X] {f : X → X} {s : X} {P Q : X → Prop}

theorem cut_exists (P : X → Prop) (n : Nat) :
    ∃ Z : X, ∀ x, x ∈ᵣ Z ↔ x ∈ᵣ L[n] ∧ P x := by
  obtain ⟨Z, _, hZ⟩ := Rank.subsets n (fun x => x ∈ᵣ L[n] ∧ P x) (fun _ h => h.1)
  exact ⟨Z, hZ⟩

noncomputable def cut (P : X → Prop) (n : Nat) := (cut_exists P n).choose

theorem mem_cut (P : X → Prop) (n : Nat) (x) : x ∈ᵣ cut P n ↔ x ∈ᵣ L[n] ∧ P x :=
  (cut_exists P n).choose_spec x

def Star (f : X → X) (P : X → Prop) (s : X) : Prop :=
  ∃ n, Ext f s (cut P n)

theorem Map.test (hf : Map f) (P : X → Prop) {n} (hs : s ∈ᵣ f L[n]) :
    Star f P s ↔ s ∈ᵣ f (cut P n) := by
  refine ⟨?_, fun h => ⟨n, h⟩⟩
  rintro ⟨m, hm⟩
  have hp : FO (fun z : X => ∀ x, x ∈ᵣ π₁ z → x ∈ᵣ π₁ (π₂ z) → x ∈ᵣ π₂ (π₂ z)) :=
    by first_order
  have he := hf.transfer hp ⟪L[n], ⟪cut P m, cut P n⟫⟫
  simp only [hf.pair, Rank.left_pair, Rank.right_pair] at he
  exact he.mpr (fun x hx h => (mem_cut P n x).mpr ⟨hx, ((mem_cut P m x).mp h).2⟩) _ hs hm

theorem Map.large (hf : Map f) {n} (hs : s ∈ᵣ f L[n]) :
    Star f (fun x => x ∈ᵣ L[n]) s := by
  refine ⟨n, hf.incl ?_ _ hs⟩
  exact fun x h => (mem_cut _ _ _).mpr ⟨h, h⟩

theorem Map.top (hf : Map f) (s : X) : Star f (fun _ => True) s := by
  obtain ⟨i, hi⟩ := hf.cover s
  exact ⟨i, hf.incl (fun _ hx => (mem_cut _ _ _).mpr ⟨hx, trivial⟩) _ hi⟩

theorem Star.mono (hf : Map f) (h : Star f P s) (e : ∀ x, P x → Q x) : Star f Q s := by
  obtain ⟨i, hi⟩ := hf.cover s
  rw [hf.test P hi] at h
  apply (hf.test Q hi).mpr
  refine hf.incl ?_ _ h
  intro x hx
  obtain ⟨a,b⟩ := (mem_cut _ _ _).mp hx
  exact (mem_cut _ _ _).mpr ⟨a, e x b⟩

theorem Star.both (hf : Map f) (h : Star f P s) (k : Star f Q s) :
    Star f (fun x => P x ∧ Q x) s := by
  obtain ⟨i, hi⟩ := hf.cover s
  rw [hf.test P hi] at h
  rw [hf.test Q hi] at k
  have hp : FO (fun z : X => ∀ x, x ∈ᵣ π₁ z → x ∈ᵣ π₁ (π₂ z) → x ∈ᵣ π₂ (π₂ z)) :=
    by first_order
  have he := hf.transfer hp ⟪cut P i, ⟪cut Q i, cut (fun x => P x ∧ Q x) i⟫⟫
  simp only [hf.pair, Rank.left_pair, Rank.right_pair] at he
  apply (hf.test _ hi).mpr
  refine he.mpr ?_ s h k
  intro x hx hy
  simp only [mem_cut] at hx hy ⊢
  exact ⟨hx.1, hx.2, hy.2⟩

theorem Map.neg (hf : Map f) (P : X → Prop) (s : X) :
    Star f (fun x => ¬ P x) s ↔ ¬ Star f P s := by
  obtain ⟨i, hi⟩ := hf.cover s
  have hp : FO (fun z : X => ∀ x, x ∈ᵣ π₁ z →
      (x ∈ᵣ π₁ (π₂ z) ↔ (x ∈ᵣ π₂ (π₂ z) → x ∈ᵣ x))) := by first_order
  have he := hf.transfer hp ⟪L[i], ⟪cut (fun x => ¬ P x) i, cut P i⟫⟫
  simp only [hf.pair, Rank.left_pair, Rank.right_pair] at he
  rw [hf.test _ hi, hf.test _ hi]
  have e := he.mpr (fun x hx => by simp only [mem_cut, hx, true_and, Rank.irr]) s hi
  simpa only [Rank.irr] using e

theorem Star.some (hf : Map f) (h : Star f P s) : ∃ x, P x := by
  apply Classical.byContradiction
  intro he
  exact (hf.neg P s).mp ((hf.top s).mono hf (fun x _ hx => he ⟨x, hx⟩)) h

theorem Map.const (hf : Map f) (p : Prop) (s : X) : Star f (fun _ => p) s ↔ p :=
  ⟨fun h => (h.some hf).choose_spec, fun h => (hf.top s).mono hf (fun _ _ => h)⟩

/-- Transfer of a unary first-order predicate with one bundled parameter. -/
theorem Map.fo (hf : Map f) {R : X → X → Prop}
    (hp : FO (fun z : X => R (π₁ z) (π₂ z))) (a s : X) :
    Star f (R a) s ↔ R (f a) s := by
  obtain ⟨i, hi⟩ := hf.cover s
  have hq : FO (fun z : X => ∀ y, y ∈ᵣ π₁ z → (y ∈ᵣ π₁ (π₂ z) ↔ R (π₂ (π₂ z)) y)) := by
    apply FO.all
    apply FO.imp
    · first_order
    apply FO.iff
    · first_order
    have ht : Term (fun w : X => ⟪π₂ (π₂ (π₁ w)), π₂ w⟫) := by first_order
    simpa only [Rank.left_pair, Rank.right_pair] using hp.subst ht
  have he := hf.transfer hq ⟪L[i], ⟪cut (R a) i, a⟫⟫
  simp only [hf.pair, Rank.left_pair, Rank.right_pair] at he
  rw [hf.test _ hi]
  exact he.mpr (fun y hy => by simp only [mem_cut, hy, true_and]) _ hi

theorem Term.comp {t v : X → X} (ht : Term t) (hv : Term v) :
    Term (fun z => t (v z)) := by
  induction ht with
  | var => exact hv
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | ev _ _ ih ik => exact .ev ih ik
  | pair _ _ ih ik => exact .pair ih ik

/-- Reindexing by a term with one bundled parameter. -/
theorem Map.reindex (hf : Map f) {t : X → X} (ht : Term t) (a s : X) (P : X → Prop) :
    Star f P (t ⟪f a, s⟫) ↔ Star f (fun x => P (t ⟪a, x⟫)) s := by
  obtain ⟨i, hi⟩ := hf.cover s
  obtain ⟨m, hm⟩ := hf.cover (t ⟪f a, s⟫)
  let Q := fun z x : X => t ⟪π₁ z, x⟫ ∈ᵣ π₂ z
  have hp : FO (fun z : X => Q (π₁ z) (π₂ z)) := by
    unfold Q
    have e : FO (fun z : X => t (π₁ z) ∈ᵣ π₂ z) := by
      have e' : Term (fun z : X => t (π₁ z)) := ht.comp (.left .var)
      exact .mem e' (.right .var)
    have e' : Term (fun z : X => ⟪⟪π₁ (π₁ z), π₂ z⟫, π₂ (π₁ z)⟫) := by first_order
    simpa only [Rank.left_pair, Rank.right_pair] using e.subst e'
  have hq (b) := hf.fo (R := Q) hp ⟪a, b⟫ s
  simp only [Q, hf.pair, Rank.left_pair, Rank.right_pair] at hq
  rw [hf.test _ hm, ← hq]
  constructor
  · exact fun h => h.mono hf (fun x hx => ((mem_cut _ _ _).mp hx).2)
  · intro h
    have hl := (hq L[m]).mpr hm
    exact (hl.both hf h).mono hf (fun _ hx => (mem_cut _ _ _).mpr hx)

theorem Map.subst (hf : Map f) {t : X → X} (ht : Term t) (s : X) (P : X → Prop) :
    Star f P (t s) ↔ Star f (fun x => P (t x)) s := by
  have e : Term (fun z : X => t (π₂ z)) := ht.comp (.right .var)
  simpa only [Rank.right_pair] using hf.reindex e s s P

end Mitchell

namespace Mitchell
universe u
variable {X : Type u} [Rank X] {f : X → X}

/-- A ground map into X is bounded on a large set, even when no common
bound on all its values is available. The diagonal is what forces the
pulled-back thread to be constant. -/
theorem Good.bounded (hf : Good f) (s : X) (v : X → X) :
    ∃ n, Star f (fun x => v x ∈ᵣ L[n]) s := by
  apply Classical.byContradiction
  intro hn
  let D := fun (n : Nat) (z : X) => π₁ z = π₂ z ∧ ¬ v (π₁ z) ∈ᵣ L[n]
  have hD (n) : Star f (D n) ⟪s, s⟫ := by
    rw [hf.toMap.subst (t := fun x => ⟪x, x⟫) (by first_order) s]
    simp only [D, Rank.left_pair, Rank.right_pair, true_and]
    exact (hf.toMap.neg _ s).mpr (fun e => hn ⟨n, e⟩)
  obtain ⟨i, hi⟩ := hf.cover ⟪s, s⟫
  obtain ⟨w, hw⟩ := hf.cc (fun n => cut (D n) i)
    ⟨fun _ => s, fun n => (hf.toMap.test _ hi).mp (hD n)⟩
  have he (n) : w n = w (n+1) ∧ ¬ v (w n) ∈ᵣ L[n] := by
    simpa only [D, Rank.left_pair, Rank.right_pair] using ((mem_cut _ _ _).mp (hw n)).2
  have eq (n) : w 0 = w n := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (he n).1
  obtain ⟨n, h⟩ := Rank.covers (v (w 0))
  rw [eq n] at h
  exact (he n).2 h

/-- Represent an arbitrary X-valued ground function by one small graph
at the seed. The graph agrees with it on a large set. -/
theorem Good.restrict (hf : Good f) (s : X) (v : X → X) :
    ∃ F, Star f (fun x => v x = F •ᵣ x) s := by
  obtain ⟨i, hi⟩ := hf.cover s
  obtain ⟨m, hm⟩ := hf.bounded s v
  obtain ⟨F, _, hF⟩ := Rank.subsets (max i m) (fun z : X =>
    ∃ x, x ∈ᵣ L[i] ∧ v x ∈ᵣ L[m] ∧ z = ⟪x, v x⟫) (by
      rintro _ ⟨x, h, k, rfl⟩
      exact Rank.closed (grow (Nat.le_max_left ..) h) (grow (Nat.le_max_right ..) k))
  refine ⟨F, ((hf.toMap.large hi).both hf.toMap hm).mono hf.toMap ?_⟩
  intro x hx
  symm
  apply Rank.eval_of_graph
  intro y
  rw [hF]
  constructor
  · rintro ⟨z, _, _, hz⟩
    obtain ⟨rfl, e⟩ := pair_inj hz
    exact e
  · rintro rfl
    exact ⟨x, hx.1, hx.2, rfl⟩

theorem Map.paired (hf : Map f) (H : X → X → X → Prop) {n} {b x y : X}
    (hb : b ∈ᵣ f L[n]) (hx : x ∈ᵣ f L[n]) (hy : y ∈ᵣ f L[n]) :
    Star f (fun z => H (π₁ (π₁ z)) (π₂ (π₁ z)) (π₂ z)) ⟪⟪b, x⟫, y⟫ ↔
      ⟪⟪b, x⟫, y⟫ ∈ᵣ f (box H n) := by
  let D := fun z => H (π₁ (π₁ z)) (π₂ (π₁ z)) (π₂ z)
  obtain ⟨m, hm⟩ := hf.cover ⟪⟪b, x⟫, y⟫
  have hp : FO (fun z : X => ∀ a u v, a ∈ᵣ π₁ (π₁ z) → u ∈ᵣ π₁ (π₁ z) →
    v ∈ᵣ π₁ (π₁ z) → ⟪⟪a, u⟫, v⟫ ∈ᵣ π₂ (π₁ z) →
    (⟪⟪a, u⟫, v⟫ ∈ᵣ π₁ (π₂ z) ↔ ⟪⟪a, u⟫, v⟫ ∈ᵣ π₂ (π₂ z))) := by first_order
  have he := hf.transfer hp ⟪⟪L[n], L[m]⟫, ⟪cut D m, box H n⟫⟫
  simp only [hf.pair, Rank.left_pair, Rank.right_pair] at he
  rw [hf.test _ hm]
  refine he.mpr ?_ _ _ _ hb hx hy hm
  intro a u v ha hu hv h
  simp only [mem_cut, D, box_spec, Rank.left_pair, Rank.right_pair, ha, hu, hv, h, true_and]

end Mitchell
