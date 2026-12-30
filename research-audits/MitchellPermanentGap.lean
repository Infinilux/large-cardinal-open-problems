import Std

/-! Ben-Neria–Müller Q5.1/Q5.2, paper Appendix B.
Only the one-step permanent-gap argument is checked here. The standard
finite-seed representations, elementarity, rank bounds in inaccessible
layers, and closure of the definability hull under section/evaluation are
inputs. No gap-avoidance property is assumed of the represented sequence. -/

namespace MitchellPermanentGap
universe u v
variable {O : Type u} [LT O]
def Le (x y : O) : Prop := x = y ∨ x < y

structure OrderData (O : Type u) [LT O] where
  trans : ∀ {a b c : O}, a < b → b < c → a < c
  tri : ∀ a b : O, a < b ∨ a = b ∨ b < a
  irrefl : ∀ a : O, ¬ a < a
  wf : WellFounded (fun a b : O => a < b)

variable (o : OrderData O)
include o

def Gap (δ μ x : O) : Prop := Le δ x ∧ x < μ

theorem le_trans_lt {a b c : O} (h : Le a b) (h' : b < c) : a < c :=
  h.elim (fun he => he.symm ▸ h') (fun hh => o.trans hh h')

theorem below_not_le {a b : O} (h : a < b) : ¬ Le b a := by
  intro h'
  exact o.irrefl b (le_trans_lt o h' h)

theorem least_of (P : O → Prop) (x : O) (hx : P x) :
    ∃ a, P a ∧ ∀ b, b < a → ¬ P b := by
  classical
  induction x using o.wf.induction with
  | h x ih =>
    by_cases h : ∃ y, y < x ∧ P y
    · obtain ⟨y,hy,hy'⟩ := h
      exact ih y hy hy'
    · exact ⟨x,hx,fun y hy hy' => h ⟨y,hy,hy'⟩⟩

/-- A weak bounded membership graph determines an ordinal-valued
section whenever the value is below the truncation height. -/
theorem ordinal_section_unique (θ a b : O) (ha : a < θ) (hb : b < θ)
    (h : ∀ y, y < θ → (y < a ↔ y < b)) : a = b := by
  rcases o.tri a b with hab | hab | hba
  · exact False.elim (o.irrefl a ((h a ha).mpr hab))
  · exact hab
  · exact False.elim (o.irrefl b ((h b hb).mp hba))

/-- The first crossing is in the bounded layer, and no image lies in
the gap. A crossing below δ comes from the usual critical sequence. -/
theorem range_avoids_and_crosses
    (g : O → O) (H : O → Prop) (δ μ θ : O)
    (mono : ∀ a b, a < b → g a < g b)
    (cross : ∃ a, a < δ ∧ Le δ (g a))
    (μθ : Le μ θ)
    (readSection : ∀ a, a < δ → g a < θ → H (g a))
    (omits : ∀ x, H x → ¬ Gap δ μ x) :
    (∀ a, ¬ Gap δ μ (g a)) ∧ ∃ a, a < δ ∧ Le μ (g a) := by
  obtain ⟨x,hx,hx'⟩ := cross
  obtain ⟨a,ha,hmin⟩ := least_of o (fun a => Le δ (g a)) x hx'
  have had : a < δ := by
    rcases o.tri a x with h | h | h
    · exact o.trans h hx
    · exact h.symm ▸ hx
    · exact False.elim (hmin x h hx')
  have nlt : ¬ g a < μ := by
    intro h
    have ht : g a < θ := μθ.elim (fun e => e ▸ h) (fun e => o.trans h e)
    exact omits (g a) (readSection a had ht) ⟨ha,h⟩
  have hm : Le μ (g a) := by
    rcases o.tri μ (g a) with h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · exact False.elim (nlt h)
  refine ⟨?_,a,had,hm⟩
  intro b hb
  rcases o.tri b a with h | h | h
  · exact hmin b h hb.1
  · exact nlt (h ▸ hb.2)
  · exact nlt (o.trans (mono a b h) hb.2)

variable {D : Type v}

omit o in
noncomputable def clip (zero β : O) (name : D → O) : D → O :=
  open Classical in fun x => if name x < β then name x else zero

omit o in
theorem clip_bounded (zero β : O) (hzero : zero < β) (name : D → O) :
    ∀ x, clip zero β name x < β := by
  classical
  intro x
  by_cases h : name x < β <;> simp [clip,h,hzero]

/-- Boolean evaluation at the fixed seed commutes with the definable
truncation, by elementarity. The untruncated names do not need a common
rank bound: the clipped names have the same domain and a bounded range. -/
theorem permanent_gap
    (g : O → O) (H : O → Prop) (δ μ θ zero : O)
    (name : Nat → D → O) (eval : (D → O) → O)
    (mono : ∀ a b, a < b → g a < g b)
    (cross : ∃ a, a < δ ∧ Le δ (g a))
    (μθ : Le μ θ)
    (room : ∀ a, a < δ → ∃ β, a < β ∧ β < δ ∧ zero < β)
    (readSection : ∀ a, a < δ → g a < θ → H (g a))
    (omits : ∀ x, H x → ¬ Gap δ μ x)
    (clip_eval : ∀ β f, β < δ → eval (clip zero β f) =
      (@ite O (eval f < g β) (Classical.propDecidable _) (eval f) (g zero)))
    (read_eval : ∀ β f, β < δ → (∀ d, f d < β) → eval f < θ → H (eval f)) :
    ∀ m, ¬ Gap δ μ (eval (name m)) := by
  classical
  obtain ⟨_,a,ha,hm⟩ := range_avoids_and_crosses o g H δ μ θ mono cross μθ readSection omits
  obtain ⟨β,hab,hβ,hzero⟩ := room a ha
  have hμ : μ < g β := le_trans_lt o hm (mono a β hab)
  intro m hg
  have hh : eval (name m) < g β := o.trans hg.2 hμ
  have he : eval (clip zero β (name m)) = eval (name m) := by
    rw [clip_eval β (name m) hβ, ite_eq_left hh]
  have ht : eval (name m) < θ :=
    μθ.elim (fun e => e ▸ hg.2) (fun e => o.trans hg.2 e)
  have hin := read_eval β (clip zero β (name m)) hβ
    (clip_bounded zero β hzero _) (he.symm ▸ ht)
  rw [he] at hin
  exact omits _ hin hg

omit o [LT O] in
/-- First finite-seed computation of Appendix B. The input is the
standard elementary-image law for the definable weak graph operation,
not hull membership of the graph. The latter is obtained by evaluating
the image of the bounded name with the seed in the hull. -/
theorem weak_graph_in_hull
    {Emb : Type u} {Graph : Type v} {Seed : Type v}
    (W : O → Emb → Graph) (fOrd : O → O)
    (fImage : (Seed → Graph) → Seed → Graph)
    (jEmb : (Seed → Emb) → Seed → Emb) (F : Seed → Emb)
    (a : Seed) (β : O)
    (smallName : (Seed → Graph) → Prop)
    (bounded : smallName (fun x => W β (F x)))
    (inRange : (Seed → Graph) → Prop)
    (imageInRange : ∀ code, smallName code → inRange (fImage code))
    (seedInHull : Seed → Prop) (ha : seedInHull a)
    (H : Graph → Prop)
    (hullEval : ∀ code x, inRange code → seedInHull x → H (code x))
    (imageWeakGraph : ∀ code α x,
      fImage (fun y => W α (code y)) x = W (fOrd α) (jEmb code x)) :
    H (W (fOrd β) (jEmb F a)) := by
  have h := hullEval _ a (imageInRange _ bounded) ha
  rwa [imageWeakGraph] at h

end MitchellPermanentGap

#print axioms MitchellPermanentGap.ordinal_section_unique
#print axioms MitchellPermanentGap.range_avoids_and_crosses
#print axioms MitchellPermanentGap.clip_bounded
#print axioms MitchellPermanentGap.permanent_gap
#print axioms MitchellPermanentGap.weak_graph_in_hull
