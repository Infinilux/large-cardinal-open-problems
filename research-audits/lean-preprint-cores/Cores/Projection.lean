import Cores.Profiles

/-! # The ordinary modal formula. Stages count remaining profile changes.
A same-profile reference uses only the local formula of this stage. -/

namespace Modal
open Form Classical
variable {r : Prop} {A : Input} (M : Model r)

noncomputable def lit (s : Ty A r) (p : Nat) :=
  if s.val.t (atom p) then atom p else neg (atom p)

noncomputable def request (s : Ty A r) (prev : Ty A r → Form) (a : Form) :=
  if need s a then dia (someF (types A r) (fun t =>
    if witness s t a then prev t else bot)) else top

noncomputable def loc (s : Ty A r) (prev : Ty A r → Form) :=
  conj (allF A.keep (lit s)) (allF A.B (request s prev))

noncomputable def alternative (s : Ty A r) (prev : Ty A r → Form) (t : Ty A r) :=
  if ok s t then (if higher s t then prev t else loc t prev) else bot

noncomputable def gate (s : Ty A r) (prev : Ty A r → Form) :=
  box (someF (types A r) (alternative s prev))

noncomputable def stage : Nat → Ty A r → Form
  | 0, _ => bot
  | n+1, s => conj (loc s (stage n)) (gate s (stage n))

def padding (A : Input) := allF A.keep (fun p => disj (atom p) (neg (atom p)))

noncomputable def project (A : Input) (r : Prop) :=
  conj (padding A) (someF (types A r) (fun t =>
    if t.val.t A.goal then stage (A.B.length*2+1) t else bot))

theorem proj_iff (A : Input) (x : M.W) :
    holds M (project A r) x ↔
      ∃ t : Ty A r, t.val.t A.goal ∧ holds M (stage (A.B.length*2+1) t) x := by
  have pad : holds M (padding A) x := by
    apply (all_iff ..).mpr
    intro p _
    rw [disj_iff,holds,holds,holds]
    exact Classical.em _
  rw [project,holds,some_iff]
  constructor
  · rintro ⟨_,t,_,h⟩
    split at h
    · exact ⟨t,by assumption,h⟩
    · exact False.elim h
  · rintro ⟨t,hg,h⟩
    exact ⟨pad,t,types_full _ _ _,by rwa [ite_eq_left hg]⟩

theorem loc_iff (s : Ty A r) (prev) (x : M.W) :
    holds M (loc s prev) x ↔
      (∀ p, p ∈ A.keep → (M.val x p ↔ s.val.t (atom p))) ∧
      ∀ a, a ∈ A.B → need s a → ∃ y t, M.R x y ∧ witness s t a ∧ holds M (prev t) y := by
  rw [loc,holds,all_iff,all_iff]
  constructor
  · rintro ⟨hc,hr⟩
    constructor
    · intro p hp
      have h := hc p hp
      unfold lit at h
      split at h <;> simp only [holds] at h <;> grind
    · intro a ha hn
      have h := hr _ ha
      rw [request,ite_eq_left hn,dia_iff] at h
      obtain ⟨y,hy,h⟩ := h
      obtain ⟨t,_,ht⟩ := (some_iff ..).mp h
      split at ht
      · exact ⟨y,t,hy,by assumption,ht⟩
      · exact False.elim ht
  · rintro ⟨hc,hr⟩
    constructor
    · intro p hp
      have e := hc p hp
      unfold lit
      split <;> simp only [holds] <;> grind
    · intro a ha
      unfold request
      split
      · rename_i hn
        obtain ⟨y,t,hy,hw,h⟩ := hr a ha hn
        rw [dia_iff]
        exact ⟨y,hy,(some_iff ..).mpr ⟨t,types_full _ _ _,by rwa [ite_eq_left hw]⟩⟩
      · exact fun h => h

theorem gate_iff (s : Ty A r) (prev) (x : M.W) :
    holds M (gate s prev) x ↔ ∀ y, M.R x y → ∃ t, ok s t ∧
      ((higher s t ∧ holds M (prev t) y) ∨
      (extendsP t s ∧ holds M (loc t prev) y)) := by
  rw [gate,holds]
  constructor
  · intro h y hy
    obtain ⟨t,_,ht⟩ := (some_iff ..).mp (h y hy)
    unfold alternative at ht
    split at ht
    · rename_i ho
      refine ⟨t,ho,?_⟩
      split at ht
      · exact .inl ⟨by assumption,ht⟩
      · rename_i hn
        exact .inr ⟨Classical.byContradiction (fun e => hn ⟨ho.1,e⟩),ht⟩
    · exact False.elim ht
  · intro h y hy
    obtain ⟨t,ho,ht⟩ := h y hy
    apply (some_iff ..).mpr
    refine ⟨t,types_full _ _ _,?_⟩
    rw [alternative,ite_eq_left ho]
    rcases ht with ⟨hh,hp⟩|⟨le,hl⟩
    · rwa [ite_eq_left hh]
    · rw [ite_eq_right (show ¬ higher s t from fun h => h.2 le)]
      exact hl

/-- The single box is propagated without an assumption about realizing
the negative marker bits in the newly constructed model. -/
theorem propagate {s t : Ty A r} {prev} {x y : M.W}
    (g : holds M (gate s prev) x) (rel : M.R x y)
    (st : extendsP s t) (ts : extendsP t s) : holds M (gate t prev) y := by
  apply (gate_iff ..).mpr
  intro z hz
  obtain ⟨u,ok',case⟩ := (gate_iff ..).mp g z (M.trans rel hz)
  refine ⟨u,⟨ts.trans ok'.1,fun a h => ok'.2 _ (ts.1 a h)⟩,?_⟩
  rcases case with ⟨high,h⟩|⟨low,h⟩
  · exact .inl ⟨⟨ts.trans high.1,fun e => high.2 (e.trans ts)⟩,h⟩
  · exact .inr ⟨low.trans st,h⟩

end Modal
