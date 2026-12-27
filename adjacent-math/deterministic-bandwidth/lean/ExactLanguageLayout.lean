import LanguageBandwidth

namespace DeterministicBandwidth
namespace Family

variable {q m : Nat}

def position : State q m → Fin (q+m+2)
  | .root => ⟨0,by omega⟩
  | .branch a => ⟨a.val+1,by have := a.isLt; omega⟩
  | .tail i => ⟨q+1+(m-i.val),by omega⟩

theorem position_injective : Function.Injective (@position q m) := by
  intro u v he
  have h := congrArg Fin.val he
  cases u with
  | root =>
    cases v with
    | root => rfl
    | branch a => simp [position] at h
    | tail i => simp only [position] at h; omega
  | branch a =>
    have ha := a.isLt
    cases v with
    | root => simp [position] at h
    | branch b =>
      simp only [position] at h
      exact congrArg State.branch (Fin.ext (by omega))
    | tail i =>
      simp only [position] at h
      omega
  | tail i =>
    have hi := i.isLt
    cases v with
    | root => simp [position] at h
    | branch a =>
      have ha := a.isLt
      simp only [position] at h
      omega
    | tail j =>
      have hj := j.isLt
      simp only [position] at h
      exact congrArg State.tail (Fin.ext (by omega))

theorem position_surjective (p : Fin (q+m+2)) : ∃ u : State q m, position u = p := by
  have hp := p.isLt
  by_cases h : p.val = 0
  · exact ⟨.root,Fin.ext h.symm⟩
  · by_cases hl : p.val ≤ q
    · exact ⟨.branch ⟨p.val-1,by omega⟩,Fin.ext (show p.val-1+1 = p.val by omega)⟩
    · let i : Fin (m+1) := ⟨m-(p.val-(q+1)),by omega⟩
      refine ⟨.tail i,Fin.ext ?_⟩
      change q+1+(m-(m-(p.val-(q+1)))) = p.val
      omega

noncomputable def unposition (p : Fin (q+m+2)) : State q m :=
  Classical.choose (position_surjective p)

theorem position_unposition (p : Fin (q+m+2)) : position (unposition p) = p :=
  Classical.choose_spec (position_surjective p)

theorem unposition_position (s : State q m) : unposition (position s) = s :=
  position_injective (position_unposition (position s))

theorem edge_forward {u v : State q m} (hq : 0 < q) (he : Edge u v) :
    (position u).val < (position v).val ∧ forwardDistance (position u) (position v) ≤ q := by
  have H : (position u).val < (position v).val ∧ (position v).val-(position u).val ≤ q := by
    cases he with
    | first a =>
      have ha := a.isLt
      simp only [position,Nat.sub_zero]
      omega
    | second a =>
      have ha := a.isLt
      simp only [position,tailTop]
      omega
    | @countdown i hi =>
      have hlt := i.isLt
      simp only [position,tailPred]
      omega
  refine ⟨H.1,?_⟩
  unfold forwardDistance
  rw [ite_eq_left (Nat.le_of_lt H.1)]
  exact H.2

noncomputable def witness (q m : Nat) : CircularDFA (Fin q) (q+m+2) where
  start := position (.root : State q m)
  step := fun a p => (labelStep a (unposition p)).map position
  final := fun p => p = position (.tail (tailZero m) : State q m)

private theorem witness_step (a : Fin q) (s : State q m) :
    (witness q m).step a (position s) = (labelStep a s).map position := by
  simp only [witness,unposition_position]

private theorem witness_read (s : State q m) (w : List (Fin q)) :
    readWord (witness q m).step (position s) w =
      (readWord labelStep s w).map position := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [readWord,witness_step]
    cases he : labelStep a s with
    | none => rfl
    | some t => exact ih t

theorem witness_recognizes (hq : 0 < q) (m : Nat) : (witness q m).Recognizes (lang hq m) := by
  intro w
  rw [← accepts_root hq m w]
  change Accept (witness q m).step (witness q m).final
    (position (.root : State q m)) w ↔ _
  unfold Accept
  rw [witness_read]
  cases hr : readWord labelStep (.root : State q m) w with
  | none => simp
  | some t =>
    constructor
    · rintro ⟨z,hz,hf⟩
      have he : position t = z := Option.some.inj hz
      have hh : z = position (.tail (tailZero m) : State q m) := hf
      exact ⟨t,rfl,position_injective (he.trans hh)⟩
    · rintro ⟨z,hz,hf⟩
      have he : t = z := Option.some.inj hz
      exact ⟨position t,rfl,congrArg position (he.trans hf)⟩

theorem witness_width (hq : 0 < q) (m : Nat) : (witness q m).Width q := by
  intro a u v h
  have hs : (labelStep a (unposition u : State q m)).map position = some v := h
  cases he : labelStep a (unposition u : State q m) with
  | none => simp [he] at hs
  | some t =>
    have he' : position t = v := by simpa only [he,Option.map_some,Option.some.injEq] using hs
    have hE : Edge (unposition u) t := (edge_iff_label hq).mpr ⟨a,he⟩
    have hb := (edge_forward hq hE).2
    rwa [position_unposition,he'] at hb

private theorem start_succ_exists {n : Nat} (hq : 0 < q) {M : CircularDFA (Fin q) n}
    (hm : M.Recognizes (lang hq m)) (a : Fin q) :
    ∃ s, M.step a M.start = some s ∧
      Accept M.step M.final s (a::List.replicate m (zeroLetter hq)) :=
  accept_cons.mp ((hm _).mpr ⟨a,rfl⟩)

private noncomputable def successor {n : Nat} (hq : 0 < q) {M : CircularDFA (Fin q) n}
    (hm : M.Recognizes (lang hq m)) (a : Fin q) : Fin n :=
  Classical.choose (start_succ_exists hq hm a)

private theorem successor_spec {n : Nat} (hq : 0 < q) {M : CircularDFA (Fin q) n}
    (hm : M.Recognizes (lang hq m)) (a : Fin q) :
    M.step a M.start = some (successor hq hm a) ∧
      Accept M.step M.final (successor hq hm a) (a::List.replicate m (zeroLetter hq)) :=
  Classical.choose_spec (start_succ_exists hq hm a)

private theorem successor_not_start {n : Nat} (hq : 0 < q) {M : CircularDFA (Fin q) n}
    (hm : M.Recognizes (lang hq m)) (a : Fin q) : successor hq hm a ≠ M.start := by
  intro he
  have H := (successor_spec hq hm a).2
  rw [he] at H
  have hL := lang_length ((hm _).mp H)
  simp at hL

private theorem successor_injective {n : Nat} (hq : 0 < q) {M : CircularDFA (Fin q) n}
    (hm : M.Recognizes (lang hq m)) : Function.Injective (successor hq hm) := by
  intro a b he
  have hacc : Accept M.step M.final M.start (a::b::List.replicate m (zeroLetter hq)) := by
    refine accept_cons.mpr ⟨successor hq hm a,(successor_spec hq hm a).1,?_⟩
    rw [he]
    exact (successor_spec hq hm b).2
  obtain ⟨c,hc⟩ := (hm _).mp hacc
  obtain ⟨ha,ht⟩ := List.cons.inj hc
  exact ha.trans (List.cons.inj ht).1.symm

/-- Lower bound holds for *every* circular partial-DFA representation of
    the language, not merely for layouts of its minimal residual DFA. -/
theorem language_width_lower {n k : Nat} (hq : 0 < q) {M : CircularDFA (Fin q) n}
    (hm : M.Recognizes (lang hq m)) (hk : M.Width k) : q ≤ k := by
  let f (a : Fin q) := forwardDistance M.start (successor hq hm a)
  let l := (List.finRange q).map f
  have hinj : Function.Injective f := fun a b he =>
    successor_injective hq hm (forwardDistance_injective M.start he)
  have hN : l.Nodup := by
    unfold l
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange _)).imp
      (fun hne he => hne (hinj he))
  have hsub : l ⊆ List.range' 1 k := by
    intro z hz
    obtain ⟨a,_,hr⟩ := List.mem_map.mp hz
    subst z
    have hp : 0 < f a := forwardDistance_pos (successor_not_start hq hm a)
    have hb : f a ≤ k := hk a M.start _ (successor_spec hq hm a).1
    exact List.mem_range'.mpr ⟨f a-1,by omega,by omega⟩
  have hl := hN.length_le_of_subset hsub
  simpa [l] using hl

/-- The explicit infinite family attains both bounds and its actual minimum
    circular deterministic bandwidth is exactly q. -/
theorem exact_family_result (hq : 0 < q) (m : Nat) :
    U (graph hq m) = q ∧ B (graph hq m) = q ∧
      (∃ n, ∃ M : CircularDFA (Fin q) n, M.Recognizes (lang hq m) ∧ M.Width q) ∧
      ∀ n k (M : CircularDFA (Fin q) n), M.Recognizes (lang hq m) → M.Width k → q ≤ k := by
  have h := family_matches hq m
  exact ⟨h.1,h.2.1,⟨_,witness q m,witness_recognizes hq m,witness_width hq m⟩,
    fun _ _ _ hl hw => language_width_lower hq hl hw⟩

#print axioms exact_family_result
#print axioms language_width_lower
#print axioms lang_pairwise_distinct

end Family
end DeterministicBandwidth
