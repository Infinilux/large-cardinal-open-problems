import LanguageBandwidth

namespace DeterministicBandwidth

variable {S : Type u} {A : Type v}

def EdgeOf (δ : A → S → Option S) (u v : S) : Prop := ∃ a, δ a u = some v

theorem read_append (δ : A → S → Option S) (s : S) (w v : List A) :
    readWord δ s (w++v) = (readWord δ s w).bind (fun t => readWord δ t v) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    cases he : δ a s <;> simp [readWord,he,ih]

theorem reach_of_read {δ : A → S → Option S} {s t : S} {w : List A}
    (h : readWord δ s w = some t) : Reach (EdgeOf δ) s w.length t := by
  induction w generalizing s with
  | nil =>
    have he : s = t := Option.some.inj h
    subst t
    exact .zero
  | cons a w ih =>
    cases he : δ a s with
    | none => simp [readWord,he] at h
    | some x =>
      have hh : readWord δ x w = some t := by simpa [readWord,he] using h
      have hp : Reach (EdgeOf δ) s 1 x := reach_one.mpr ⟨a,he⟩
      simpa only [List.length_cons,Nat.add_comm 1] using hp.append (ih hh)

theorem read_of_reach {δ : A → S → Option S} {s t : S} {n : Nat}
    (h : Reach (EdgeOf δ) s n t) :
    ∃ w : List A, w.length = n ∧ readWord δ s w = some t := by
  induction h with
  | zero => exact ⟨[],rfl,rfl⟩
  | @succ n x y _ hE ih =>
    obtain ⟨a,ha⟩ := hE
    obtain ⟨w,hw,hr⟩ := ih
    exact ⟨w++[a],by simp [hw],by simp [read_append,hr,readWord,ha]⟩

/-- Semantic finite-language DFA with trimness and a positive longest
    accepted length. A bounded depth graph is derived, not assumed. -/
structure TrimFiniteDFA (S : Type u) (A : Type v) where
  states : List S
  nodup : states.Nodup
  complete : ∀ q, q ∈ states
  step : A → S → Option S
  initial : S
  final : S → Prop
  D : Nat
  positive : 0 < D
  reaches : ∀ q, ∃ w, readWord step initial w = some q
  coaccessible : ∀ q, ∃ w, Accept step final q w
  longest : ∃ w, w.length = D ∧ Accept step final initial w
  bounded : ∀ w, Accept step final initial w → w.length ≤ D

def TrimFiniteDFA.depthGraph (M : TrimFiniteDFA S A) : DepthGraph S where
  vertices := M.states
  nodup := M.nodup
  complete := M.complete
  adj := EdgeOf M.step
  start := M.initial
  D := M.D
  positive := M.positive
  attainable := by
    obtain ⟨w,hw,v,hv,_⟩ := M.longest
    exact ⟨v,hw ▸ reach_of_read hv⟩
  reachable := by
    intro q
    obtain ⟨w,hw⟩ := M.reaches q
    exact ⟨w.length,reach_of_read hw⟩
  bounded := by
    intro i q hq
    obtain ⟨u,hu,hU⟩ := read_of_reach hq
    obtain ⟨v,t,ht,hF⟩ := M.coaccessible q
    have hA : Accept M.step M.final M.initial (u++v) :=
      ⟨t,by rw [read_append,hU]; exact ht,hF⟩
    have hN := M.bounded _ hA
    rw [List.length_append,hu] at hN
    omega

/-- The exact matching classification directly on the trim DFA's
    accepted-language semantics. -/
theorem trim_dfa_matching_iff (M : TrimFiniteDFA S A) :
    U M.depthGraph = B M.depthGraph ↔ U M.depthGraph = d M.depthGraph :=
  matching_iff M.depthGraph

theorem trim_dfa_alphabet_cap {q : Nat} (M : TrimFiniteDFA S (Fin q))
    (h : U M.depthGraph = B M.depthGraph) : U M.depthGraph ≤ q :=
  matching_alphabet_cap M.depthGraph M.step (fun _ _ => Iff.rfl) h

#print axioms trim_dfa_matching_iff
#print axioms trim_dfa_alphabet_cap

end DeterministicBandwidth
