import MatchingFamily

namespace DeterministicBandwidth

def readWord {A : Type u} {S : Type v} (δ : A → S → Option S) (s : S) : List A → Option S
  | [] => some s
  | a::w => (δ a s).bind (fun t => readWord δ t w)

def Accept {A : Type u} {S : Type v} (δ : A → S → Option S) (F : S → Prop)
    (s : S) (w : List A) : Prop := ∃ t, readWord δ s w = some t ∧ F t

theorem accept_nil {A : Type u} {S : Type v} {δ : A → S → Option S} {F : S → Prop} {s : S} :
    Accept δ F s [] ↔ F s := by simp [Accept,readWord]

theorem accept_cons {A : Type u} {S : Type v} {δ : A → S → Option S} {F : S → Prop}
    {s : S} {a : A} {w : List A} :
    Accept δ F s (a::w) ↔ ∃ t, δ a s = some t ∧ Accept δ F t w := by
  unfold Accept
  cases he : δ a s <;> simp [readWord,he]

/-- Positive forward distance on a circle, with 0 only for the same
    position. This is the usual modular distance with its least
    nonnegative representative. -/
def forwardDistance {n : Nat} (u v : Fin n) : Nat :=
  if u.val ≤ v.val then v.val-u.val else n-u.val+v.val

theorem forwardDistance_pos {n : Nat} {u v : Fin n} (h : v ≠ u) :
    0 < forwardDistance u v := by
  have he : v.val ≠ u.val := fun he => h (Fin.ext he)
  have hu := u.isLt
  unfold forwardDistance
  split <;> omega

theorem forwardDistance_injective {n : Nat} (u : Fin n) :
    Function.Injective (forwardDistance u) := by
  intro v w he
  have hu := u.isLt
  have hv := v.isLt
  have hw := w.isLt
  unfold forwardDistance at he
  split at he <;> split at he <;> exact Fin.ext (by omega)

structure CircularDFA (A : Type u) (n : Nat) where
  start : Fin n
  step : A → Fin n → Option (Fin n)
  final : Fin n → Prop

def CircularDFA.Recognizes {A : Type u} {n : Nat} (M : CircularDFA A n)
    (L : List A → Prop) : Prop :=
  ∀ w, Accept M.step M.final M.start w ↔ L w

def CircularDFA.Width {A : Type u} {n : Nat} (M : CircularDFA A n)
    (k : Nat) : Prop :=
  ∀ a u v, M.step a u = some v → forwardDistance u v ≤ k

/-- Determinism over a q-element alphabet implies outdegree at most q. -/
theorem outdegree_le_alphabet (G : DepthGraph V) {q : Nat} (δ : Fin q → V → Option V)
    (hE : ∀ u v, G.adj u v ↔ ∃ a, δ a u = some v) : d G ≤ q := by
  apply listMax_le
  intro n hn
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hn
  let succ := (List.finRange q).filterMap (fun a => δ a u)
  have hl : r G u 1 ≤ succ.length := by
    apply (layer_nodup G _ _).length_le_of_subset
    intro v hv
    obtain ⟨a,ha⟩ := (hE u v).mp (reach_one.mp ((mem_layer G).mp hv))
    exact List.mem_filterMap.mpr ⟨a,List.mem_finRange a,ha⟩
  have hL : succ.length ≤ q := by
    have h := List.length_filterMap_le (f := fun a : Fin q => δ a u) (l := List.finRange q)
    simpa [succ] using h
  exact Nat.le_trans hl hL

theorem matching_alphabet_cap (G : DepthGraph V) {q : Nat} (δ : Fin q → V → Option V)
    (hE : ∀ u v, G.adj u v ↔ ∃ a, δ a u = some v) (h : U G = B G) :
    U G ≤ q :=
  (matching_iff G).mp h ▸ outdegree_le_alphabet G δ hE

namespace Family

variable {q m : Nat}

def End (x : State q m) : Prop := x = .tail (tailZero m)

def lang (hq : 0 < q) (m : Nat) (w : List (Fin q)) : Prop :=
  ∃ a, w = a :: a :: List.replicate m (zeroLetter hq)

theorem lang_length {hq : 0 < q} {m : Nat} {w : List (Fin q)} (hw : lang hq m w) :
    w.length = m+2 := by obtain ⟨a,rfl⟩ := hw; simp

theorem accepts_tail (hq : 0 < q) (i : Fin (m+1)) (w : List (Fin q)) :
    Accept labelStep End (.tail i : State q m) w ↔
      w = List.replicate i.val (zeroLetter hq) := by
  induction w generalizing i with
  | nil =>
    rw [accept_nil]
    constructor
    · intro h
      have he : .tail i = (State.tail (q := q) (tailZero m)) := h
      have hi := congrArg Fin.val (State.tail.inj he)
      change i.val = 0 at hi
      simp [hi]
    · intro h
      have hi := congrArg List.length h
      simp at hi
      exact congrArg State.tail (Fin.ext hi.symm)
  | cons a w ih =>
    rw [accept_cons]
    by_cases hp : 0 < i.val
    · have hv : i.val = (i.val-1)+1 := by omega
      have hrep : List.replicate i.val (zeroLetter hq) =
          zeroLetter hq :: List.replicate (i.val-1) (zeroLetter hq) := by
        exact congrArg (fun n => List.replicate n (zeroLetter hq)) hv
      rw [hrep,List.cons.injEq]
      by_cases ha : a = zeroLetter hq
      · have hs : labelStep (m := m) a (.tail i) = some (.tail (tailPred i)) := by
          have ha0 : a.val = 0 := congrArg Fin.val ha
          simp [labelStep,ha0,hp]
        rw [hs]
        refine ⟨?_,?_⟩
        · rintro ⟨t,ht,H⟩
          have ht' := Option.some.inj ht
          subst t
          exact ⟨ha,(ih _).mp H⟩
        · rintro ⟨_,hw⟩
          exact ⟨_,rfl,(ih _).mpr hw⟩
      · have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
        simp [labelStep,ha0,ha]
    · have hz : i.val = 0 := by omega
      simp [labelStep,hz]

theorem accepts_branch (hq : 0 < q) (a : Fin q) (w : List (Fin q)) :
    Accept labelStep End (.branch a : State q m) w ↔
      w = a :: List.replicate m (zeroLetter hq) := by
  cases w with
  | nil => simp [accept_nil,End]
  | cons b w =>
    rw [accept_cons,List.cons.injEq]
    by_cases he : b = a
    · have hs : labelStep b (.branch a : State q m) = some (.tail (tailTop m)) := by
        simp [labelStep,he]
      rw [hs]
      constructor
      · rintro ⟨t,ht,H⟩
        have ht' := Option.some.inj ht
        subst t
        exact ⟨he,(accepts_tail hq (tailTop m) w).mp H⟩
      · rintro ⟨_,hw⟩
        exact ⟨_,rfl,(accepts_tail hq (tailTop m) w).mpr hw⟩
    · simp [labelStep,he]

theorem accepts_root (hq : 0 < q) (m : Nat) (w : List (Fin q)) :
    Accept labelStep End (.root : State q m) w ↔ lang hq m w := by
  cases w with
  | nil => simp [accept_nil,End,lang]
  | cons a w =>
    rw [accept_cons]
    constructor
    · rintro ⟨t,ht,hw⟩
      have ht' : .branch a = (t : State q m) := Option.some.inj ht
      subst t
      exact ⟨a,congrArg (a::·) ((accepts_branch hq a w).mp hw)⟩
    · rintro ⟨b,h⟩
      have hb := List.cons.inj h
      have hba := hb.1
      subst b
      exact ⟨.branch a,rfl,(accepts_branch hq a w).mpr hb.2⟩

theorem lang_pairwise_distinct (hq : 0 < q) {m r : Nat} (hne : m ≠ r) :
    lang hq m ≠ lang hq r := by
  intro he
  let a := zeroLetter hq
  let w := a :: a :: List.replicate m a
  have hm : lang hq m w := ⟨a,rfl⟩
  have hr : lang hq r w := by rwa [he] at hm
  exact hne (by have h1 := lang_length hm; have h2 := lang_length hr; omega)

/-- Explicit DFA is residual-minimal: every state is reachable and no two
    states have the same continuation language. -/
theorem residual_injective (hq : 0 < q) {x y : State q m}
    (he : ∀ w, Accept labelStep End x w ↔ Accept labelStep End y w) : x = y := by
  let a := zeroLetter hq
  cases x with
  | root =>
    cases y with
    | root => rfl
    | branch b =>
      have H := (he (a::a::List.replicate m a)).mp ((accepts_root hq m _).mpr ⟨a,rfl⟩)
      have hL := congrArg List.length ((accepts_branch hq b _).mp H)
      simp at hL
    | tail i =>
      have H := (he (a::a::List.replicate m a)).mp ((accepts_root hq m _).mpr ⟨a,rfl⟩)
      have hL := congrArg List.length ((accepts_tail hq i _).mp H)
      simp only [List.length_cons,List.length_replicate] at hL
      have hi := i.isLt
      omega
  | branch b =>
    cases y with
    | root =>
      have H := (he (a::a::List.replicate m a)).mpr ((accepts_root hq m _).mpr ⟨a,rfl⟩)
      have hL := congrArg List.length ((accepts_branch hq b _).mp H)
      simp at hL
    | branch c =>
      have H := (he (b::List.replicate m a)).mp ((accepts_branch hq b _).mpr rfl)
      exact congrArg State.branch (List.cons.inj ((accepts_branch hq c _).mp H)).1
    | tail i =>
      have H := (he (b::List.replicate m a)).mp ((accepts_branch hq b _).mpr rfl)
      have hL := congrArg List.length ((accepts_tail hq i _).mp H)
      simp only [List.length_cons,List.length_replicate] at hL
      have hi := i.isLt
      omega
  | tail i =>
    cases y with
    | root =>
      have H := (he (a::a::List.replicate m a)).mpr ((accepts_root hq m _).mpr ⟨a,rfl⟩)
      have hL := congrArg List.length ((accepts_tail hq i _).mp H)
      simp only [List.length_cons,List.length_replicate] at hL
      have hi := i.isLt
      omega
    | branch b =>
      have H := (he (b::List.replicate m a)).mpr ((accepts_branch hq b _).mpr rfl)
      have hL := congrArg List.length ((accepts_tail hq i _).mp H)
      simp only [List.length_cons,List.length_replicate] at hL
      have hi := i.isLt
      omega
    | tail j =>
      have H := (he (List.replicate i.val a)).mp ((accepts_tail hq i _).mpr rfl)
      have hL := congrArg List.length ((accepts_tail hq j _).mp H)
      simp only [List.length_replicate] at hL
      exact congrArg State.tail (Fin.ext hL)

end Family
end DeterministicBandwidth
