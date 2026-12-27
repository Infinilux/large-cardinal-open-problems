import Std

namespace LiminalBurning

structure Graph (V : Type u) where
  vertices : List V
  nodup : vertices.Nodup
  complete : ∀ x, x ∈ vertices
  adj : V → V → Prop

variable {V : Type u}

structure Board (V : Type u) where
  burned : V → Prop
  revealed : V → Prop

def initial : Board V := ⟨fun _ => False, fun _ => False⟩
def Full (s : Board V) : Prop := ∀ x, s.burned x
def Known (s : Board V) (x : V) : Prop := s.burned x ∨ s.revealed x
def Exhausted (s : Board V) : Prop := ∀ x, Known s x

def Spread (G : Graph V) (b : V → Prop) (x : V) : Prop :=
  b x ∨ ∃ y, b y ∧ G.adj y x

def propagate (G : Graph V) (s : Board V) : Board V :=
  ⟨Spread G s.burned,s.revealed⟩

def reveal (s : Board V) (menu : List V) : Board V :=
  ⟨s.burned,fun x => s.revealed x ∨ x ∈ menu⟩

def ignite (s : Board V) (a : Option V) : Board V :=
  ⟨fun x => s.burned x ∨ a = some x,s.revealed⟩

noncomputable def freshList (G : Graph V) (s : Board V) : List V := by
  classical
  exact G.vertices.filter fun x => decide (¬ Known s x)

theorem fresh_mem (G : Graph V) (s : Board V) (x : V) :
    x ∈ freshList G s ↔ ¬ Known s x := by
  classical
  simp [freshList,G.complete]

theorem fresh_nodup (G : Graph V) (s : Board V) : (freshList G s).Nodup := by
  unfold freshList
  exact G.nodup.sublist List.filter_sublist

noncomputable def freshCount (G : Graph V) (s : Board V) : Nat := (freshList G s).length

/-- The Saboteur reveals exactly k fresh unburned vertices when possible;
    otherwise it reveals every fresh one. Boards encode persistent
    eligibility rather than restricting ignition to the current menu. -/
def LegalMenu (G : Graph V) (k : Nat) (s : Board V) (menu : List V) : Prop :=
  menu.Nodup ∧ (∀ x ∈ menu, ¬ Known s x) ∧ menu.length = min k (freshCount G s)

def Eligible (s : Board V) (x : V) : Prop := s.revealed x ∧ ¬ s.burned x

def LegalIgnition (s : Board V) (a : Option V) : Prop :=
  match a with
  | some x => Eligible s x
  | none => ∀ x, ¬ Eligible s x

def prepare (G : Graph V) (s : Board V) (m : List V) : Board V :=
  reveal (propagate G s) m

def next (G : Graph V) (s : Board V) (m : List V) (a : Option V) : Board V :=
  ignite (prepare G s m) a

/-- Finite-horizon strategy with the actual alternating quantifiers.
    Propagation happens before revealing, and every legal menu receives
    some legal ignition reply. Completed games can be padded. -/
def Achieve (G : Graph V) (k : Nat) (P : Board V → Prop) : Nat → Board V → Prop
  | 0, s => P s
  | t+1, s =>
    ∀ m, LegalMenu G k (propagate G s) m →
      ∃ a, LegalIgnition (prepare G s m) a ∧ Achieve G k P t (next G s m a)

def Win (G : Graph V) (k t : Nat) : Prop := Achieve G k Full t (initial : Board V)

theorem ignition_exists (s : Board V) : ∃ a, LegalIgnition s a := by
  classical
  by_cases h : ∃ x, Eligible s x
  · obtain ⟨x,hx⟩ := h
    exact ⟨some x,hx⟩
  · exact ⟨none,fun x hx => h ⟨x,hx⟩⟩

theorem menu_exists (G : Graph V) (k : Nat) (s : Board V) : ∃ m, LegalMenu G k s m := by
  let m := (freshList G s).take k
  refine ⟨m,(fresh_nodup G s).sublist (List.take_sublist k _),?_,List.length_take⟩
  intro x hx
  exact (fresh_mem G s x).mp ((List.take_sublist k _).subset hx)

theorem know_propagate (G : Graph V) (s : Board V) (x : V) :
    Known s x → Known (propagate G s) x := by
  rintro (h|h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

theorem know_reveal (s : Board V) (m : List V) (x : V) :
    Known (reveal s m) x ↔ Known s x ∨ x ∈ m := by
  unfold Known reveal
  exact or_assoc.symm

theorem know_ignite (s : Board V) (a : Option V) (h : LegalIgnition s a) (x : V) :
    Known (ignite s a) x ↔ Known s x := by
  constructor
  · rintro ((hB|hI)|hR)
    · exact Or.inl hB
    · cases hI
      exact Or.inr h.1
    · exact Or.inr hR
  · rintro (hB|hR)
    · exact Or.inl (Or.inl hB)
    · exact Or.inr hR

theorem exhausted_iff {G : Graph V} {s : Board V} : Exhausted s ↔ freshCount G s = 0 := by
  classical
  constructor
  · intro h
    cases hE : freshList G s with
    | nil => exact congrArg List.length hE
    | cons a rest =>
      have hM : a ∈ freshList G s := hE.symm ▸ List.mem_cons_self
      exact False.elim ((fresh_mem G s a).mp hM (h a))
  · intro h x
    apply Classical.byContradiction
    intro hn
    have hx := (fresh_mem G s x).mpr hn
    have hp := List.length_pos_of_mem hx
    exact Nat.ne_of_gt hp h

theorem fresh_propagate_le (G : Graph V) (s : Board V) :
    freshCount G (propagate G s) ≤ freshCount G s := by
  apply (fresh_nodup G _).length_le_of_subset
  intro x hx
  exact (fresh_mem G s x).mpr (fun h => (fresh_mem G _ x).mp hx (know_propagate G s x h))

theorem fresh_propagate_strict (G : Graph V) (s : Board V) {x : V}
    (hf : ¬ Known s x) (hb : Spread G s.burned x) :
    freshCount G (propagate G s)+1 ≤ freshCount G s := by
  have hN : (x :: freshList G (propagate G s)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,fresh_nodup G _⟩
    intro h
    exact (fresh_mem G _ x).mp h (Or.inl hb)
  apply hN.length_le_of_subset
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact (fresh_mem G s v).mpr hf
  · exact (fresh_mem G s v).mpr
      (fun h => (fresh_mem G _ v).mp hv (know_propagate G s v h))

private theorem card_eq {a b : List V} (ha : a.Nodup) (hb : b.Nodup)
    (h : ∀ x, x ∈ a ↔ x ∈ b) : a.length = b.length :=
  Nat.le_antisymm (ha.length_le_of_subset (fun x hx => (h x).mp hx))
    (hb.length_le_of_subset (fun x hx => (h x).mpr hx))

theorem fresh_reveal (G : Graph V) (k : Nat) {s : Board V} {m : List V}
    (hm : LegalMenu G k s m) :
    freshCount G (reveal s m) + min k (freshCount G s) = freshCount G s := by
  classical
  have hN : (freshList G (reveal s m) ++ m).Nodup := by
    refine List.nodup_append.mpr ⟨fresh_nodup G _,hm.1,?_⟩
    intro x hx y hy he
    subst y
    exact (fresh_mem G _ x).mp hx ((know_reveal s m x).mpr (Or.inr hy))
  have hC := card_eq hN (fresh_nodup G s) (fun x => by
    rw [List.mem_append,fresh_mem,fresh_mem,know_reveal]
    constructor
    · rintro (h|h)
      · exact fun hx => h (Or.inl hx)
      · exact hm.2.1 x h
    · intro h
      by_cases he : x ∈ m
      · exact Or.inr he
      · exact Or.inl (fun hh => hh.elim h he))
  rw [List.length_append,hm.2.2] at hC
  exact hC

theorem fresh_ignite (G : Graph V) {s : Board V} {a : Option V}
    (h : LegalIgnition s a) : freshCount G (ignite s a) = freshCount G s :=
  card_eq (fresh_nodup G _) (fresh_nodup G _) (fun x => by rw [fresh_mem,fresh_mem,know_ignite s a h])

theorem next_exhausted (G : Graph V) {s : Board V} (h : Exhausted s) (m : List V)
    {a : Option V} (ha : LegalIgnition (prepare G s m) a) :
    Exhausted (next G s m a) := by
  intro x
  apply (know_ignite _ _ ha x).mpr
  exact (know_reveal _ _ x).mpr (Or.inl (know_propagate G s x (h x)))

theorem achieve_compose {G : Graph V} {k m n : Nat} {P Q : Board V → Prop} {s : Board V}
    (h : Achieve G k P m s) (hq : ∀ s, P s → Achieve G k Q n s) :
    Achieve G k Q (m+n) s := by
  induction m generalizing s with
  | zero => simpa only [Nat.zero_add] using hq s h
  | succ m ih =>
    rw [Nat.succ_add]
    intro menu hm
    obtain ⟨a,ha,hh⟩ := h menu hm
    exact ⟨a,ha,ih hh⟩

theorem exhausted_achieve (G : Graph V) (k t : Nat) {s : Board V} (h : Exhausted s) :
    Achieve G k Exhausted t s := by
  induction t generalizing s with
  | zero => exact h
  | succ t ih =>
    intro m _
    obtain ⟨a,ha⟩ := ignition_exists (prepare G s m)
    exact ⟨a,ha,ih (next_exhausted G h m ha)⟩

def ordinaryRound (G : Graph V) (a : Option V) (b : V → Prop) (x : V) : Prop :=
  Spread G b x ∨ a = some x

def ordinaryRun (G : Graph V) : List (Option V) → (V → Prop) → V → Prop
  | [], b => b
  | a::w, b => ordinaryRun G w (ordinaryRound G a b)

theorem ordinary_mono (G : Graph V) (w : List (Option V)) {s t : V → Prop}
    (h : ∀ x, s x → t x) : ∀ x, ordinaryRun G w s x → ordinaryRun G w t x := by
  induction w generalizing s t with
  | nil => exact h
  | cons a w ih =>
    apply ih
    rintro x ((hb|⟨y,hy,he⟩)|ha)
    · exact Or.inl (Or.inl (h x hb))
    · exact Or.inl (Or.inr ⟨y,h y hy,he⟩)
    · exact Or.inr ha

/-- After all vertices are revealed or already burned, any prescribed
    ordinary schedule is usable, repaired on the fly if a centre has
    already burned after the current round's propagation. -/
theorem finish_exhausted (G : Graph V) (k : Nat) (w : List (Option V))
    {s : Board V} (hs : Exhausted s) (hw : ∀ x, ordinaryRun G w s.burned x) :
    Achieve G k Full w.length s := by
  classical
  induction w generalizing s with
  | nil => exact hw
  | cons a w ih =>
    intro m _
    let r := prepare G s m
    have hk : Exhausted r := fun x =>
      (know_reveal _ _ x).mpr (Or.inl (know_propagate G s x (hs x)))
    have hh : ∃ b, LegalIgnition r b ∧ ∀ x, ordinaryRound G a s.burned x → (ignite r b).burned x := by
      cases a with
      | none =>
        obtain ⟨b,hb⟩ := ignition_exists r
        refine ⟨b,hb,?_⟩
        rintro x (hx|hx)
        · exact Or.inl hx
        · cases hx
      | some v =>
        by_cases hv : r.burned v
        · obtain ⟨b,hb⟩ := ignition_exists r
          refine ⟨b,hb,?_⟩
          rintro x (hx|hE)
          · exact Or.inl hx
          · cases hE
            exact Or.inl hv
        · have he : Eligible r v := ⟨(hk v).resolve_left hv,hv⟩
          exact ⟨some v,he,fun _ h => h⟩
    obtain ⟨b,hb,hInc⟩ := hh
    refine ⟨b,hb,ih (next_exhausted G hs m hb) ?_⟩
    exact fun x => ordinary_mono G w hInc x (hw x)

#print axioms finish_exhausted

end LiminalBurning
