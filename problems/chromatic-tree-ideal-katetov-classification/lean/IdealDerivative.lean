import MarkerCompactness

namespace IdealHierarchy
open Chromatic (Increasing Unbounded)

abbrev Pred (X : Type) := X → Prop

def Sub {X : Type} (P Q : Pred X) : Prop := ∀ x, P x → Q x

def Preimage {X Y : Type} (f : X → Y) (P : Pred Y) : Pred X := fun x => P (f x)

structure Ideal (X : Type) where
  small : Pred X → Prop
  empty : small (fun _ => False)
  down : ∀ {P Q}, small Q → Sub P Q → small P
  union : ∀ {P Q}, small P → small Q → small (fun x => P x ∨ Q x)
  proper : ¬ small (fun _ => True)

def Katetov {X Y : Type} (J : Ideal X) (K : Ideal Y) : Prop :=
  ∃ f : Y → X, ∀ P, J.small P → K.small (Preimage f P)

def Fubini {X Y : Type} (J : Ideal X) (K : Ideal Y) : Ideal (X × Y) where
  small P := J.small (fun x => ¬ K.small (fun y => P (x,y)))
  empty := J.down J.empty (fun x h => h K.empty)
  down := by
    intro P Q h hsub
    exact J.down h (fun x hp hq => hp (K.down hq (fun y hy => hsub _ hy)))
  union := by
    intro P Q hp hq
    apply J.down (J.union hp hq)
    intro x hn
    classical
    by_cases he : K.small (fun y => P (x,y))
    · exact Or.inr (fun hh => hn (K.union he hh))
    · exact Or.inl he
  proper := fun h => J.proper (J.down h (fun _ _ => K.proper))

def Bounded (P : Pred Nat) : Prop := ∃ N, ∀ n ≥ N, ¬ P n

def FinIdeal : Ideal Nat where
  small := Bounded
  empty := ⟨0,fun _ _ h => h⟩
  down := fun h he => by obtain ⟨N,hN⟩ := h; exact ⟨N,fun n hn hp => hN n hn (he n hp)⟩
  union := fun h1 h2 => by
    obtain ⟨N,hN⟩ := h1
    obtain ⟨M,hM⟩ := h2
    exact ⟨max N M,fun n hn h => h.elim (hN n (by omega)) (hM n (by omega))⟩
  proper := fun h => by obtain ⟨N,hN⟩ := h; exact hN N (Nat.le_refl _) trivial

theorem not_bounded_iff_unbounded (P : Pred Nat) : ¬ Bounded P ↔ Unbounded P := by
  constructor
  · intro h n
    apply Classical.byContradiction
    intro hh
    exact h ⟨n,fun m hm hp => hh ⟨m,hm,hp⟩⟩
  · intro h hh
    obtain ⟨N,hN⟩ := hh
    obtain ⟨m,hm,hp⟩ := h N
    exact hN m hm hp

def Tree (X : Type) := List X → Prop
def PrefixClosed {X : Type} (T : Tree X) : Prop :=
  ∀ p q, T (p ++ q) → T p

def Succ {X : Type} (T : Tree X) (s : List X) : Pred X := fun a => T (s ++ [a])

def Derivative {X : Type} (J : Ideal X) (T : Tree X) : Tree X :=
  fun s => T s ∧ ¬ J.small (Succ T s)

theorem derivative_mono {X : Type} (J : Ideal X) {S T : Tree X} (h : Sub S T) :
    Sub (Derivative J S) (Derivative J T) :=
  fun s hs => ⟨h s hs.1,fun ht => hs.2 (J.down ht (fun _a ha => h _ ha))⟩

theorem derivative_contracts {X : Type} (J : Ideal X) (T : Tree X) :
    Sub (Derivative J T) T := fun _ h => h.1

theorem positive_nonempty {X : Type} (J : Ideal X) {P : Pred X} (h : ¬J.small P) :
    ∃ a, P a := by
  apply Classical.byContradiction
  intro hn
  exact h (J.down J.empty (fun x hx => hn ⟨x,hx⟩))

-- It suffices for our use to prove prefix-closure for the finite-ideal
-- trace under a pair-block derivative. General positive sets need not
-- have a positive set of siblings at ancestors; the derivative need
-- not be downward closed for arbitrary prefix-closed trees.
def Core {X : Type} (J : Ideal X) (T : Tree X) : Tree X :=
  fun s => ∃ P : Tree X, P s ∧ Sub P T ∧ Sub P (Derivative J P)

theorem core_subset {X : Type} (J : Ideal X) (T : Tree X) : Sub (Core J T) T := by
  intro s h
  obtain ⟨P,hP,hsub,_⟩ := h
  exact hsub s hP

theorem core_postfixed {X : Type} (J : Ideal X) (T : Tree X) :
    Sub (Core J T) (Derivative J (Core J T)) := by
  intro s h
  obtain ⟨P,hP,hs,hD⟩ := h
  have hC : Sub P (Core J T) := fun t ht => ⟨P,ht,hs,hD⟩
  exact derivative_mono J hC s (hD s hP)

theorem core_fixed {X : Type} (J : Ideal X) (T : Tree X) :
    Derivative J (Core J T) = Core J T := by
  funext s
  exact propext ⟨fun h => h.1,fun h => core_postfixed J T s h⟩

theorem core_mono {X : Type} (J : Ideal X) {T S : Tree X} (h : Sub T S) :
    Sub (Core J T) (Core J S) := by
  intro s hs
  obtain ⟨P,hp,hsub,hpost⟩ := hs
  exact ⟨P,hp,fun q hq => h _ (hsub q hq),hpost⟩

def Flatten {X : Type} : List (X × X) → List X
  | [] => []
  | (a,b) :: p => a :: b :: Flatten p

theorem flatten_append {X : Type} (p q : List (X × X)) :
    Flatten (p ++ q) = Flatten p ++ Flatten q := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a; simp [Flatten,ih]

theorem flatten_length {X : Type} (p : List (X × X)) :
    (Flatten p).length = 2*p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases a
    simp only [Flatten,List.length_cons,ih]
    omega

theorem flatten_injective {X : Type} {p q : List (X × X)} (h : Flatten p = Flatten q) :
    p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons a q => cases a; contradiction
  | cons a p ih =>
    cases q with
    | nil => cases a; contradiction
    | cons c q =>
      rcases a with ⟨a,b⟩
      rcases c with ⟨c,d⟩
      simp only [Flatten,List.cons.injEq] at h
      obtain ⟨rfl,rfl,h⟩ := h
      exact congrArg (List.cons (a,b)) (ih h)

def Block {X : Type} (T : Tree X) : Tree (X × X) := fun p => T (Flatten p)

-- The fully pruned core is exactly preserved by blocking pairs.  This
-- does not assume any given witness itself is prefix-closed.
theorem block_core {X : Type} (J : Ideal X) {T : Tree X} (hT : PrefixClosed T) :
    Core (Fubini J J) (Block T) = Block (Core J T) := by
  classical
  funext p
  apply propext
  constructor
  · rintro ⟨P,hP,hsub,hpost⟩
    let good := fun q a => ¬J.small (fun b => P (q ++ [(a,b)]))
    let Q : Tree X := fun s =>
      (∃ q, P q ∧ s = Flatten q) ∨
      (∃ q a, P q ∧ good q a ∧ s = Flatten q ++ [a])
    refine ⟨Q,Or.inl ⟨p,hP,rfl⟩,?_,?_⟩
    · intro s hs
      rcases hs with ⟨q,hq,rfl⟩ | ⟨q,a,hq,ha,rfl⟩
      · exact hsub q hq
      · obtain ⟨b,hb⟩ := positive_nonempty J ha
        apply hT (Flatten q ++ [a]) [b]
        have ht := hsub _ hb
        change T (Flatten (q ++ [(a,b)])) at ht
        rw [flatten_append] at ht
        simpa [Flatten,List.append_assoc] using ht
    · intro s hs
      refine ⟨hs,?_⟩
      rcases hs with ⟨q,hq,rfl⟩ | ⟨q,a,hq,ha,rfl⟩
      · have hg : ¬J.small (good q) := (hpost q hq).2
        exact fun he => hg (J.down he (fun a ha => Or.inr ⟨q,a,hq,ha,rfl⟩))
      · exact fun he => ha (J.down he (fun b hb => Or.inl
          ⟨q ++ [(a,b)],hb,by rw [flatten_append]; simp [Flatten,List.append_assoc]⟩))
  · rintro ⟨P,hP,hsub,hpost⟩
    refine ⟨Block P,hP,fun q hq => hsub _ hq,fun q hq => ⟨hq,?_⟩⟩
    have hOuter := (hpost (Flatten q) hq).2
    intro he
    apply hOuter
    apply J.down he
    intro a ha
    change ¬J.small (fun b => P (Flatten (q ++ [(a,b)])))
    have hInner := (hpost _ ha).2
    intro hsmall
    apply hInner
    exact J.down hsmall (fun b hb => by rw [flatten_append]; simpa [Flatten,List.append_assoc,Succ] using hb)

-- Forward functoriality of the derivative under any Katetov map.
def MapNode {X Y : Type} (f : Y → X) (s : List Y) : List X := s.map f

theorem derivative_simulation {X Y : Type} {J : Ideal X} {K : Ideal Y}
    {f : Y → X} (hf : ∀ P, J.small P → K.small (Preimage f P))
    {S : Tree X} {T : Tree Y} (h : ∀ s, T s → S (MapNode f s)) :
    ∀ s, Derivative K T s → Derivative J S (MapNode f s) := by
  intro s hs
  refine ⟨h s hs.1,fun hsmall => hs.2 (K.down (hf _ hsmall) ?_)⟩
  intro a ha
  have hh := h (s ++ [a]) ha
  simpa [MapNode,Preimage,Succ] using hh

theorem core_simulation {X Y : Type} {J : Ideal X} {K : Ideal Y}
    {f : Y → X} (hf : ∀ P, J.small P → K.small (Preimage f P))
    {S : Tree X} {T : Tree Y} (h : ∀ s, T s → S (MapNode f s)) :
    ∀ s, Core K T s → Core J S (MapNode f s) := by
  intro s hs
  obtain ⟨P,hP,hsub,hpost⟩ := hs
  let Q : Tree X := fun t => ∃ r, P r ∧ MapNode f r = t
  refine ⟨Q,⟨s,hP,rfl⟩,?_,?_⟩
  · rintro t ⟨r,hr,rfl⟩
    exact h r (hsub r hr)
  · rintro t ⟨r,hr,rfl⟩
    refine ⟨⟨r,hr,rfl⟩,fun hsmall => (hpost r hr).2 (K.down (hf _ hsmall) ?_)⟩
    intro a ha
    exact ⟨r ++ [a],ha,by simp [MapNode]⟩

-- Arbitrary well-founded iteration, including finite and limit stages.
-- This definition agrees with the usual derivative recursion at successor
-- and limit stages for contractive monotone derivatives.
def Iterate {X I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    (J : Ideal X) (S : Tree X) (i : I) : Tree X :=
  wf.fix (C := fun _ => Tree X) (fun i prev s => S s ∧
    ∀ j (h : lt j i), Derivative J (prev j h) s) i

theorem iterate_eq {X I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    (J : Ideal X) (S : Tree X) (i : I) (s : List X) :
    Iterate wf J S i s ↔ S s ∧ ∀ j, lt j i → Derivative J (Iterate wf J S j) s := by
  exact Iff.of_eq (congrFun (WellFounded.fix_eq (C := fun _ => Tree X) wf
    (fun i prev s => S s ∧ ∀ j (h : lt j i), Derivative J (prev j h) s) i) s)

theorem iterate_simulation {X Y I : Type} {lt : I → I → Prop} (wf : WellFounded lt)
    {J : Ideal X} {K : Ideal Y}
    {f : Y → X} (hf : ∀ P, J.small P → K.small (Preimage f P))
    {S : Tree X} {T : Tree Y} (h : ∀ s, T s → S (MapNode f s)) :
    ∀ i s, Iterate wf K T i s → Iterate wf J S i (MapNode f s) := by
  intro i
  induction i using wf.induction with
  | h i ih =>
    intro s hs
    have hh := (iterate_eq wf K T i s).mp hs
    exact (iterate_eq wf J S i _).mpr ⟨h s hh.1,
      fun j hj => derivative_simulation hf (ih j hj) s (hh.2 j hj)⟩

#print axioms block_core
#print axioms iterate_simulation
end IdealHierarchy
