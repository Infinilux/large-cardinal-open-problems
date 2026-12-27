import Std

/-! The two-core-point construction for an arbitrary simple graph.
No finiteness assumption on the underlying vertex type is needed. -/
namespace TreePathHypergraphs.Attachment

variable {X : Type}
abbrev V (X : Type) := Bool ⊕ X
abbrev Adj (X : Type) := V X → V X → Prop

def q (b : Bool) : V X := Sum.inl b
def leaf (x : X) : V X := Sum.inr x
def q0 : V X := q false
def q1 : V X := q true

private theorem qneq : (q0 : V X) ≠ q1 := by simp [q0,q1,q]
private theorem leafneq (b : Bool) (x : X) : (q b : V X) ≠ leaf x := by simp [q,leaf]

def Sym (A : Adj X) : Prop := ∀ u v, A u v → A v u
def NoLoops (A : Adj X) : Prop := ∀ v, ¬ A v v

def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

def prev {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

private theorem nextCases {n : Nat} (i : Fin n) :
    (next i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  unfold next
  dsimp
  split <;> rename_i h
  · exact Nat.mod_eq_of_lt h
  · rw [show i.val + 1 = n by omega, Nat.mod_self]

private theorem prevCases {n : Nat} (i : Fin n) :
    (prev i).val = if i.val = 0 then n - 1 else i.val - 1 := by
  have hi := i.isLt
  unfold prev
  dsimp
  split <;> rename_i h
  · rw [h, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private theorem nextPrev {n : Nat} (i : Fin n) : next (prev i) = i := by
  apply Fin.ext
  have hi := i.isLt
  rw [nextCases, prevCases]
  split <;> split <;> omega

private theorem prevNextDistinct {n : Nat} (hn : 3 ≤ n) (i : Fin n) :
    prev i ≠ next i := by
  intro he
  have hh := congrArg Fin.val he
  have hi := i.isLt
  rw [prevCases, nextCases] at hh
  split at hh <;> split at hh <;> omega

def NoCycle (A : Adj X) : Prop :=
  ∀ (n : Nat) (p : Fin n → V X), 3 ≤ n →
    (∀ i j, p i = p j → i = j) →
    (∀ i, A (p i) (p (next i))) → False

def Follows (A : Adj X) : List (V X) → Prop
  | a :: b :: tl => A a b ∧ Follows A (b :: tl)
  | _ => True

def PathOn (A : Adj X) (vs : List (V X)) : Prop :=
  ∃ l : List (V X), l.Perm vs ∧ Follows A l

inductive Reach (A : Adj X) : V X → V X → Prop
  | refl (x) : Reach A x x
  | step {x y} (h : A x y) : Reach A x y
  | trans {x y z} : Reach A x y → Reach A y z → Reach A x z

def Connected (A : Adj X) : Prop := ∀ u v, Reach A u v
def Tree (A : Adj X) : Prop := Sym A ∧ NoLoops A ∧ NoCycle A ∧ Connected A

def Represents (A : Adj X) (E : X → X → Prop) : Prop :=
  PathOn A [q0,q1] ∧
    (∀ x, PathOn A [q0,q1,leaf x]) ∧
    ∀ x y, E x y → PathOn A [q0,q1,leaf x,leaf y]

def Bipartite (E : X → X → Prop) : Prop :=
  ∃ c : X → Bool, ∀ x y, E x y → c x ≠ c y

private theorem fin3Cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel

private theorem triangleForbidden (A : Adj X) (ha : NoCycle A)
    {u v w : V X} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (ea : A u v) (eb : A v w) (ec : A w u) : False := by
  let p (i : Fin 3) := if i = 0 then u else if i = 1 then v else w
  have hinj : ∀ i j, p i = p j → i = j := by
    intro i j h
    rcases fin3Cases i with rfl|rfl|rfl <;> rcases fin3Cases j with rfl|rfl|rfl <;>
      first | rfl | exact (uv h).elim | exact (uw h).elim | exact (vw h).elim |
        exact (uv h.symm).elim | exact (uw h.symm).elim | exact (vw h.symm).elim
  have hadj : ∀ i, A (p i) (p (next i)) := by
    intro i
    rcases fin3Cases i with rfl|rfl|rfl
    · exact ea
    · exact eb
    · exact ec
  exact ha 3 p (by decide) hinj hadj

private theorem pathPair {A : Adj X} (sym : Sym A) {x y : V X} (ne : x ≠ y)
    (hp : PathOn A [x,y]) : A x y := by
  obtain ⟨p,pm,hfollow⟩ := hp
  have hl := pm.length_eq
  rcases p with _|⟨u,_|⟨v,_|⟨w,p⟩⟩⟩ <;> simp at hl
  have hx : x = u ∨ x = v := by simpa using pm.mem_iff.mpr (by simp : x ∈ [x,y])
  have hy : y = u ∨ y = v := by simpa using pm.mem_iff.mpr (by simp : y ∈ [x,y])
  have hact : A u v := hfollow.1
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (ne rfl).elim
  · exact hact
  · exact sym _ _ hact
  · exact (ne rfl).elim

private theorem adjacentToCore {A : Adj X} (sym : Sym A) (x : X)
    (h : PathOn A [q0,q1,leaf x]) : A (leaf x) q0 ∨ A (leaf x) q1 := by
  obtain ⟨p,pm,hp⟩ := h
  have hl := pm.length_eq
  rcases p with _|⟨u,_|⟨v,_|⟨w,_|⟨z,p⟩⟩⟩⟩ <;> simp at hl
  have hArray : [q0,q1,leaf x].Nodup := by
    simp [q0,q1,q,leaf]
  have hnd := pm.nodup_iff.mpr hArray
  have huv : u ≠ v := (List.nodup_cons.mp hnd).1 ∘ (fun h => by simp [h])
  have hvw : v ≠ w := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 ∘ (fun h => by simp [h])
  have hcore (z : V X) (hz : z ∈ [u,v,w]) (ne : z ≠ leaf x) :
      z = q0 ∨ z = q1 := by
    have hm : z = q0 ∨ z = q1 ∨ z = leaf x := by simpa using pm.mem_iff.mp hz
    rcases hm with hh | hh | hh
    · exact Or.inl hh
    · exact Or.inr hh
    · exact (ne hh).elim
  have hleaf : leaf x = u ∨ leaf x = v ∨ leaf x = w := by simpa using pm.mem_iff.mpr (by simp)
  rcases hleaf with hu | hv | hw
  · have hne : v ≠ leaf x := by simpa [hu] using Ne.symm huv
    have he : A (leaf x) v := hu.symm ▸ hp.1
    rcases hcore v (by simp) hne with e | e
    · exact Or.inl (e ▸ he)
    · exact Or.inr (e ▸ he)
  · have hne : u ≠ leaf x := by simpa [hv] using huv
    have he : A (leaf x) u := hv.symm ▸ sym _ _ hp.1
    rcases hcore u (by simp) hne with e | e
    · exact Or.inl (e ▸ he)
    · exact Or.inr (e ▸ he)
  · have hne : v ≠ leaf x := by simpa [hw] using hvw
    have he : A (leaf x) v := hw.symm ▸ sym _ _ hp.2.1
    rcases hcore v (by simp) hne with e | e
    · exact Or.inl (e ▸ he)
    · exact Or.inr (e ▸ he)

private theorem onlyOneCore {A : Adj X} (ha : NoCycle A) (sym : Sym A)
    (he : A q0 q1) (x : X) (a : A (leaf x) q0) (b : A (leaf x) q1) : False :=
  triangleForbidden A ha qneq (leafneq false x) (leafneq true x) he (sym _ _ b) a

private theorem noStarPath {A : Adj X} {r a b c : V X}
    (ra : r ≠ a) (rb : r ≠ b) (rc : r ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (only : ∀ u v, u ∈ [r,a,b,c] → v ∈ [r,a,b,c] → A u v → u = r ∨ v = r)
    (h : PathOn A [r,a,b,c]) : False := by
  obtain ⟨p,pm,hp⟩ := h
  have hl := pm.length_eq
  rcases p with _|⟨i,_|⟨j,_|⟨k,_|⟨l,_|⟨m,p⟩⟩⟩⟩⟩ <;> simp at hl
  have hi := pm.mem_iff.mp (by simp : i ∈ [i,j,k,l])
  have hj := pm.mem_iff.mp (by simp : j ∈ [i,j,k,l])
  have hk := pm.mem_iff.mp (by simp : k ∈ [i,j,k,l])
  have hh := pm.mem_iff.mp (by simp : l ∈ [i,j,k,l])
  have nd0 : [r,a,b,c].Nodup := by simp [ra,rb,rc,ab,ac,bc]
  have nd := pm.nodup_iff.mpr nd0
  have nij : i ≠ j := (List.nodup_cons.mp nd).1 ∘ (fun h => by simp [h])
  have nik : i ≠ k := (List.nodup_cons.mp nd).1 ∘ (fun h => by simp [h])
  have nil : i ≠ l := (List.nodup_cons.mp nd).1 ∘ (fun h => by simp [h])
  have njk : j ≠ k := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 ∘ (fun h => by simp [h])
  have njl : j ≠ l := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 ∘ (fun h => by simp [h])
  rcases only i j hi hj hp.1 with hi'|hj'
  · rcases only j k hj hk hp.2.1 with hj'|hk'
    · exact nij (hi'.trans hj'.symm)
    · exact nik (hi'.trans hk'.symm)
  · rcases only k l hk hh hp.2.2.1 with hk'|hl'
    · exact njk (hj'.trans hk'.symm)
    · exact njl (hj'.trans hl'.symm)


private theorem collision (A : Adj X) (hTree : Tree A)
    {r s a b : V X}
    (rs : r ≠ s) (ra : r ≠ a) (rb : r ≠ b) (sa : s ≠ a) (sb : s ≠ b) (ab : a ≠ b)
    (ers : A r s) (era : A r a) (erb : A r b)
    (hPath : PathOn A [r,s,a,b]) : False := by
  obtain ⟨sym,loop,acyc,_⟩ := hTree
  have esa : ¬ A s a := fun h => triangleForbidden A acyc rs ra sa ers h (sym _ _ era)
  have esb : ¬ A s b := fun h => triangleForbidden A acyc rs rb sb ers h (sym _ _ erb)
  have eab : ¬ A a b := fun h => triangleForbidden A acyc ra rb ab era h (sym _ _ erb)
  refine noStarPath rs ra rb sa sb ab (fun u v hu hv hadj => ?_) hPath
  have hu' : u = r ∨ u = s ∨ u = a ∨ u = b := by simpa using hu
  have hv' : v = r ∨ v = s ∨ v = a ∨ v = b := by simpa using hv
  rcases hu' with rfl|rfl|rfl|rfl <;> rcases hv' with rfl|rfl|rfl|rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact (loop _ hadj).elim |
      exact (esa hadj).elim | exact (esb hadj).elim | exact (eab hadj).elim |
      exact (esa (sym _ _ hadj)).elim | exact (esb (sym _ _ hadj)).elim |
      exact (eab (sym _ _ hadj)).elim

private theorem pathPerm {A : Adj X} {p r : List (V X)} (hp : PathOn A p) (h : p.Perm r) :
    PathOn A r := by
  obtain ⟨l,hm,hl⟩ := hp
  exact ⟨l,hm.trans h,hl⟩

theorem necessity {E : X → X → Prop} (simple : ∀ x, ¬ E x x) {A : Adj X}
    (hTree : Tree A) (hRep : Represents A E) : Bipartite E := by
  classical
  have sym := hTree.1
  have he := pathPair sym qneq hRep.1
  let c (x : X) : Bool := if A (leaf x) q0 then false else true
  have ha (x : X) : A (q (c x)) (leaf x) := by
    unfold c
    split <;> rename_i hx
    · exact sym _ _ hx
    · rcases adjacentToCore sym x (hRep.2.1 x) with h|h
      · exact (hx h).elim
      · exact sym _ _ h
  refine ⟨c, fun x y ex eq => ?_⟩
  have hx : x ≠ y := fun h => simple x (h.symm ▸ ex)
  have hxy : leaf x ≠ leaf y := by
    simpa [leaf] using hx
  have e₁ := ha x
  have e₂ := ha y
  rw [← eq] at e₂
  have hp := hRep.2.2 x y ex
  cases h : c x with
  | false =>
    rw [h] at e₁ e₂
    exact collision A hTree qneq (leafneq false x) (leafneq false y)
      (leafneq true x) (leafneq true y) hxy he e₁ e₂ hp
  | true =>
    rw [h] at e₁ e₂
    have hm : ([q0,q1,leaf x,leaf y] : List (V X)).Perm [q1,q0,leaf x,leaf y] :=
      List.Perm.swap _ _ _
    exact collision A hTree (Ne.symm qneq) (leafneq true x) (leafneq true y)
      (leafneq false x) (leafneq false y) hxy (sym _ _ he) e₁ e₂ (pathPerm hp hm)

def colored (c : X → Bool) : Adj X
  | .inl b, .inl d => b ≠ d
  | .inl b, .inr x | .inr x, .inl b => b = c x
  | .inr _, .inr _ => False

theorem coloredSym (c : X → Bool) : Sym (colored c) := by
  intro u v h
  cases u <;> cases v
  · exact Ne.symm h
  · exact h
  · exact h
  · exact h

private theorem uniquelyNeighbor (c : X → Bool) (x : X) (v : V X)
    (h : colored c (leaf x) v) : v = q (c x) := by
  cases v with
  | inl b => exact congrArg q h
  | inr y => exact h.elim

theorem coloredNoCycle (c : X → Bool) : NoCycle (colored c) := by
  intro n p hn hi he
  have cores (i : Fin n) : p i = q0 ∨ p i = q1 := by
    cases hc : p i with
    | inl b =>
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    | inr x =>
      have e₁ := he (prev i)
      rw [nextPrev i, hc] at e₁
      have e₂ := he i
      rw [hc] at e₂
      have u := uniquelyNeighbor c x (p (prev i)) (coloredSym c _ _ e₁)
      have v := uniquelyNeighbor c x (p (next i)) e₂
      exact (prevNextDistinct hn i (hi _ _ (u.trans v.symm))).elim
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have ij : p i ≠ p j := fun h => (by decide : 0 ≠ 1) (congrArg Fin.val (hi i j h))
  have ik : p i ≠ p k := fun h => (by decide : 0 ≠ 2) (congrArg Fin.val (hi i k h))
  have jk : p j ≠ p k := fun h => (by decide : 1 ≠ 2) (congrArg Fin.val (hi j k h))
  rcases cores i with h₁|h₁ <;> rcases cores j with h₂|h₂ <;> rcases cores k with h₃|h₃ <;>
    first | exact ij (h₁.trans h₂.symm) | exact ik (h₁.trans h₃.symm) | exact jk (h₂.trans h₃.symm)

private theorem reachSym {A : Adj X} (h : Sym A) {u v : V X} (p : Reach A u v) :
    Reach A v u := by
  induction p with
  | refl _ => exact Reach.refl _
  | step k => exact Reach.step (h _ _ k)
  | trans _ _ p q => exact Reach.trans q p

theorem coloredTree (c : X → Bool) : Tree (colored c) := by
  refine ⟨coloredSym c, ?_, coloredNoCycle c, ?_⟩
  · intro u
    cases u
    · exact fun h => h rfl
    · exact id
  · have toRoot (u : V X) : Reach (colored c) u q0 := by
      cases u with
      | inl b =>
        cases b
        · exact Reach.refl q0
        · exact Reach.step (by decide : true ≠ false)
      | inr x =>
        have hc : colored c (leaf x) (q (c x)) := rfl
        have p := Reach.step hc
        cases h : c x
        · rw [h] at p
          exact p
        · rw [h] at p
          exact Reach.trans p (Reach.step (show colored c (q1 : V X) q0 from by
            change true ≠ false
            decide))
    exact fun u v => .trans (toRoot u) (reachSym (coloredSym c) (toRoot v))

private theorem listMoveFront {α : Type} (a b c : α) :
    ([c,a,b] : List α).Perm [a,b,c] := by
  exact (List.perm_middle (l₁ := [a,b]) (l₂ := [])).symm

private theorem listMoveEndpoints {α : Type} (a b x y : α) :
    ([x,a,b,y] : List α).Perm [a,b,x,y] := by
  exact (List.perm_middle (l₁ := [a,b]) (l₂ := [y])).symm

theorem coloredRep {E : X → X → Prop} (c : X → Bool)
    (hc : ∀ x y, E x y → c x ≠ c y) : Represents (colored c) E := by
  have he : colored c (q0 : V X) q1 := by
    change false ≠ true
    decide
  refine ⟨⟨[q0,q1],List.Perm.refl _,⟨he, trivial⟩⟩, ?_, ?_⟩
  · intro x
    cases hx : c x
    · refine ⟨[leaf x,q0,q1],listMoveFront _ _ _, ⟨?_,he,trivial⟩⟩
      change false = c x
      exact hx.symm
    · refine ⟨[q0,q1,leaf x],List.Perm.refl _, ⟨he,?_,trivial⟩⟩
      change true = c x
      exact hx.symm
  · intro x y h
    have hd := hc x y h
    cases hx : c x <;> cases hy : c y
    · exact (hd (hx.trans hy.symm)).elim
    · refine ⟨[leaf x,q0,q1,leaf y],listMoveEndpoints _ _ _ _, ⟨?_,he,?_,trivial⟩⟩
      · exact hx.symm
      · exact hy.symm
    · have hp : PathOn (colored c) [q0,q1,leaf y,leaf x] :=
        ⟨[leaf y,q0,q1,leaf x],listMoveEndpoints _ _ _ _,⟨hy.symm,he,hx.symm,trivial⟩⟩
      exact pathPerm hp ((List.Perm.swap _ _ _).cons q1 |>.cons q0)
    · exact (hd (hx.trans hy.symm)).elim

/-- The construction has a common vertex-set path representation by a tree
exactly for bipartite source graphs. -/
theorem representedIffBipartite (E : X → X → Prop) (simple : ∀ x, ¬ E x x) :
    (∃ A : Adj X, Tree A ∧ Represents A E) ↔ Bipartite E := by
  constructor
  · rintro ⟨A,ht,hr⟩
    exact necessity simple ht hr
  · rintro ⟨c,hc⟩
    exact ⟨colored c,coloredTree c,coloredRep c hc⟩

#print axioms representedIffBipartite


/-- A family member is the core, the core with one vertex, or the core with
the endpoints of a source edge. -/
inductive Member (E : X → X → Prop) : List (V X) → Prop
  | core : Member E [q0,q1]
  | singleton (x : X) : Member E [q0,q1,leaf x]
  | pair (x y : X) : E x y → Member E [q0,q1,leaf x,leaf y]

theorem representsAllMembers (A : Adj X) (E : X → X → Prop) :
    Represents A E ↔ ∀ v, Member E v → PathOn A v := by
  constructor
  · intro hr v hm
    cases hm with
    | core => exact hr.1
    | singleton x => exact hr.2.1 x
    | pair x y h => exact hr.2.2 x y h
  · intro h
    exact ⟨h _ (.core),fun x => h _ (.singleton x),fun x y e => h _ (.pair x y e)⟩

private theorem allHaveCore {E : X → X → Prop} {l : List (V X)} (h : Member E l) :
    (q0 : V X) ∈ l ∧ (q1 : V X) ∈ l := by
  cases h <;> simp

def intersects (u v : List (V X)) : Prop := ∃ j, j ∈ u ∧ j ∈ v

def Helly (E : X → X → Prop) : Prop :=
  ∀ F : List (V X) → Prop, (∀ s, F s → Member E s) →
    (∀ s t, F s → F t → intersects s t) → ∃ j, ∀ s, F s → j ∈ s

theorem helly (E : X → X → Prop) : Helly E :=
  fun _ h _ => ⟨q0,fun x hx => (allHaveCore (h x hx)).1⟩

private def neighbor {n : Nat} (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val + 1 = n ∧ j.val = 0) ∨ (j.val + 1 = n ∧ i.val = 0)

/-- Every cycle of length at least four in the intersection graph has a chord. -/
def Chordal (E : X → X → Prop) : Prop :=
  ∀ (n : Nat) (p : Fin n → List (V X)), 4 ≤ n →
    (∀ i, Member E (p i)) → (∀ i j, p i = p j → i = j) →
    (∀ i j, neighbor i j → intersects (p i) (p j)) →
    ∃ i j, i ≠ j ∧ ¬ neighbor i j ∧ intersects (p i) (p j)

theorem chordal (E : X → X → Prop) : Chordal E := by
  intro n p hn hp _ _
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨2,by omega⟩
  refine ⟨i,j,?_,?_,q0,(allHaveCore (hp i)).1,(allHaveCore (hp j)).1⟩
  · intro h
    exact (by decide : 0 ≠ 2) (congrArg Fin.val h)
  · simp [neighbor,i,j]; omega

/-- The intersection with every other member occupies a consecutive block
in some vertex order of this member. -/
def LocalIntervals (E : X → X → Prop) : Prop :=
  ∀ s, Member E s → ∃ p, p.Perm s ∧ ∀ t, Member E t →
    ∃ (before block after : List (V X)), p = before ++ block ++ after ∧
      ∀ j, j ∈ block ↔ j ∈ s ∧ j ∈ t

private theorem trimLeft {α : Type} (l : List α) (keep : α → Bool) (h : l.length ≤ 1) :
    l.filter (fun x => ! keep x) ++ l.filter keep = l := by
  rcases l with _|⟨a,_|⟨b,l⟩⟩
  · rfl
  · cases ha : keep a <;> simp [ha]
  · simp at h

private theorem trimRight {α : Type} (l : List α) (keep : α → Bool) (h : l.length ≤ 1) :
    l.filter keep ++ l.filter (fun x => ! keep x) = l := by
  rcases l with _|⟨a,_|⟨b,l⟩⟩
  · rfl
  · cases ha : keep a <;> simp [ha]
  · simp at h

private theorem layout {E : X → X → Prop} {s : List (V X)} (hs : Member E s) :
    ∃ l r, l.length ≤ 1 ∧ r.length ≤ 1 ∧ (l ++ [q0,q1] ++ r).Perm s := by
  cases hs with
  | core => exact ⟨[],[],by simp,by simp,List.Perm.refl _⟩
  | singleton x => exact ⟨[leaf x],[],by simp,by simp,listMoveFront _ _ _⟩
  | pair x y _ => exact ⟨[leaf x],[leaf y],by simp,by simp,listMoveEndpoints _ _ _ _⟩

theorem localIntervals (E : X → X → Prop) : LocalIntervals E := by
  intro s hs
  obtain ⟨l,r,hl,hr,hp⟩ := layout hs
  let p := l ++ [q0,q1] ++ r
  refine ⟨p,hp,fun t ht => ?_⟩
  classical
  let keep (j : V X) : Bool := decide (j ∈ t)
  have mid : ([q0,q1] : List (V X)).filter keep = [q0,q1] := by
    apply List.filter_eq_self.mpr
    intro j h
    have hj : j = q0 ∨ j = q1 := by simpa using h
    rcases hj with rfl|rfl
    · exact decide_eq_true (allHaveCore ht).1
    · exact decide_eq_true (allHaveCore ht).2
  refine ⟨l.filter (fun x => !keep x), p.filter keep, r.filter (fun x => !keep x), ?_, ?_⟩
  · dsimp only [p]
    simp only [List.filter_append, mid]
    calc
      l ++ [q0,q1] ++ r =
          (l.filter (fun x => !keep x) ++ l.filter keep) ++ [q0,q1] ++
            (r.filter keep ++ r.filter (fun x => !keep x)) := by
        rw [trimLeft l keep hl, trimRight r keep hr]
      _ = _ := by simp only [List.append_assoc]
  · intro j
    simp only [List.mem_filter, keep, decide_eq_true_eq]
    rw [show j ∈ p ↔ j ∈ s from hp.mem_iff]

/-- A nonbipartite source graph gives a counterexample, while the exact
criterion for this entire family is `representedIffBipartite`. -/
theorem nonbipartiteObstruction (E : X → X → Prop) (simple : ∀ x, ¬ E x x)
    (noColor : ¬ Bipartite E) :
    Helly E ∧ Chordal E ∧ LocalIntervals E ∧ ¬ ∃ A : Adj X, Tree A ∧ Represents A E :=
  ⟨helly E,chordal E,localIntervals E,fun h => noColor ((representedIffBipartite E simple).mp h)⟩

#print axioms nonbipartiteObstruction

/-- For distinct input vertices, the path predicate is exactly the ordinary
vertex-set path predicate, not a check against one prescribed order. -/
theorem pathOnIffExact (A : Adj X) {vs : List (V X)} (nd : vs.Nodup) :
    PathOn A vs ↔ ∃ l, l.Nodup ∧ (∀ v, v ∈ l ↔ v ∈ vs) ∧ Follows A l := by
  constructor
  · rintro ⟨l, hp, hf⟩
    exact ⟨l, hp.nodup_iff.mpr nd, fun _ => hp.mem_iff, hf⟩
  · rintro ⟨l, hn, hm, hf⟩
    exact ⟨l, (List.perm_ext_iff_of_nodup hn nd).mpr hm, hf⟩

/-- A triangle with any number of additional isolated points gives
counterexamples of unbounded finite size. -/
def triangleWithIsolates (n : Nat) (x y : Fin n) : Prop :=
  x.val < 3 ∧ y.val < 3 ∧ x ≠ y

theorem arbitrarilyLarge (n : Nat) (hn : 3 ≤ n) :
    Helly (triangleWithIsolates n) ∧ Chordal (triangleWithIsolates n) ∧
      LocalIntervals (triangleWithIsolates n) ∧
      ¬ ∃ A : Adj (Fin n), Tree A ∧ Represents A (triangleWithIsolates n) := by
  apply nonbipartiteObstruction
  · intro x ex
    exact ex.2.2 rfl
  · rintro ⟨c,hc⟩
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    let k : Fin n := ⟨2, by omega⟩
    have ij : c i ≠ c j := hc i j ⟨by simp [i], by simp [j],
      fun h => (by decide : 0 ≠ 1) (congrArg Fin.val h)⟩
    have ik : c i ≠ c k := hc i k ⟨by simp [i], by simp [k],
      fun h => (by decide : 0 ≠ 2) (congrArg Fin.val h)⟩
    have jk : c j ≠ c k := hc j k ⟨by simp [j], by simp [k],
      fun h => (by decide : 1 ≠ 2) (congrArg Fin.val h)⟩
    cases hi : c i <;> cases hj : c j <;> cases hk : c k <;>
      first | exact ij (hi.trans hj.symm) | exact ik (hi.trans hk.symm) |
        exact jk (hj.trans hk.symm)

#print axioms arbitrarilyLarge

end TreePathHypergraphs.Attachment
