import Std

/-! The second, independent seven-point counterexample. -/
namespace TreePathHypergraphs.SevenPoint
abbrev Vertex := Fin 7
abbrev Hyperedge := Fin 6
abbrev Adj := Vertex → Vertex → Bool

-- Hyperedges S,T,A,B,C,D on vertices 1,2,3,a,b,c,d.
def points (e : Hyperedge) : List Vertex :=
  match e.val with
  | 0 => [0,1,2,3,4]
  | 1 => [0,1,2,5,6]
  | 2 => [0,3]
  | 3 => [1,4]
  | 4 => [0,5]
  | _ => [2,6]

def belongs (e : Hyperedge) (v : Vertex) : Bool := (points e).contains v
def meet (e f : Hyperedge) : Bool := (points e).any (belongs f)

def Helly : Prop :=
  ∀ F : Hyperedge → Prop, (∀ e f, F e → F f → meet e f = true) →
    ∃ v, ∀ e, F e → belongs e v = true

private theorem shareB :
    ∀ e : Hyperedge, meet 3 e = true → belongs e 1 = true := by decide +kernel
private theorem shareD :
    ∀ e : Hyperedge, meet 5 e = true → belongs e 2 = true := by decide +kernel
private theorem shareOther :
    ∀ e : Hyperedge, e ≠ 3 → e ≠ 5 → belongs e 0 = true := by decide +kernel

theorem helly : Helly := by
  intro F h
  classical
  by_cases hb : F 3
  · exact ⟨1, fun e he => shareB e (h 3 e hb he)⟩
  by_cases hd : F 5
  · exact ⟨2, fun e he => shareD e (h 5 e hd he)⟩
  exact ⟨0, fun e he => shareOther e (fun h => hb (h ▸ he)) (fun h => hd (h ▸ he))⟩

def neighbor {n : Nat} (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val + 1 = n ∧ j.val = 0) ∨ (j.val + 1 = n ∧ i.val = 0)

def Chordal : Prop :=
  ∀ (n : Nat) (p : Fin n → Hyperedge), 4 ≤ n →
    (∀ i j, p i = p j → i = j) →
    (∀ i j, neighbor i j → meet (p i) (p j) = true) →
    ∃ i j, i ≠ j ∧ ¬ neighbor i j ∧ meet (p i) (p j) = true

private theorem uni (e f : Hyperedge) :
    (e = 0 ∨ e = 1) → meet e f = true := by
  revert e f
  decide +kernel

private theorem noSparsePath :
    ∀ a b c : Hyperedge, (a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ meet a b = true ∧ meet b c = true) → False := by
  decide +kernel

private theorem nonNeighbor {n : Nat} (hn : 4 ≤ n) (i : Fin n) :
    ∃ j : Fin n, i ≠ j ∧ ¬ neighbor i j := by
  have hi := i.isLt
  by_cases h : i.val + 2 < n
  · refine ⟨⟨i.val + 2, h⟩, ?_, ?_⟩
    · intro he
      have hv := congrArg Fin.val he
      simp at hv
    · simp only [neighbor]
      omega
  · let j : Fin n := ⟨i.val + 2 - n, by omega⟩
    refine ⟨j, ?_, ?_⟩
    · intro he
      have hv := congrArg Fin.val he
      change i.val = i.val + 2 - n at hv
      omega
    · simp only [neighbor, j]
      omega

theorem chordal : Chordal := by
  classical
  intro n p hn hin hne
  by_cases h : ∃ i, p i = 0 ∨ p i = 1
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hd, hj⟩ := nonNeighbor hn i
    exact ⟨i,j,hd,hj,uni _ _ hi⟩
  · let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    let c : Fin n := ⟨2,by omega⟩
    have h0 (i : Fin n) : p i ≠ 0 := fun hi => h ⟨i, Or.inl hi⟩
    have h1 (i : Fin n) : p i ≠ 1 := fun hi => h ⟨i, Or.inr hi⟩
    have hab : p a ≠ p b := fun he => (by decide : 0 ≠ 1) (congrArg Fin.val (hin a b he))
    have hac : p a ≠ p c := fun he => (by decide : 0 ≠ 2) (congrArg Fin.val (hin a c he))
    have hbc : p b ≠ p c := fun he => (by decide : 1 ≠ 2) (congrArg Fin.val (hin b c he))
    exact (noSparsePath _ _ _ ⟨h0 a, h1 a, h0 b, h1 b, h0 c, h1 c,
      hab, hac, hbc, hne a b (.inl rfl), hne b c (.inl rfl)⟩).elim

def intervalOrder (e : Hyperedge) : List Vertex :=
  if e = 0 then [3,0,2,1,4] else if e = 1 then [5,0,1,2,6] else points e

def interval (q : Vertex → Bool) (p : List Vertex) : Prop :=
  ∀ a b c : Vertex, (a ∈ p ∧ b ∈ p ∧ c ∈ p ∧
    p.idxOf a ≤ p.idxOf b ∧ p.idxOf b ≤ p.idxOf c ∧ q a = true ∧ q c = true) → q b = true
instance (q : Vertex → Bool) (p : List Vertex) : Decidable (interval q p) := by
  unfold interval
  infer_instance

def LocalIntervals : Prop :=
  ∀ e, ∃ p : List Vertex, p.Nodup ∧ (∀ v, belongs e v = true ↔ v ∈ p) ∧
    ∀ f, interval (fun v => belongs e v && belongs f v) p

private theorem orderNodup : ∀ e : Hyperedge, (intervalOrder e).Nodup := by decide +kernel
private theorem orderExact : ∀ (e : Hyperedge) (v : Vertex),
    belongs e v = true ↔ v ∈ intervalOrder e := by decide +kernel
private theorem hasInterval : ∀ (e f : Hyperedge),
    interval (fun v => belongs e v && belongs f v) (intervalOrder e) := by decide +kernel

theorem localIntervals : LocalIntervals :=
  fun e => ⟨intervalOrder e, orderNodup e, orderExact e, hasInterval e⟩

abbrev UndirectedEdges := List (Vertex × Vertex)

def edges : List Vertex → UndirectedEdges
  | a :: (b :: tl) => (a,b) :: edges (b::tl)
  | _ => []

def follows (a : Adj) (p : List Vertex) : Bool :=
  (edges p).all (fun (x,y) => a x y)

def circle (a : Adj) (p : List Vertex) : Bool :=
  match p with
  | [] => false
  | x :: xs => decide (3 ≤ (x::xs).length) && decide ((x::xs).Nodup) &&
    follows a ((x::xs) ++ [x])

def Acyclic (a : Adj) : Prop := ∀ p, circle a p = false

def Symmetric (a : Adj) : Prop := ∀ x y, a x y = a y x

def PathOn (a : Adj) (e : Hyperedge) : Prop :=
  ∃ p : List Vertex, p.Nodup ∧ (∀ v, belongs e v = true ↔ v ∈ p) ∧ follows a p = true

def supportGraph (s : UndirectedEdges) (v w : Vertex) : Bool :=
  s.contains (v,w) || s.contains (w,v)

def fitting (o : List (Fin 5)) : Prop := o.length = 5 ∧ o.Nodup
instance (o : List (Fin 5)) : Decidable (fitting o) := by unfold fitting; infer_instance

def sPoint (i : Fin 5) : Vertex := ⟨i.val, by omega⟩
def tPoint (i : Fin 5) : Vertex := if i.val < 3 then ⟨i.val, by omega⟩ else ⟨i.val + 2, by omega⟩

def sFoot : UndirectedEdges := [(0,3),(1,4)]
def tFoot : UndirectedEdges := [(0,5),(2,6)]

def orders : List (List (Fin 5)) := [
  [0, 1, 2, 3, 4],
  [0, 1, 2, 4, 3],
  [0, 1, 3, 2, 4],
  [0, 1, 3, 4, 2],
  [0, 1, 4, 2, 3],
  [0, 1, 4, 3, 2],
  [0, 2, 1, 3, 4],
  [0, 2, 1, 4, 3],
  [0, 2, 3, 1, 4],
  [0, 2, 3, 4, 1],
  [0, 2, 4, 1, 3],
  [0, 2, 4, 3, 1],
  [0, 3, 1, 2, 4],
  [0, 3, 1, 4, 2],
  [0, 3, 2, 1, 4],
  [0, 3, 2, 4, 1],
  [0, 3, 4, 1, 2],
  [0, 3, 4, 2, 1],
  [0, 4, 1, 2, 3],
  [0, 4, 1, 3, 2],
  [0, 4, 2, 1, 3],
  [0, 4, 2, 3, 1],
  [0, 4, 3, 1, 2],
  [0, 4, 3, 2, 1],
  [1, 0, 2, 3, 4],
  [1, 0, 2, 4, 3],
  [1, 0, 3, 2, 4],
  [1, 0, 3, 4, 2],
  [1, 0, 4, 2, 3],
  [1, 0, 4, 3, 2],
  [1, 2, 0, 3, 4],
  [1, 2, 0, 4, 3],
  [1, 2, 3, 0, 4],
  [1, 2, 3, 4, 0],
  [1, 2, 4, 0, 3],
  [1, 2, 4, 3, 0],
  [1, 3, 0, 2, 4],
  [1, 3, 0, 4, 2],
  [1, 3, 2, 0, 4],
  [1, 3, 2, 4, 0],
  [1, 3, 4, 0, 2],
  [1, 3, 4, 2, 0],
  [1, 4, 0, 2, 3],
  [1, 4, 0, 3, 2],
  [1, 4, 2, 0, 3],
  [1, 4, 2, 3, 0],
  [1, 4, 3, 0, 2],
  [1, 4, 3, 2, 0],
  [2, 0, 1, 3, 4],
  [2, 0, 1, 4, 3],
  [2, 0, 3, 1, 4],
  [2, 0, 3, 4, 1],
  [2, 0, 4, 1, 3],
  [2, 0, 4, 3, 1],
  [2, 1, 0, 3, 4],
  [2, 1, 0, 4, 3],
  [2, 1, 3, 0, 4],
  [2, 1, 3, 4, 0],
  [2, 1, 4, 0, 3],
  [2, 1, 4, 3, 0],
  [2, 3, 0, 1, 4],
  [2, 3, 0, 4, 1],
  [2, 3, 1, 0, 4],
  [2, 3, 1, 4, 0],
  [2, 3, 4, 0, 1],
  [2, 3, 4, 1, 0],
  [2, 4, 0, 1, 3],
  [2, 4, 0, 3, 1],
  [2, 4, 1, 0, 3],
  [2, 4, 1, 3, 0],
  [2, 4, 3, 0, 1],
  [2, 4, 3, 1, 0],
  [3, 0, 1, 2, 4],
  [3, 0, 1, 4, 2],
  [3, 0, 2, 1, 4],
  [3, 0, 2, 4, 1],
  [3, 0, 4, 1, 2],
  [3, 0, 4, 2, 1],
  [3, 1, 0, 2, 4],
  [3, 1, 0, 4, 2],
  [3, 1, 2, 0, 4],
  [3, 1, 2, 4, 0],
  [3, 1, 4, 0, 2],
  [3, 1, 4, 2, 0],
  [3, 2, 0, 1, 4],
  [3, 2, 0, 4, 1],
  [3, 2, 1, 0, 4],
  [3, 2, 1, 4, 0],
  [3, 2, 4, 0, 1],
  [3, 2, 4, 1, 0],
  [3, 4, 0, 1, 2],
  [3, 4, 0, 2, 1],
  [3, 4, 1, 0, 2],
  [3, 4, 1, 2, 0],
  [3, 4, 2, 0, 1],
  [3, 4, 2, 1, 0],
  [4, 0, 1, 2, 3],
  [4, 0, 1, 3, 2],
  [4, 0, 2, 1, 3],
  [4, 0, 2, 3, 1],
  [4, 0, 3, 1, 2],
  [4, 0, 3, 2, 1],
  [4, 1, 0, 2, 3],
  [4, 1, 0, 3, 2],
  [4, 1, 2, 0, 3],
  [4, 1, 2, 3, 0],
  [4, 1, 3, 0, 2],
  [4, 1, 3, 2, 0],
  [4, 2, 0, 1, 3],
  [4, 2, 0, 3, 1],
  [4, 2, 1, 0, 3],
  [4, 2, 1, 3, 0],
  [4, 2, 3, 0, 1],
  [4, 2, 3, 1, 0],
  [4, 3, 0, 1, 2],
  [4, 3, 0, 2, 1],
  [4, 3, 1, 0, 2],
  [4, 3, 1, 2, 0],
  [4, 3, 2, 0, 1],
  [4, 3, 2, 1, 0]
]

def sWitnesses : List (List Vertex) := [
  [0, 1, 4, 3],
  [0, 3, 1, 4],
  [0, 2, 3],
  [1, 2, 4],
  [0, 1, 4, 2, 3],
  [0, 2, 1, 4, 3],
  [0, 2, 4, 1, 3],
  [0, 3, 2, 1, 4]
]

def tWitnesses : List (List Vertex) := [
  [0, 2, 6, 5],
  [0, 5, 2, 6],
  [0, 1, 5],
  [1, 2, 6],
  [0, 1, 2, 6, 5],
  [0, 1, 6, 2, 5],
  [0, 2, 6, 1, 5],
  [0, 5, 1, 2, 6]
]

def jointWitnesses : List (List Vertex) := [
  [1, 2, 4],
  [1, 2, 6],
  [1, 4, 2, 6],
  [0, 1, 2, 3],
  [0, 2, 1, 5],
  [0, 1, 4, 3],
  [0, 1, 3],
  [0, 1, 4],
  [0, 2, 6],
  [0, 4, 1, 5],
  [0, 1, 5],
  [0, 2, 6, 5],
  [0, 2, 5],
  [0, 3, 1, 5],
  [0, 3, 2, 5],
  [0, 3, 2, 6],
  [0, 3, 4, 1, 5],
  [0, 3, 2, 6, 5],
  [0, 2, 3],
  [0, 1, 2],
  [0, 3, 2, 1, 5],
  [0, 1, 6, 2, 3],
  [0, 2, 6, 1, 3],
  [0, 1, 4, 2, 5],
  [0, 2, 4, 1, 5],
  [0, 4, 1, 2, 6],
  [0, 2, 6, 1, 4, 3],
  [0, 3, 4, 1, 2, 6],
  [0, 1, 4, 2, 6, 5],
  [0, 4, 1, 2, 6, 5],
  [0, 3, 4, 1, 2, 6, 5]
]


private theorem fitsListed : ∀ a b c d e : Fin 5, fitting [a,b,c,d,e] →
    [a,b,c,d,e] ∈ orders := by
  decide +kernel

private theorem listedOfFitting (o : List (Fin 5)) (h : fitting o) : o ∈ orders := by
  rcases o with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,o⟩⟩⟩⟩⟩⟩ <;> simp [fitting] at h
  exact fitsListed a b c d e ⟨rfl, by simpa using h⟩

def sEdges (o : List (Fin 5)) : UndirectedEdges := edges (o.map sPoint)
def tEdges (o : List (Fin 5)) : UndirectedEdges := edges (o.map tPoint)
def sOK (o : List (Fin 5)) : Bool :=
  sFoot.all (fun (x,y) => supportGraph (sEdges o) x y)
def tOK (o : List (Fin 5)) : Bool :=
  tFoot.all (fun (x,y) => supportGraph (tEdges o) x y)
def sOrders : List (List (Fin 5)) := orders.filter sOK
def tOrders : List (List (Fin 5)) := orders.filter tOK

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem sVerified : ∀ o ∈ orders, sOK o = true ∨ ∃ w ∈ sWitnesses,
    circle (supportGraph (sEdges o ++ sFoot)) w = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tVerified : ∀ o ∈ orders, tOK o = true ∨ ∃ w ∈ tWitnesses,
    circle (supportGraph (tEdges o ++ tFoot)) w = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bothVerified : ∀ o ∈ sOrders, ∀ v ∈ tOrders, ∃ w ∈ jointWitnesses,
    circle (supportGraph (sEdges o ++ tEdges v)) w = true := by
  decide +kernel

private theorem maskMono {a : Adj} (sym : Symmetric a) {E : UndirectedEdges}
    (he : ∀ uv ∈ E, a uv.1 uv.2 = true) :
    ∀ x y, supportGraph E x y = true → a x y = true := by
  intro x y h
  simp only [supportGraph, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact he (x,y) h
  · exact (sym x y).trans (he (y,x) h)

private theorem circleMono {a b : Adj} (h : ∀ x y, a x y = true → b x y = true) :
    ∀ p, circle a p = true → circle b p = true := by
  intro p hp
  cases p with
  | nil => exact hp
  | cons x p =>
    simp only [circle, follows, Bool.and_eq_true, List.all_eq_true] at hp ⊢
    exact ⟨hp.1, fun uv hu => h uv.1 uv.2 (hp.2 uv hu)⟩

private theorem hasConcreteOrder (a : Adj) (e : Hyperedge)
    (f : Fin 5 → Vertex) (inv : Vertex → Fin 5)
    (hpts : (points e).length = 5)
    (hright : ∀ v ∈ points e, f (inv v) = v)
    (h : PathOn a e) : ∃ o ∈ orders, follows a (o.map f) = true := by
  obtain ⟨p,hnd,hmem,hpath⟩ := h
  have hnd2 : ∀ f : Hyperedge, (points f).Nodup := by decide +kernel
  have pm : p.Perm (points e) :=
    (List.perm_ext_iff_of_nodup hnd (hnd2 e)).mpr fun v =>
      (hmem v).symm.trans List.contains_iff_mem
  let o := p.map inv
  have heq : o.map f = p := by
    unfold o
    rw [List.map_map]
    calc p.map (f ∘ inv) = p.map id := List.map_congr_left fun v hv => hright v (pm.mem_iff.mp hv)
      _ = p := List.map_id p
  have hnd' : o.Nodup := by
    have hh : (o.map f).Nodup := heq.symm ▸ hnd
    exact List.Pairwise.of_map f (fun _ _ hq eq => hq (congrArg f eq)) hh
  have ol : o.length = 5 := (List.length_map inv).trans (pm.length_eq.trans hpts)
  exact ⟨o,listedOfFitting o ⟨ol,hnd'⟩,heq.symm ▸ hpath⟩

private def sInv (v : Vertex) : Fin 5 := Fin.ofNat 5 v.val
private def tInv (v : Vertex) : Fin 5 := Fin.ofNat 5 (if v.val < 3 then v.val else v.val - 2)

private theorem sConcrete (a : Adj) (h : PathOn a 0) :
    ∃ o ∈ orders, follows a (o.map sPoint) = true :=
  hasConcreteOrder a 0 sPoint sInv rfl (by decide +kernel) h

private theorem tConcrete (a : Adj) (h : PathOn a 1) :
    ∃ o ∈ orders, follows a (o.map tPoint) = true :=
  hasConcreteOrder a 1 tPoint tInv rfl (by decide +kernel) h

private theorem forcedEdge (a : Adj) (sym : Symmetric a) (e : Hyperedge)
    (x y : Vertex) (ne : x ≠ y) (hw : points e = [x,y])
    (hp : PathOn a e) : a x y = true := by
  obtain ⟨p,hnd,hm,hfollow⟩ := hp
  have n' : [x,y].Nodup := by simp [ne]
  have pm : p.Perm [x,y] := (List.perm_ext_iff_of_nodup hnd n').mpr fun v => by
    have hit : belongs e v = true ↔ v ∈ points e := List.contains_iff_mem
    rw [← hw]
    exact (hm v).symm.trans hit
  have hl := pm.length_eq
  rcases p with _|⟨u,_|⟨v,_|⟨w,p⟩⟩⟩ <;> simp at hl
  have hx : x = u ∨ x = v := by
    simpa using pm.mem_iff.mpr (by simp : x ∈ [x,y])
  have hy : y = u ∨ y = v := by
    simpa using pm.mem_iff.mpr (by simp : y ∈ [x,y])
  have hact : a u v = true := by simpa [follows, edges] using hfollow
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (ne rfl).elim
  · exact hact
  · exact (sym _ _).trans hact
  · exact (ne rfl).elim

private theorem sForced (a : Adj) (sym : Symmetric a) (h : ∀ e, PathOn a e) :
    ∀ xy ∈ sFoot, a xy.1 xy.2 = true := by
  intro xy hx
  simp only [sFoot, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact forcedEdge a sym 2 0 3 (by decide) rfl (h 2)
  · exact forcedEdge a sym 3 1 4 (by decide) rfl (h 3)

private theorem tForced (a : Adj) (sym : Symmetric a) (h : ∀ e, PathOn a e) :
    ∀ xy ∈ tFoot, a xy.1 xy.2 = true := by
  intro xy hx
  simp only [tFoot, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact forcedEdge a sym 4 0 5 (by decide) rfl (h 4)
  · exact forcedEdge a sym 5 2 6 (by decide) rfl (h 5)

theorem noAcyclicSupport (a : Adj) (sym : Symmetric a) (acyc : Acyclic a) :
    ¬ ∀ e, PathOn a e := by
  intro paths
  obtain ⟨s,hs,hsfollow⟩ := sConcrete a (paths 0)
  obtain ⟨t,ht,htfollow⟩ := tConcrete a (paths 1)
  have se : ∀ xy ∈ sEdges s, a xy.1 xy.2 = true :=
    List.all_eq_true.mp hsfollow
  have te : ∀ xy ∈ tEdges t, a xy.1 xy.2 = true :=
    List.all_eq_true.mp htfollow
  have ss : sOK s = true := by
    rcases sVerified s hs with h | ⟨w,_,hw⟩
    · exact h
    have h : ∀ xy ∈ sEdges s ++ sFoot, a xy.1 xy.2 = true := by
      intro xy hm
      rcases List.mem_append.mp hm with hm | hm
      · exact se xy hm
      · exact sForced a sym paths xy hm
    have impossible := circleMono (maskMono sym h) w hw
    rw [acyc w] at impossible
    contradiction
  have tt : tOK t = true := by
    rcases tVerified t ht with h | ⟨w,_,hw⟩
    · exact h
    have h : ∀ xy ∈ tEdges t ++ tFoot, a xy.1 xy.2 = true := by
      intro xy hm
      rcases List.mem_append.mp hm with hm | hm
      · exact te xy hm
      · exact tForced a sym paths xy hm
    have impossible := circleMono (maskMono sym h) w hw
    rw [acyc w] at impossible
    contradiction
  obtain ⟨w,_,hw⟩ := bothVerified s (List.mem_filter.mpr ⟨hs,ss⟩)
    t (List.mem_filter.mpr ⟨ht,tt⟩)
  have h : ∀ xy ∈ sEdges s ++ tEdges t, a xy.1 xy.2 = true := by
    intro xy hm
    rcases List.mem_append.mp hm with hm | hm
    · exact se xy hm
    · exact te xy hm
  have impossible := circleMono (maskMono sym h) w hw
  rw [acyc w] at impossible
  contradiction

theorem sevenPointCounterexample :
    Helly ∧ Chordal ∧ LocalIntervals ∧
    ∀ a : Adj, Symmetric a → Acyclic a → ¬ ∀ e, PathOn a e :=
  ⟨helly, chordal, localIntervals, noAcyclicSupport⟩

#print axioms sevenPointCounterexample
end TreePathHypergraphs.SevenPoint
