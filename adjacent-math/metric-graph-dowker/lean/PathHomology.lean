import Chains

namespace VertexDowker
open Lean.Grind

variable {V W C : Type} [DecidableEq V] [DecidableEq W] [IntModule C]

def mapEdge (p : V → W) (e : Edge V C) : Edge W C := ⟨p e.src,p e.dst,e.coeff⟩
def mapChain (p : V → W) (z : Chain V C) : Chain W C := z.map (mapEdge p)

theorem sumBy_delta (L : List V) (hL : L.Nodup) (a : V) (ha : a ∈ L) (c : C) :
    sumBy (fun x => if x = a then c else 0) L = c := by
  induction L with
  | nil => simp at ha
  | cons x L ih =>
    obtain ⟨hx,hLt⟩ := List.nodup_cons.mp hL
    by_cases he : x = a
    · subst x
      have hzero : sumBy (fun y => if y = a then c else 0) L = 0 := by
        calc
          _ = sumBy (C := C) (fun _ => 0) L := sumBy_congr (fun y hy => by
            have hn : y ≠ a := fun he => hx (he ▸ hy)
            simp [hn])
          _ = 0 := sumBy_zero L
      simp [sumBy,hzero,AddCommMonoid.add_zero]
    · have ha' : a ∈ L := (List.mem_cons.mp ha).resolve_left (Ne.symm he)
      simp [sumBy,he,ih hLt ha',AddCommMonoid.zero_add]

def pushEval (p : V → W) (L : List V) (z : Chain V C) (x y : W) : C :=
  sumBy (fun a => sumBy (fun b => if p a = x ∧ p b = y then eval z a b else 0) L) L

theorem double_delta (p : V → W) (L : List V) (hL : L.Nodup)
    (hAll : ∀ a : V, a ∈ L) (a b : V) (x y : W) (c : C) :
    sumBy (fun u => sumBy (fun v => if p u = x ∧ p v = y then
        if u = a ∧ v = b then c else 0 else 0) L) L =
      (if p a = x ∧ p b = y then c else 0) := by
  calc
    _ = sumBy (fun u => sumBy (fun v => if u = a then if v = b then
        if p a = x ∧ p b = y then c else 0 else 0 else 0) L) L := by
      apply sumBy_congr
      intro u hu
      apply sumBy_congr
      intro v hv
      by_cases hu' : u = a <;> by_cases hv' : v = b <;> simp [hu',hv']
    _ = sumBy (fun u => if u = a then if p a = x ∧ p b = y then c else 0 else 0) L := by
      apply sumBy_congr
      intro u hu
      rw [sumBy_ite,sumBy_delta L hL b (hAll b)]
    _ = _ := sumBy_delta L hL a (hAll a) _

theorem pushEval_edge (p : V → W) (L : List V) (hL : L.Nodup)
    (hAll : ∀ a : V, a ∈ L) (e : Edge V C) (x y : W) :
    sumBy (fun a => sumBy (fun b => if p a = x ∧ p b = y then edgeEval e a b else 0) L) L =
      edgeEval (mapEdge p e) x y := by
  let f := fun a b => if p a = x ∧ p b = y then if a = e.src ∧ b = e.dst then e.coeff else 0 else 0
  let g := fun a b => if p a = x ∧ p b = y then if a = e.dst ∧ b = e.src then e.coeff else 0 else 0
  have hs : ∀ a b, (if p a = x ∧ p b = y then edgeEval e a b else 0) = f a b - g a b := by
    intro a b
    by_cases h : p a = x ∧ p b = y <;> simp [f,g,h,edgeEval,AddCommGroup.sub_self]
  calc
    _ = sumBy (fun a => sumBy (fun b => f a b - g a b) L) L :=
      sumBy_congr (fun a _ => sumBy_congr (fun b _ => hs a b))
    _ = sumBy (fun a => sumBy (f a) L - sumBy (g a) L) L :=
      sumBy_congr (fun a _ => sumBy_sub (f a) (g a) L)
    _ = sumBy (fun a => sumBy (f a) L) L - sumBy (fun a => sumBy (g a) L) L := sumBy_sub _ _ L
    _ = _ := by rw [double_delta p L hL hAll e.src e.dst x y e.coeff,
      double_delta p L hL hAll e.dst e.src x y e.coeff]
                unfold edgeEval mapEdge
                simp only
                simp only [eq_comm]

theorem eval_map (p : V → W) (L : List V) (hL : L.Nodup)
    (hAll : ∀ a : V, a ∈ L) (z : Chain V C) (x y : W) :
    eval (mapChain p z) x y = pushEval p L z x y := by
  induction z with
  | nil =>
    simp [pushEval,eval,sumBy,sumBy_zero,mapChain]
  | cons e z ih =>
    change edgeEval (mapEdge p e) x y + eval (mapChain p z) x y = _
    rw [ih,← pushEval_edge p L hL hAll e x y]
    unfold pushEval
    rw [← sumBy_add]
    apply sumBy_congr
    intro a ha
    rw [← sumBy_add]
    apply sumBy_congr
    intro b hb
    by_cases h : p a = x ∧ p b = y <;> simp [h,eval,sumBy,AddCommMonoid.add_zero]

theorem map_chainEq (p : V → W) (L : List V) (hL : L.Nodup)
    (hAll : ∀ a : V, a ∈ L) {z w : Chain V C} (h : ChainEq z w) :
    ChainEq (mapChain p z) (mapChain p w) := by
  intro x y
  rw [eval_map p L hL hAll,eval_map p L hL hAll]
  unfold pushEval
  exact sumBy_congr (fun a _ => sumBy_congr (fun b _ => by rw [h a b]))

inductive Walk (E : V → V → Prop) : V → V → Type where
  | nil (a : V) : Walk E a a
  | step {a b c : V} (h : E a b) (p : Walk E b c) : Walk E a c

def Walk.chain {E : V → V → Prop} {a b : V} (p : Walk E a b) (k : C) : Chain V C :=
  match p with
  | .nil _ => []
  | @Walk.step _ _ u v w _ q => ⟨u,v,k⟩ :: q.chain k

def Walk.vertices {E : V → V → Prop} {a b : V} (p : Walk E a b) : List V :=
  match p with
  | .nil a => [a]
  | @Walk.step _ _ a _ _ _ q => a :: q.vertices

omit [DecidableEq V] in
theorem Walk.start_mem {E : V → V → Prop} {a b : V} (p : Walk E a b) :
    a ∈ p.vertices := by cases p <;> simp [Walk.vertices]

omit [DecidableEq V] in
theorem Walk.end_mem {E : V → V → Prop} {a b : V} (p : Walk E a b) :
    b ∈ p.vertices := by
  induction p with
  | nil a => simp [Walk.vertices]
  | step h q ih => exact List.mem_cons.mpr (Or.inr ih)

omit [DecidableEq V] [IntModule C] in
theorem Walk.edges_in {E : V → V → Prop} {a b : V} (p : Walk E a b) (k : C) :
    EdgesIn E (p.chain k) := by
  induction p with
  | nil a => simp [Walk.chain,EdgesIn]
  | step h q ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact h
    · exact ih e he

omit [DecidableEq V] [IntModule C] in
theorem Walk.edge_vertices {E : V → V → Prop} {a b : V} (p : Walk E a b) (k : C)
    {e : Edge V C} (he : e ∈ p.chain k) : e.src ∈ p.vertices ∧ e.dst ∈ p.vertices := by
  induction p with
  | nil a => simp [Walk.chain] at he
  | step h q ih =>
    rcases List.mem_cons.mp he with rfl | he
    · constructor
      · simp [Walk.vertices]
      · exact List.mem_cons.mpr (Or.inr (q.start_mem))
    · exact ⟨List.mem_cons.mpr (Or.inr (ih he).1),List.mem_cons.mpr (Or.inr (ih he).2)⟩

theorem Walk.boundary_eq {E : V → V → Prop} {a b : V} (p : Walk E a b) (k : C) (x : V) :
    boundary (p.chain k) x = vertexEval ⟨a,b,k⟩ x := by
  induction p with
  | nil a => simp [Walk.chain,boundary,sumBy,vertexEval,AddCommGroup.sub_self]
  | @step a b c h q ih =>
    change vertexEval ⟨a,b,k⟩ x + boundary (q.chain k) x = vertexEval ⟨a,c,k⟩ x
    rw [ih]
    unfold vertexEval
    grind

omit [DecidableEq V] in
theorem Walk.mapped_boundary {E : V → V → Prop} {a b : V} (p : Walk E a b) (k : C)
    (f : V → W) (x : W) :
    boundary (mapChain f (p.chain k)) x = vertexEval ⟨f a,f b,k⟩ x := by
  induction p with
  | nil a => simp [Walk.chain,mapChain,boundary,sumBy,vertexEval,AddCommGroup.sub_self]
  | @step a b c h q ih =>
    change vertexEval ⟨f a,f b,k⟩ x + boundary (mapChain f (q.chain k)) x = vertexEval ⟨f a,f c,k⟩ x
    rw [ih]
    unfold vertexEval
    grind

#print axioms map_chainEq
#print axioms Walk.mapped_boundary
end VertexDowker
