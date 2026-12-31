import CloudGraph

namespace AffineWidth

variable {α : Type} {n r s : Nat}

theorem sum_map_add (l : List α) (f g : α → Nat) :
    (l.map (fun a => f a+g a)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sum_map_le (l : List α) (f g : α → Nat) (h : ∀ a∈l,f a≤g a) :
    (l.map f).sum≤(l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp; omega

theorem sum_const (l : List α) (q : Nat) : (l.map (fun _ => q)).sum=l.length*q := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem sum_map_congr (l : List α) {f g : α → Nat} (h : ∀ a∈l,f a=g a) :
    (l.map f).sum=(l.map g).sum := congrArg List.sum (List.map_congr_left h)

theorem sum_indicator (l : List (Fin s)) (j : Fin s) (h : l.Nodup) (hm : j∈l) :
    (l.map fun t => if t=j then 1 else 0).sum=1 := by
  induction l with
  | nil => contradiction
  | cons t l ih =>
    have hh := List.nodup_cons.mp h
    by_cases he : t=j
    · subst t
      have hz : (l.map fun t => if t=j then 1 else 0).sum=0 := by
        rw [sum_map_congr l (g:=fun _ => 0) (by
          intro t ht
          have hne : t≠j := fun e => hh.1 (e ▸ ht)
          simp [hne]),sum_const,Nat.mul_zero]
      simp [hz]
    · have hl := (List.mem_cons.mp hm).resolve_left (Ne.symm he)
      simp [he,ih hh.2 hl]

/-- Counting the fibres of the layer tag loses no edges. -/
theorem sum_fiber_lengths (tag : α → Fin s) (l : List α) :
    ((List.finRange s).map (fun j => (l.filter fun e => decide (tag e=j)).length)).sum=l.length := by
  induction l with
  | nil => simp [sum_const]
  | cons a l ih =>
    have he : ∀ j : Fin s,
        ((a::l).filter fun e => decide (tag e=j)).length=
          (if j=tag a then 1 else 0)+(l.filter fun e => decide (tag e=j)).length := by
      intro j
      by_cases h : j=tag a
      · simp [h]
        omega
      · have hn : tag a≠j := Ne.symm h
        simp [h,hn]
    rw [sum_map_congr _ (fun j _ => he j),sum_map_add,
      sum_indicator _ _ (List.nodup_finRange s) (List.mem_finRange _),ih]
    simp [Nat.add_comm]

theorem affine_sum (k l q : Nat) :
    ((List.finRange (k+l)).map (fun j => if j.val<k then q else 1)).sum=k*q+l := by
  induction l with
  | zero =>
    simp only [Nat.add_zero]
    rw [sum_map_congr _ (g:=fun _ => q) (by intro j _; simp [j.isLt]),sum_const,List.length_finRange]
  | succ l ih =>
    change ((List.finRange (k+l+1)).map (fun j => if j.val<k then q else 1)).sum=k*q+(l+1)
    rw [List.finRange_succ_last,List.map_append,List.sum_append,List.map_map]
    have he : (List.finRange (k+l)).map
        ((fun j : Fin (k+l+1) => if j.val<k then q else 1) ∘ Fin.castSucc)=
        (List.finRange (k+l)).map (fun j => if j.val<k then q else 1) := by rfl
    rw [he,ih]
    have hn : ¬ k+l<k := by omega
    simp [hn,Nat.add_assoc]

theorem layer_value {G : Graph (Fin n)} {A : Cut (Fin n)} {m : Mode}
    (h : NontrivialCut A) (k : Nat) (j : Fin s) :
    value (layerGraph G k j) A m=if j.val<k then value G A m else 1 := by
  unfold layerGraph
  split <;> rename_i he
  · rfl
  · exact complete_value A m h

/-- Exact affine sum of the optimum values of the individual layers. -/
theorem sum_layer_values {G : Graph (Fin n)} {A : Cut (Fin n)} {m : Mode}
    (h : NontrivialCut A) (k l : Nat) :
    ((List.finRange (k+l)).map (fun j => value (layerGraph G k j) A m)).sum=
      k*value G A m+l := by
  rw [sum_map_congr _ (fun j _ => layer_value h k j),affine_sum]

/-- Lower bound for any enlarged cut with s distinct intact packets
in every cloud on the representative's side. -/
theorem lift_affine_bound {G : Graph (Fin n)} {A : Cut (Fin n)} {m : Mode}
    (h : NontrivialCut A) (k l : Nat) {B : Cut (Vertex n r (k+l))}
    (P : PacketChoice A B) :
    k*value G A m+l≤cloudValue G k B m := by
  classical
  let L : Fin (k+l) → List (Edge (Fin n)) := fun j =>
    Classical.choose (value_optimal (layerGraph G k j) A m).1
  have hL (j : Fin (k+l)) : Matching (layerGraph G k j) A m (L j) ∧
      (L j).length=value (layerGraph G k j) A m :=
    Classical.choose_spec (value_optimal (layerGraph G k j) A m).1
  let M := (List.finRange (k+l)).flatMap (fun j => (L j).map (liftEdge P j))
  have hM : Matching (cloudGraph G k) B m M :=
    matching_layers P m L (fun j => (hL j).1) _ (List.nodup_finRange _)
  have hlen : M.length=k*value G A m+l := by
    unfold M
    rw [List.length_flatMap]
    rw [sum_map_congr _ (fun j _ => by rw [List.length_map,(hL j).2]),sum_layer_values h]
  have hb := (cloudValue_optimal G k B m).2 M hM
  rwa [hlen] at hb

/-- Upper bound on every matching of a whole-cloud cut by projection
layer by layer. It covers all four elementary mode choices. -/
theorem whole_affine_upper {G : Graph (Fin n)} {A : Cut (Fin n)} {m : Mode}
    (h : NontrivialCut A) (k l : Nat)
    {M : List (Edge (Vertex n r (k+l)))}
    (hM : Matching (cloudGraph G k) (wholeCut A) m M) :
    M.length≤k*value G A m+l := by
  have hf := sum_fiber_lengths (fun e : Edge (Vertex n r (k+l)) => e.1.layer) M
  change ((List.finRange (k+l)).map (fun j => (layerEdges j M).length)).sum=M.length at hf
  rw [← hf,← sum_layer_values h k l]
  apply sum_map_le
  intro j _
  have hh := (value_optimal (layerGraph G k j) A m).2 _ (projected_matching hM j)
  simpa using hh

/-- The precise cut equality from the paper. This is an equality of
actually attained optima, not just upper and lower abstract bounds. -/
theorem whole_cut_affine {G : Graph (Fin n)} {A : Cut (Fin n)} {m : Mode}
    (h : NontrivialCut A) (k l : Nat) (hr : k+l≤r) :
    cloudValue G k (wholeCut (r:=r) (s:=k+l) A) m=k*value G A m+l := by
  have hopt := cloudValue_optimal G k (wholeCut (r:=r) (s:=k+l) A) m
  obtain ⟨M,hM,hLen⟩ := hopt.1
  apply Nat.le_antisymm
  · rw [← hLen]
    exact whole_affine_upper h k l hM
  · exact lift_affine_bound h k l (wholeChoice A hr)

#print axioms lift_affine_bound
#print axioms whole_cut_affine
end AffineWidth
