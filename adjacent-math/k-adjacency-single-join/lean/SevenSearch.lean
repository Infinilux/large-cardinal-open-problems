import SevenProfiles

namespace SingleVertexJoin.Seven

private def words (w : Nat) : List (BitVec w) :=
  (List.finRange (2^w)).map fun i => BitVec.ofNat w i.val

private theorem words_complete (w : Nat) (x : BitVec w) : x ∈ words w := by
  apply List.mem_map.mpr
  exact ⟨x.toFin, List.mem_finRange x.toFin, by simp⟩

private def rowsSearch (u : Fin 4 → BitVec 7) (done : List (Fin 7 × BitVec 7)) :
    List (Fin 7) → Bool
  | [] => true
  | i :: rest => (words 7).any fun a =>
    a.getLsbD i.val &&
    (List.finRange 4).all (fun j => decide (4 ≤ ((a ^^^ u j) ||| oneMask i).cpop)) &&
    done.all (fun p => decide (a.getLsbD p.1.val = p.2.getLsbD i.val) &&
      decide (4 ≤ ((a ^^^ p.2) ||| pairMask i p.1).cpop)) &&
    rowsSearch u ((i,a)::done) rest

private theorem rowsSearch_complete (P : Profile7) (todo : List (Fin 7)) (hd : todo.Nodup)
    (done : List (Fin 7 × BitVec 7))
    (h : ∀ p ∈ done, p.2 = P.a p.1 ∧ p.1 ∉ todo) :
    rowsSearch P.u done todo = true := by
  induction todo generalizing done with
  | nil => rfl
  | cons i rest ih =>
    rw [rowsSearch,List.any_eq_true]
    refine ⟨P.a i, words_complete _ _, ?_⟩
    simp only [Bool.and_eq_true]
    have hn := List.nodup_cons.mp hd
    refine ⟨⟨⟨P.diag i, List.all_eq_true.mpr (fun j _ => decide_eq_true (P.mixed i j))⟩, ?_⟩, ?_⟩
    · apply List.all_eq_true.mpr
      intro p hp
      have he := h p hp
      have hne : i ≠ p.1 := fun e => he.2 (by simp [e])
      simp only [Bool.and_eq_true,decide_eq_true_eq,he.1]
      exact ⟨P.symm i p.1,P.inner i p.1 hne⟩
    · apply ih hn.2
      intro p hp
      simp at hp
      rcases hp with hp | hp
      · subst p
        exact ⟨rfl,hn.1⟩
      · exact ⟨(h p hp).1,fun he => (h p hp).2 (by simp [he])⟩

def outsideFrom (cols : List (BitVec 4)) (i : Fin 4) : BitVec 7 :=
  (BitVec.ofBoolListLE (cols.map fun p => p.getLsbD (3-i.val))).setWidth 7

private def viable (cols : List (BitVec 4)) (rem : Nat) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
    decide (i = j ∨ 4 ≤ rem + cols.countP (fun c => decide (c.getLsbD (3-i.val) ≠ c.getLsbD (3-j.val))))

private def colsSearch (pre : List (BitVec 4)) (lo : BitVec 4) : Nat → Bool
  | 0 => rowsSearch (outsideFrom pre) [] (List.finRange 7)
  | rem+1 => (words 4).any fun c =>
      decide (lo ≤ c) && viable (pre ++ [c]) rem && colsSearch (pre ++ [c]) c rem

def bad : Bool := colsSearch [] 0 7

-- A fast evaluation is only a diagnostic; the final theorem must use kernel reduction.


private theorem key_get (u : Fin 4 → BitVec 7) (i : Fin 4) (j : Fin 7) :
    (keyOf u j).getLsbD (3-i.val) = (u i).getLsbD j.val := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h|h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  unfold keyOf
  rcases h with h|h|h|h <;> subst i <;>
    cases h0 : (u 0).getLsbD j.val <;> cases h1 : (u 1).getLsbD j.val <;>
    cases h2 : (u 2).getLsbD j.val <;> cases h3 : (u 3).getLsbD j.val <;>
    rfl

private def columns (P : Profile7) : List (BitVec 4) :=
  (List.finRange 7).map (keyOf P.u)

private theorem columns_sorted (P : Profile7) :
    (columns P).Pairwise (fun a b => a ≤ b) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hi' : i < 7 := by simpa [columns] using hi
  have hj' : j < 7 := by simpa [columns] using hj
  simpa [columns,List.getElem_map] using P.sorted ⟨i,hi'⟩ ⟨j,hj'⟩ hij

private theorem outside_columns (P : Profile7) : outsideFrom (columns P) = P.u := by
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold outsideFrom
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [columns,hj]), List.getElem_map]
  simp [hj,columns,List.getElem_map,key_get]

private theorem full_distance (P : Profile7) (i j : Fin 4) (hij : i ≠ j) :
    4 ≤ (columns P).countP
      (fun c => decide (c.getLsbD (3-i.val) ≠ c.getLsbD (3-j.val))) := by
  have h := P.outer i j hij
  change 4 ≤ ((P.u i) ^^^ (P.u j)).cpop.toNat at h
  rw [cpop7_all] at h
  rw [columns,List.countP_map]
  have he : (fun k : Fin 7 => ((P.u i) ^^^ (P.u j)).getLsbD k.val) =
      ((fun c => decide (c.getLsbD (3-i.val) ≠ c.getLsbD (3-j.val))) ∘ keyOf P.u) := by
    funext k
    simp only [Function.comp_apply,key_get,BitVec.getLsbD_xor]
    cases a : (P.u i).getLsbD k.val <;> cases b : (P.u j).getLsbD k.val <;> rfl
  rwa [← he]

private theorem viable_prefix (P : Profile7) (pre rest : List (BitVec 4))
    (h : pre ++ rest = columns P) : viable pre rest.length = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  apply decide_eq_true
  by_cases hij : i = j
  · exact Or.inl hij
  · right
    have hh := full_distance P i j hij
    rw [← h,List.countP_append] at hh
    have hle := List.countP_le_length (l := rest)
      (p := fun c => decide (c.getLsbD (3-i.val) ≠ c.getLsbD (3-j.val)))
    omega

theorem search_complete (P : Profile7) : bad = true := by
  have aux (rest : List (BitVec 4)) :
      ∀ (pre : List (BitVec 4)) (lo : BitVec 4), pre ++ rest = columns P →
      rest.Pairwise (fun a b => a ≤ b) → (∀ c ∈ rest, lo ≤ c) →
      colsSearch pre lo rest.length = true := by
    induction rest with
    | nil =>
      intro pre lo he _ _
      simp only [List.append_nil] at he
      subst pre
      simp only [List.length_nil,colsSearch,outside_columns]
      exact rowsSearch_complete P _ (List.nodup_finRange 7) [] (by simp)
    | cons c rest ih =>
      intro pre lo he hsort hlo
      rw [List.length_cons,colsSearch,List.any_eq_true]
      refine ⟨c,words_complete 4 c,?_⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      have hfull : (pre ++ [c]) ++ rest = columns P := by simpa [List.append_assoc] using he
      have hp := List.pairwise_cons.mp hsort
      exact ⟨⟨hlo c (by simp),viable_prefix P _ _ hfull⟩,ih _ _ hfull hp.2 hp.1⟩
  have h := aux (columns P) [] 0 rfl (columns_sorted P) (fun c _ => by change 0 ≤ c.toNat; omega)
  have hl : (columns P).length = 7 := by simp [columns]
  rw [hl] at h
  exact h

/-- Once the executable certificate is kernel-verified as false, the
order bound follows for every graph, not just the searched labels. -/
theorem order_bound_of_checked (h : bad = false) {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 4 S) (hs : size S = 7) : n ≤ 10 := by
  by_cases hn : n ≤ 10
  · exact hn
  obtain ⟨P⟩ := profile_of_large_graph hg hs (by omega)
  have hp := search_complete P
  rw [h] at hp
  exact False.elim (Bool.noConfusion hp)

#print axioms search_complete
#print axioms order_bound_of_checked

end SingleVertexJoin.Seven
