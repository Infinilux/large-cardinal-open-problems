import RankedTree

namespace BranchBurning

theorem fullAdj_symm {a b : FullVertex} (h : FullAdj a b) : FullAdj b a := by
  cases a <;> cases b
  · exact adj_symm h
  · exact Eq.symm h
  · exact Eq.symm h
  · exact h

theorem fullAdj_irrefl (a : FullVertex) : ¬FullAdj a a := by
  intro h
  have hd := fullAdj_dist h
  rw [fullDist_self] at hd
  contradiction

noncomputable def labelledDecode (T : Tree) (k i : Nat) : FullVertex :=
  (fullVerts T k).getD i (.core [])

noncomputable def labelledEncode (T : Tree) (k : Nat) (a : FullVertex) : Nat :=
  (fullVerts T k).idxOf a

noncomputable def labelledGraph (T : Tree) (k : Nat) : FiniteGraph where
  verts := List.range (fullVerts T k).length
  nodup := List.nodup_range
  edge := fun a b => a<(fullVerts T k).length ∧ b<(fullVerts T k).length ∧
    FullAdj (labelledDecode T k a) (labelledDecode T k b)
  symm := fun h => ⟨h.2.1,h.1,fullAdj_symm h.2.2⟩
  loopless := fun _a h => fullAdj_irrefl _ h.2.2

theorem labelled_mem {T : Tree} {k i : Nat} :
    i∈(labelledGraph T k).verts ↔ i<(fullVerts T k).length := List.mem_range

theorem labelled_decode_on {T : Tree} {k i : Nat} (hi : i∈(labelledGraph T k).verts) :
    OnFull T k (labelledDecode T k i) := by
  have h := labelled_mem.mp hi
  apply mem_fullVerts.mp
  simp only [labelledDecode,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h

theorem labelled_encode_mem {T : Tree} {k : Nat} {a : FullVertex} (ha : OnFull T k a) :
    labelledEncode T k a∈(labelledGraph T k).verts :=
  labelled_mem.mpr (List.idxOf_lt_length_iff.mpr (mem_fullVerts.mpr ha))

theorem labelled_decode_encode {T : Tree} {k : Nat} {a : FullVertex} (ha : OnFull T k a) :
    labelledDecode T k (labelledEncode T k a)=a := by
  have hi := labelled_mem.mp (labelled_encode_mem ha)
  simp only [labelledDecode,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_idxOf hi

theorem labelled_decode_inj {T : Tree} {k i j : Nat}
    (hi : i∈(labelledGraph T k).verts) (hj : j∈(labelledGraph T k).verts)
    (he : labelledDecode T k i=labelledDecode T k j) : i=j := by
  have hi' := labelled_mem.mp hi
  have hj' := labelled_mem.mp hj
  simp only [labelledDecode,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',
    List.getElem?_eq_getElem hj',Option.getD_some] at he
  exact (List.Nodup.getElem_inj (full_nodup T k)).mp he

theorem labelled_encode_decode {T : Tree} {k i : Nat} (hi : i∈(labelledGraph T k).verts) :
    labelledEncode T k (labelledDecode T k i)=i :=
  labelled_decode_inj (labelled_encode_mem (labelled_decode_on hi)) hi
    (labelled_decode_encode (labelled_decode_on hi))

theorem labelled_adj {T : Tree} {k : Nat} {a b : FullVertex}
    (ha : OnFull T k a) (hb : OnFull T k b) :
    (labelledGraph T k).edge (labelledEncode T k a) (labelledEncode T k b) ↔ FullAdj a b := by
  change (_ ∧ _ ∧ FullAdj (labelledDecode T k (labelledEncode T k a))
    (labelledDecode T k (labelledEncode T k b))) ↔ _
  rw [labelled_decode_encode ha,labelled_decode_encode hb]
  exact ⟨fun h => h.2.2,fun h => ⟨labelled_mem.mp (labelled_encode_mem ha),
    labelled_mem.mp (labelled_encode_mem hb),h⟩⟩

theorem graphWalk_prepend {G : FiniteGraph} {a b c n : Nat}
    (ha : a∈G.verts) (he : G.edge a b) (h : GraphWalk G b c n) : GraphWalk G a c (n+1) := by
  induction h with
  | nil hb => exact .snoc (.nil ha) hb he
  | snoc h hv hE ih => exact .snoc ih hv hE

theorem label_fullWalk {T : Tree} {k : Nat} {a b : FullVertex} {n : Nat}
    (h : FullWalk T k a b n) :
    GraphWalk (labelledGraph T k) (labelledEncode T k a) (labelledEncode T k b) n := by
  induction h with
  | nil ha => exact .nil (labelled_encode_mem ha)
  | @step a b c n ha he hp ih =>
    exact graphWalk_prepend (labelled_encode_mem ha)
      ((labelled_adj ha (fullWalk_start hp)).mpr he) ih

noncomputable def labelled_ranked (T : Tree) (k : Nat) : Ranked (labelledGraph T k) where
  height := fun i => height (labelledDecode T k i)
  edgeStep := fun he => height_adj he.2.2
  lowerUnique := by
    intro u a b hea heb hla hlb
    have h1 := lower_neighbor hea.2.2 hla
    have h2 := lower_neighbor heb.2.2 hlb
    exact labelled_decode_inj (labelled_mem.mpr hea.2.1) (labelled_mem.mpr heb.2.1) (h1.trans h2.symm)

theorem labelled_tree (T : Tree) (k : Nat) : IsTree (labelledGraph T k) := by
  apply ranked_is_tree (labelled_ranked T k)
  intro a ha b hb
  have hw := fullWalk_shortest T k (labelled_decode_on ha) (labelled_decode_on hb)
  have h := label_fullWalk hw
  rw [labelled_encode_decode ha,labelled_encode_decode hb] at h
  exact ⟨_,h⟩

theorem labelled_order (T : Tree) (k : Nat) :
    (labelledGraph T k).verts.length=(fullVerts T k).length := List.length_range

theorem labelled_degree (T : Tree) (k : Nat) {i : Nat} (hi : i∈(labelledGraph T k).verts) :
    graphDegree (labelledGraph T k) i=fullDegree T k (labelledDecode T k i) := by
  let G := labelledGraph T k
  let a := labelledDecode T k i
  let L := select G.verts (G.edge i)
  let M := select (fullVerts T k) (FullAdj a)
  let N := L.map (labelledDecode T k)
  have hn : N.Nodup := by
    apply List.pairwise_map.mpr
    have aux : ∀ V : List Nat, V.Nodup → (∀ j∈V, j∈G.verts) →
        List.Pairwise (fun j l => labelledDecode T k j≠labelledDecode T k l) V := by
      intro V hV hsub
      induction V with
      | nil => exact List.Pairwise.nil
      | cons j V ih =>
        obtain ⟨hj,hnd⟩ := List.nodup_cons.mp hV
        refine List.pairwise_cons.mpr ⟨?_,ih hnd (fun x hx => hsub x (by simp [hx]))⟩
        intro l hl he
        exact hj ((labelled_decode_inj (hsub j (by simp)) (hsub l (by simp [hl])) he).symm ▸ hl)
    exact aux L (select_nodup G.nodup _) (fun j hj => (mem_select.mp hj).1)
  have hh : ∀ x, x∈N ↔ x∈M := by
    intro x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hjG,hjE⟩ := mem_select.mp hj
      exact mem_select.mpr ⟨mem_fullVerts.mpr (labelled_decode_on hjG),hjE.2.2⟩
    · intro hx
      obtain ⟨hxT,hxE⟩ := mem_select.mp hx
      have ha := labelled_decode_on hi
      have hOn := mem_fullVerts.mp hxT
      apply List.mem_map.mpr
      refine ⟨labelledEncode T k x,mem_select.mpr ⟨labelled_encode_mem hOn,?_⟩,
        labelled_decode_encode hOn⟩
      have hE := (labelled_adj ha hOn).mpr hxE
      change G.edge (labelledEncode T k (labelledDecode T k i)) _ at hE
      rwa [labelled_encode_decode hi] at hE
  have h1 := hn.length_le_of_subset (fun x hx => (hh x).mp hx)
  have h2 := (select_nodup (full_nodup T k) (FullAdj a)).length_le_of_subset (fun x hx => (hh x).mpr hx)
  change N.length≤M.length at h1
  change M.length≤N.length at h2
  have he : N.length=L.length := List.length_map _
  change L.length=M.length
  omega

theorem labelled_branching (T : Tree) (k : Nat) (hdeg : ∀ v∈T.verts, degree T v≤k) :
    Branching (labelledGraph T k) k := by
  intro i hi
  rw [labelled_degree T k hi]
  exact full_degrees T k hdeg (labelled_decode_on hi)

#print axioms labelled_tree
#print axioms labelled_branching
end BranchBurning
