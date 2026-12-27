import TorusNormalize

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates

def evenSet (q : Nat) (p : Vertex → Bool) : List Vertex :=
  (vertices q).filter (fun v => !p v)

theorem mem_evenSet {q : Nat} {p : Vertex → Bool} {v : Vertex} :
    v ∈ evenSet q p ↔ v.1 < q ∧ p v = false := by
  simp [evenSet,List.mem_filter,mem_vertices]

theorem evenSet_nodup (q : Nat) (p : Vertex → Bool) : (evenSet q p).Nodup :=
  ((vertices_nodup q) : List.Pairwise (· ≠ ·) (vertices q)).filter _

theorem counts_complement {A : Type} (l : List A) (p : A → Bool) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h] <;> omega

theorem evenSet_three (n : Nat) (p : Vertex → Bool)
    (hp : (vertices (5+2*n)).countP p % 2 = 0)
    (hpair : EvenPair (5+2*n) p) : 3 ≤ (evenSet (5+2*n) p).length := by
  have hh := counts_complement (vertices (5+2*n)) p
  rw [List.countP_eq_length_filter (p := fun x => !p x),vertices_length] at hh
  change (vertices (5+2*n)).countP p + (evenSet (5+2*n) p).length = 3*(5+2*n) at hh
  obtain ⟨a,b,ha,hb,hab,hpa,hpb⟩ := hpair
  have ha' := mem_evenSet.mpr ⟨ha,hpa⟩
  have hb' := mem_evenSet.mpr ⟨hb,hpb⟩
  have hl : 2 ≤ (evenSet (5+2*n) p).length := by
    cases he : evenSet (5+2*n) p with
    | nil => rw [he] at ha'; contradiction
    | cons x t =>
      cases t with
      | nil =>
        simp [he] at ha' hb'
        exact (hab (ha'.trans hb'.symm)).elim
      | cons y t => simp
  omega

theorem column_no_triangle {q i j k : Nat} (hq : 5 ≤ q)
    (hi : i<q) (hj : j<q) (hk : k<q) :
    ¬(columnAdjacent q i j ∧ columnAdjacent q j k ∧ columnAdjacent q i k) := by
  unfold columnAdjacent
  omega

theorem adj_different_columns {q : Nat} {x y : Vertex}
    (h : Adj q x y = true) (hne : x.1 ≠ y.1) :
    x.2 = y.2 ∧ columnAdjacent q x.1 y.1 := by
  have he := of_decide_eq_true h
  exact he.resolve_left (fun h => hne h.1)

theorem exists_same_column {q : Nat} (hq : 5 ≤ q) {l : List Vertex}
    (hl : 3 ≤ l.length) (hnd : l.Nodup) (hb : ∀ x ∈ l, x.1 < q)
    (hclique : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Adj q x y = true) :
    ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ x.1 = y.1 := by
  rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
  all_goals try (simp at hl; done)
  have ha : a ∈ a::b::c::l := by simp
  have hb' : b ∈ a::b::c::l := by simp
  have hc : c ∈ a::b::c::l := by simp
  have hab : a ≠ b := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
  have hac : a ≠ c := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
  have hbc : b ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [e])
  by_cases h₁ : a.1 = b.1
  · exact ⟨a,ha,b,hb',hab,h₁⟩
  · by_cases h₂ : a.1 = c.1
    · exact ⟨a,ha,c,hc,hac,h₂⟩
    · by_cases h₃ : b.1 = c.1
      · exact ⟨b,hb',c,hc,hbc,h₃⟩
      · exact (column_no_triangle hq (hb a ha) (hb b hb') (hb c hc)
          ⟨(adj_different_columns (hclique a ha b hb' hab) h₁).2,
           (adj_different_columns (hclique b hb' c hc hbc) h₃).2,
           (adj_different_columns (hclique a ha c hc hac) h₂).2⟩).elim

theorem clique_column_cover {q : Nat} (hq : 5 ≤ q) {l : List Vertex}
    (hl : 3 ≤ l.length) (hnd : l.Nodup) (hb : ∀ x ∈ l, x.1 < q)
    (hclique : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Adj q x y = true) :
    ∃ c < q, ∀ v : Vertex, v ∈ l ↔ v.1 = c := by
  obtain ⟨x,hx,y,hy,hxy,hcol⟩ := exists_same_column hq hl hnd hb hclique
  have hr : x.2 ≠ y.2 := fun h => hxy (Prod.ext hcol h)
  have hc (v) (hv : v ∈ l) : v.1 = x.1 := by
    by_cases he : v.1 = x.1
    · exact he
    · have hvx : v ≠ x := fun h => he (congrArg Prod.fst h)
      have he' : v.1 ≠ y.1 := fun h => he (h.trans hcol.symm)
      have hvy : v ≠ y := fun h => he' (congrArg Prod.fst h)
      have h₁ := (adj_different_columns (hclique v hv x hx hvx) he).1
      have h₂ := (adj_different_columns (hclique v hv y hy hvy) he').1
      exact (hr (h₁.symm.trans h₂)).elim
  refine ⟨x.1,hb x hx,fun v => ⟨hc v,?_⟩⟩
  intro hv
  rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
  all_goals try (simp at hl; done)
  have ha : a ∈ a::b::c::l := by simp
  have hb' : b ∈ a::b::c::l := by simp
  have hc' : c ∈ a::b::c::l := by simp
  have hA := hc a ha
  have hB := hc b hb'
  have hC := hc c hc'
  have hAB : a.2 ≠ b.2 := by
    intro h
    have he := Prod.ext (hA.trans hB.symm) h
    exact (List.nodup_cons.mp hnd).1 (by simp [he])
  have hAC : a.2 ≠ c.2 := by
    intro h
    have he := Prod.ext (hA.trans hC.symm) h
    exact (List.nodup_cons.mp hnd).1 (by simp [he])
  have hBC : b.2 ≠ c.2 := by
    intro h
    have he := Prod.ext (hB.trans hC.symm) h
    exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [he])
  have hvo : v.2 = a.2 ∨ v.2 = b.2 ∨ v.2 = c.2 := by omega
  rcases hvo with h|h|h
  · rw [Prod.ext (hv.trans hA.symm) h]; exact ha
  · rw [Prod.ext (hv.trans hB.symm) h]; exact hb'
  · rw [Prod.ext (hv.trans hC.symm) h]; exact hc'

/-- Exact classification for every odd q≥5. The even set either has a
nonadjacent pair or is exactly one column, and both cases are solved. -/
theorem odd_torus_classification (n : Nat) (p : Vertex → Bool) :
    (∃ l, FullOrder (5+2*n) l ∧ Legal (Adj (5+2*n)) p [] l) ↔
      (vertices (5+2*n)).countP p % 2 = 0 ∧ EvenPair (5+2*n) p := by
  constructor
  · rintro ⟨l,hf,hl⟩
    exact torus_necessary (by omega) hf hl
  · rintro ⟨hp,hpair⟩
    let q := 5+2*n
    let W := evenSet q p
    classical
    by_cases hn : ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ Adj q a b = false
    · obtain ⟨a,ha,b,hb,hab,hno⟩ := hn
      obtain ⟨ha₁,ha₀⟩ := mem_evenSet.mp ha
      obtain ⟨hb₁,hb₀⟩ := mem_evenSet.mp hb
      exact odd_from_dual_residual n ha₁ hb₁ hab hno hp ha₀ hb₀
        (odd_two_hole_dual n ha₁ hb₁ hab hno)
    · have hclique : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → Adj q a b = true := by
        intro a ha b hb hab
        cases h : Adj q a b
        · exact (hn ⟨a,ha,b,hb,hab,h⟩).elim
        · rfl
      obtain ⟨c,hc,hW⟩ := clique_column_cover (q := q) (l := W) (by omega)
        (evenSet_three n p hp hpair) (evenSet_nodup q p) (fun _ h => (mem_evenSet.mp h).1) hclique
      obtain ⟨l,hf,hl⟩ := odd_clique_any_column n c hc
      have htarget (v : Vertex) (hv : v.1 < q) : p v = (v.1 != c) := by
        have hh : p v = false ↔ v.1 = c := by
          have hmem := hW v
          change v ∈ evenSet q p ↔ v.1 = c at hmem
          simpa [mem_evenSet,hv] using hmem
        by_cases he : v.1=c
        · simp [he,hh.mpr he]
        · have ht : p v = true := by
            cases hpv : p v
            · exact (he (hh.mp hpv)).elim
            · rfl
          simp [ht,he]
      refine ⟨l,hf,?_⟩
      have hres := legal_map_on id (ok := fun v : Vertex => v.1 < q) (R := Adj q) (S := Adj q)
        (fun _ _ _ _ => rfl) htarget (by simp) (fun v hv => (hf.2 v).mp hv) hl
      simpa using hres

/-- Complete classification on C₃ □ C_q for all q≥4. This combines
with TorusThree.lean to cover q≥3, with its six q=3 exceptions. -/
theorem torus_classification (q : Nat) (hq : 4 ≤ q) (p : Vertex → Bool) :
    (∃ l, FullOrder q l ∧ Legal (Adj q) p [] l) ↔
      (vertices q).countP p % 2 = 0 ∧ EvenPair q p := by
  by_cases heven : q%2 = 0
  · have he : q = 4+2*((q-4)/2) := by omega
    rw [he]
    exact even_torus_classification _ _
  · have ho : q = 5+2*((q-5)/2) := by omega
    rw [ho]
    exact odd_torus_classification _ _

#print axioms torus_classification
end ParityOrientation.TorusCoordinates
