import TorusClique

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates

/-- Rotate the valid columns by c. Invalid columns are left in place, so
the map is an injection on all coordinates. -/
def rotateIndex (q c i : Nat) : Nat :=
  if i < q then
    if i+c < q then i+c else i+c-q
  else i

def rotate (q c : Nat) (v : Vertex) : Vertex :=
  (rotateIndex q c v.1, v.2)

theorem rotateIndex_range {q c i : Nat} (hc : c < q) :
    rotateIndex q c i < q ↔ i < q := by
  unfold rotateIndex
  split <;> (try split) <;> first | rfl | omega

theorem rotateIndex_injective {q c : Nat} (hc : c < q) :
    Function.Injective (rotateIndex q c) := by
  intro i j h
  unfold rotateIndex at h
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

theorem rotate_injective {q c : Nat} (hc : c < q) : Function.Injective (rotate q c) := by
  intro u v h
  have hs := congrArg (fun z : Vertex => z.2) h
  exact Prod.ext (rotateIndex_injective hc (congrArg Prod.fst h)) hs

theorem rotateIndex_surj_on {q c j : Nat} (hc : c < q) (hj : j < q) :
    ∃ i < q, rotateIndex q c i = j := by
  if hh : j < c then
    refine ⟨(j+q)-c, by omega, ?_⟩
    simp [rotateIndex, show j+q-c < q by omega, show ¬ (j+q-c+c < q) by omega]
    omega
  else
    refine ⟨j-c, by omega, ?_⟩
    simp [rotateIndex, show j-c < q by omega, show j-c+c < q by omega]
    omega

theorem rotate_adj {q c : Nat} (hc : c < q) (v w : Vertex) (hv : v.1 < q) (hw : w.1 < q) :
    Adj q (rotate q c v) (rotate q c w) = Adj q v w := by
  obtain ⟨i,r⟩ := v
  obtain ⟨j,s⟩ := w
  change i < q at hv
  change j < q at hw
  rw [Bool.eq_iff_iff]
  by_cases hi : i+c < q <;> by_cases hj : j+c < q <;> by_cases hrs : r = s <;>
    simp [Adj, columnAdjacent, rotate, rotateIndex, hv, hw, hi, hj, hrs] <;> omega

theorem rotate_full {q c : Nat} {l : List Vertex} (hc : c < q) (h : FullOrder q l) :
    FullOrder q (l.map (rotate q c)) := by
  refine ⟨map_nodup _ (rotate_injective hc) h.1, ?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact (rotateIndex_range hc).mpr ((h.2 u).mp hu)
  · intro hv
    obtain ⟨i,hi,he⟩ := rotateIndex_surj_on hc hv
    exact List.mem_map.mpr ⟨(i,v.2),(h.2 _).mpr hi,Prod.ext he rfl⟩

theorem rotate_legal {q c : Nat} {l : List Vertex} {p p' : Vertex → Bool}
    (hc : c < q) (h : FullOrder q l)
    (hp : ∀ v, v.1 < q → p' (rotate q c v) = p v) (hl : Legal (Adj q) p [] l) :
    Legal (Adj q) p' [] (l.map (rotate q c)) :=
  legal_map_on (rotate q c) (ok := fun v : Vertex => v.1 < q)
    (rotate_adj hc) hp (by simp) (fun v hv => (h.2 v).mp hv) hl

/-- Complete sufficiency for an entire column as the even set, at
every odd q≥5 and at an arbitrary column. -/
theorem odd_clique_any_column (n c : Nat) (hc : c < 5+2*n) :
    ∃ l, FullOrder (5+2*n) l ∧ Legal (Adj (5+2*n)) (fun v => v.1 != c) [] l := by
  obtain ⟨l,hf,hl⟩ := odd_clique_all n
  refine ⟨l.map (rotate _ c), rotate_full hc hf, rotate_legal hc hf ?_ hl⟩
  intro v hv
  have h0 : rotateIndex (5+2*n) c 0 = c := by simp [rotateIndex, hc]
  have he : rotateIndex (5+2*n) c v.1 = c ↔ v.1 = 0 := by
    exact ⟨fun hh => rotateIndex_injective hc (hh.trans h0.symm), fun hh => hh ▸ h0⟩
  change (rotateIndex (5+2*n) c v.1 != c) = (v.1 != 0)
  by_cases h : v.1 = 0
  · simp [h,h0]
  · have hh : rotateIndex (5+2*n) c v.1 ≠ c := fun hg => h (he.mp hg)
    apply Bool.eq_iff_iff.mpr
    simp [h,hh]

#print axioms odd_clique_any_column
end ParityOrientation.TorusCoordinates
