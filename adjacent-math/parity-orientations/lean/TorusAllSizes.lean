import TorusOrientation
import TorusThree

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates

def encode (v : Vertex) : Nat := 3*v.1+v.2.val

def decode (m : Nat) : Vertex := (m/3, ⟨m%3,Nat.mod_lt _ (by decide)⟩)

theorem decode_encode (v : Vertex) : decode (encode v) = v := by
  apply Prod.ext
  · change (3*v.1+v.2.val)/3 = v.1
    have h := v.2.isLt
    omega
  · apply Fin.ext
    change (3*v.1+v.2.val)%3 = v.2.val
    have h := v.2.isLt
    omega

theorem encode_decode (m : Nat) : encode (decode m) = m := by
  change 3 * (m / 3) + m % 3 = m
  omega

theorem encode_inj : Function.Injective encode := by
  intro v w h
  have he := congrArg decode h
  rwa [decode_encode,decode_encode] at he

theorem adj_three_encode (v w : Vertex) (hv : v.1 < 3) (hw : w.1 < 3) :
    ParityTorus.adjacent (encode v) (encode w) = Adj 3 v w := by
  have hVc := congrArg Prod.fst (decode_encode v)
  have hWc := congrArg Prod.fst (decode_encode w)
  have hVr := congrArg (fun x : Vertex => x.2.val) (decode_encode v)
  have hWr := congrArg (fun x : Vertex => x.2.val) (decode_encode w)
  change encode v / 3 = v.1 at hVc
  change encode w / 3 = w.1 at hWc
  change encode v % 3 = v.2.val at hVr
  change encode w % 3 = w.2.val at hWr
  have hcol : columnAdjacent 3 v.1 w.1 ↔ v.1 ≠ w.1 := by unfold columnAdjacent; omega
  rw [Bool.eq_iff_iff]
  simp [ParityTorus.adjacent,Adj,hVc,hWc,hVr,hWr,hcol,Fin.ext_iff]

def patternThree (p : Vertex → Bool) : List Bool := (vertices 3).map p

theorem patternThree_lookup (p : Vertex → Bool) (v : Vertex) (hv : v.1 < 3) :
    ParityTorus.oddAt (patternThree p) (encode v) = p v := by
  obtain ⟨i,r⟩ := v
  change i<3 at hv
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hi with rfl|rfl|rfl <;> rcases hr with rfl|rfl|rfl <;> rfl

theorem orig_legal_iff {p : List Bool} {prev l : List Nat} :
    ParityTorus.OrderLegal p prev l ↔
      Legal ParityTorus.adjacent (ParityTorus.oddAt p) prev l := by
  induction l generalizing prev with
  | nil => rfl
  | cons a l ih => simp [ParityTorus.OrderLegal,ParityTorus.legal,Legal,ih]

theorem three_legal_bridge (p : Vertex → Bool) :
    (∃ l, FullOrder 3 l ∧ Legal (Adj 3) p [] l) ↔
      ∃ l, l.Perm ParityTorus.vertices ∧ ParityTorus.OrderLegal (patternThree p) [] l := by
  constructor
  · rintro ⟨l,hf,hl⟩
    have hp := perm_of_members hf.1 (vertices_nodup 3) (fun v => (hf.2 v).trans (mem_vertices _ _).symm)
    have he : (vertices 3).map encode = ParityTorus.vertices := by decide +kernel
    refine ⟨l.map encode,he ▸ hp.map _,orig_legal_iff.mpr ?_⟩
    exact legal_map_on encode (ok := fun v : Vertex => v.1 < 3)
      adj_three_encode (patternThree_lookup p) (by simp) (fun _ hv => (hf.2 _).mp hv) hl
  · rintro ⟨l,hperm,hl⟩
    have he : ParityTorus.vertices.map decode = vertices 3 := by decide +kernel
    have hp : (l.map decode).Perm (vertices 3) := he ▸ hperm.map _
    have hf : FullOrder 3 (l.map decode) :=
      ⟨hp.nodup_iff.mpr (vertices_nodup _),fun v => hp.mem_iff.trans (mem_vertices _ _)⟩
    refine ⟨_,hf,legal_map_on decode (ok := fun n : Nat => n < 9) ?_ ?_ (by simp) ?_ (orig_legal_iff.mp hl)⟩
    · intro v w hv hw
      have hv' : (decode v).1 < 3 := by change v/3<3; omega
      have hw' : (decode w).1 < 3 := by change w/3<3; omega
      simpa only [encode_decode] using (adj_three_encode (decode v) (decode w) hv' hw').symm
    · intro v hv
      have hv' : (decode v).1 < 3 := by change v/3<3; omega
      simpa only [encode_decode] using (patternThree_lookup p (decode v) hv').symm
    · intro v hv
      exact List.mem_range.mp (hperm.mem_iff.mp hv)

theorem evenSet_three_encode (p : Vertex → Bool) :
    (evenSet 3 p).map encode = ParityTorus.evenVertices (patternThree p) := by
  have he : ParityTorus.vertices = (vertices 3).map encode := by decide +kernel
  unfold evenSet ParityTorus.evenVertices
  rw [he,List.filter_map]
  congr 1

theorem pair_iff_even_length (q : Nat) (p : Vertex → Bool) :
    EvenPair q p ↔ 2 ≤ (evenSet q p).length := by
  constructor
  · rintro ⟨a,b,ha,hb,hab,hpa,hpb⟩
    have ha' := mem_evenSet.mpr ⟨ha,hpa⟩
    have hb' := mem_evenSet.mpr ⟨hb,hpb⟩
    cases he : evenSet q p with
    | nil => rw [he] at ha'; contradiction
    | cons x t =>
      cases t with
      | nil =>
        simp [he] at ha' hb'
        exact (hab (ha'.trans hb'.symm)).elim
      | cons y t => simp
  · intro h
    have hnd := evenSet_nodup q p
    match he : evenSet q p with
    | [] => simp [he] at h
    | [a] => simp [he] at h
    | a::b::t =>
      have ha : a ∈ evenSet q p := by simp [he]
      have hb : b ∈ evenSet q p := by simp [he]
      obtain ⟨ha₁,ha₂⟩ := mem_evenSet.mp ha
      obtain ⟨hb₁,hb₂⟩ := mem_evenSet.mp hb
      rw [he] at hnd
      have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
      exact ⟨a,b,ha₁,hb₁,hab,ha₂,hb₂⟩

/-- Unified classification for the original problem, for every q≥3.
The exception predicate lists exactly the six whole rows or columns
when q=3; there are no exceptions for any other q. -/
theorem all_sizes (q : Nat) (hq : 3 ≤ q) (p : Vertex → Bool) :
    (∃ l, FullOrder q l ∧ Legal (Adj q) p [] l) ↔
      (vertices q).countP p % 2 = 0 ∧ EvenPair q p ∧
      ¬(q = 3 ∧ ParityTorus.evenVertices (patternThree p) ∈ ParityTorus.lineTriples) := by
  by_cases hh : q=3
  · subst q
    rw [three_legal_bridge,ParityTorus.torus_three_iff _ (by simp [patternThree,vertices_length]),
      pair_iff_even_length, ← evenSet_three_encode]
    simp [patternThree,List.countP_map]
  · have hq₄ : 4 ≤ q := by omega
    rw [torus_classification q hq₄]
    simp [hh]

#print axioms all_sizes
end ParityOrientation.TorusCoordinates
