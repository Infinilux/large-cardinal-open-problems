import TorusEvenFinish

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates

def rowShift (a r : Fin 3) : Fin 3 :=
  ⟨(a.val + r.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem rowShift_injective (a : Fin 3) : Function.Injective (rowShift a) := by
  intro r s h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change (a.val+r.val)%3 = (a.val+s.val)%3 at hh
  omega

theorem rowShift_surjective (a : Fin 3) : Function.Surjective (rowShift a) := by
  intro r
  refine ⟨⟨(r.val+3-a.val)%3, Nat.mod_lt _ (by decide)⟩,?_⟩
  apply Fin.ext
  change (a.val+(r.val+3-a.val)%3)%3 = r.val
  have ha := a.isLt
  have hr := r.isLt
  omega

def shift (q : Nat) (a v : Vertex) : Vertex :=
  (rotateIndex q a.1 v.1, rowShift a.2 v.2)

theorem shift_injective {q : Nat} {a : Vertex} (ha : a.1 < q) :
    Function.Injective (shift q a) := by
  intro u v he
  exact Prod.ext (rotateIndex_injective ha (congrArg Prod.fst he))
    (rowShift_injective a.2 (congrArg Prod.snd he))

theorem shift_adj {q : Nat} {a : Vertex} (ha : a.1 < q) (v w : Vertex)
    (hv : v.1 < q) (hw : w.1 < q) :
    Adj q (shift q a v) (shift q a w) = Adj q v w := by
  rw [← rotate_adj ha v w hv hw]
  by_cases hr : v.2 = w.2
  · simp [shift,rotate,Adj,hr]
  · have hh : rowShift a.2 v.2 ≠ rowShift a.2 w.2 := fun h => hr (rowShift_injective a.2 h)
    simp [shift,rotate,Adj,hr,hh]

theorem shift_full {q : Nat} {a : Vertex} {l : List Vertex} (ha : a.1 < q)
    (h : FullOrder q l) : FullOrder q (l.map (shift q a)) := by
  refine ⟨map_nodup _ (shift_injective ha) h.1, ?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact (rotateIndex_range ha).mpr ((h.2 u).mp hu)
  · intro hv
    obtain ⟨i,hi,he⟩ := rotateIndex_surj_on ha hv
    obtain ⟨r,hr⟩ := rowShift_surjective a.2 v.2
    exact List.mem_map.mpr ⟨(i,r),(h.2 _).mpr hi,Prod.ext he hr⟩

theorem shift_origin {q : Nat} {a : Vertex} (ha : a.1 < q) :
    shift q a evenHole = a := by
  apply Prod.ext
  · have hq : 0 < q := by omega
    simp [shift,evenHole,rotateIndex,ha,hq]
  · apply Fin.ext
    simp [shift,evenHole,rowShift,Nat.mod_eq_of_lt a.2.isLt]

/-- Full even-q sufficiency for arbitrary prescribed parities: the odd
set has even size and at least one even vertex exists. Since q is even,
under the parity condition one even vertex is equivalent to at least two. -/
theorem even_sufficiency (n : Nat) (p : Vertex → Bool)
    (hp : (vertices (4+2*n)).countP p % 2 = 0)
    (he : ∃ a : Vertex, a.1 < 4+2*n ∧ p a = false) :
    ∃ l, FullOrder (4+2*n) l ∧ Legal (Adj (4+2*n)) p [] l := by
  let q := 4+2*n
  obtain ⟨a,ha,ha₀⟩ := he
  let p₀ : Vertex → Bool := p ∘ shift q a
  have hv : FullOrder q (vertices q) := ⟨vertices_nodup q,mem_vertices q⟩
  have hm := shift_full ha hv
  have hp' := perm_of_members hm.1 hv.1 (fun v => (hm.2 v).trans (hv.2 v).symm)
  have hpar : (vertices q).countP p₀ % 2 = 0 := by
    unfold p₀
    rw [← List.countP_map,hp'.countP_eq]
    exact hp
  have hroot : p₀ evenHole = false := by
    change p (shift q a evenHole) = false
    rw [shift_origin (q := q) ha]
    exact ha₀
  obtain ⟨l,hf,hl⟩ := even_with_even_origin n p₀ hpar hroot
  refine ⟨l.map (shift q a),shift_full ha hf,?_⟩
  exact legal_map_on (shift q a) (ok := fun v : Vertex => v.1 < q) (shift_adj ha)
    (fun _ _ => rfl) (by simp) (fun v hv => (hf.2 _).mp hv) hl

#print axioms even_sufficiency
end ParityOrientation.TorusCoordinates
