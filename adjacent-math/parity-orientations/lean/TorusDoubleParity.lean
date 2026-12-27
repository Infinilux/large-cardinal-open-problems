import TorusNecessary

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates

def TwoHoleOrder (q : Nat) (a b : Vertex) (l : List Vertex) : Prop :=
  l.Nodup ∧ ∀ x : Vertex, x ∈ l ↔ x.1 < q ∧ x ≠ a ∧ x ≠ b

theorem add_second_hole {q : Nat} {a b : Vertex} (hab : a ≠ b) (hb : b.1 < q)
    {l : List Vertex} (h : TwoHoleOrder q a b l) : HoleOrder q a (b::l) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hh => ((h.2 b).mp hh).2.2 rfl,h.1⟩,?_⟩
  intro x
  rw [List.mem_cons,h.2]
  by_cases hh : x = b
  · simp [hh,hb,Ne.symm hab]
  · simp [hh]

theorem restored_count {q : Nat} {a b : Vertex} {l : List Vertex}
    (hq : 4 ≤ q) (ha : a.1 < q) (hb : b.1 < q) (hab : a ≠ b)
    (hno : Adj q a b = false)
    (h : TwoHoleOrder q a b l) :
    l.countP (fun x => Adj q x a) = 4 ∧ l.countP (fun x => Adj q x b) = 4 := by
  have hfull := prependFull ha (add_second_hole hab hb h)
  have h₁ := torusDegree hq hfull ha
  have h₂ := torusDegree hq hfull hb
  have h₃ : Adj q b a = false := (adjSymm q b a).trans hno
  simp [torus_loopless hq,hno,h₃] at h₁ h₂
  have he (z : Vertex) : (fun x => Adj q x z) = Adj q z :=
    funext (fun x => adjSymm q x z)
  simpa only [he] using And.intro h₁ h₂

/-- Once the residual two-hole torus is dual-critical, no further
orientation-theoretic assumption is needed to solve the odd target.
The two nonadjacent even vertices are prepended and the constraints at
their neighbors are toggled, including cancellation at common neighbors. -/
theorem odd_from_dual_residual (n : Nat) {p : Vertex → Bool} {a b : Vertex}
    (ha : a.1 < 5+2*n) (hb : b.1 < 5+2*n) (hab : a ≠ b)
    (hno : Adj (5+2*n) a b = false)
    (hp : (vertices (5+2*n)).countP p % 2 = 0)
    (hpa : p a = false) (hpb : p b = false)
    (hex : ∃ l, TwoHoleOrder (5+2*n) a b l ∧ Dual (Adj (5+2*n)) l) :
    ∃ l, FullOrder (5+2*n) l ∧ Legal (Adj (5+2*n)) p [] l := by
  let q := 5+2*n
  have hq : 4 ≤ q := by omega
  obtain ⟨l,hcount,hd⟩ := hex
  have hf := prependFull ha (add_second_hole hab hb hcount)
  have hperm := perm_of_members hf.1 (vertices_nodup q)
    (fun v => (hf.2 v).trans (mem_vertices q v).symm)
  have hlen := hperm.length_eq
  rw [vertices_length] at hlen
  simp only [List.length_cons] at hlen
  have hm := dual_total_mod2 hd
  have ht : total (Adj q) [] l % 2 = 0 := by
    dsimp [q] at hlen hm ⊢
    omega
  have hp₁ := hperm.countP_eq p
  simp [hpa,hpb] at hp₁
  have hp₀ : l.countP p % 2 = 0 := by rw [hp₁]; exact hp
  obtain ⟨hdeg₁,hdeg₂⟩ := restored_count hq ha hb hab hno hcount
  let p₁ := toggled (Adj q) a p
  let p₂ := toggled (Adj q) b p₁
  have hcnt₁ := count_toggle (Adj q) a p l
  have hcnt₂ := count_toggle (Adj q) b p₁ l
  have h₁ : (l.countP p₁ + l.countP p) % 2 = 4 % 2 := by simpa only [p₁,hdeg₁] using hcnt₁
  have h₂ : (l.countP p₂ + l.countP p₁) % 2 = 4 % 2 := by simpa only [p₂,hdeg₂] using hcnt₂
  have hs : l.countP p₂ % 2 = total (Adj q) [] l % 2 := by omega
  obtain ⟨o,ho,hl⟩ := hd.flexible (adjSymm q) p₂ hs
  have hco : TwoHoleOrder q a b o := ⟨ho.nodup_iff.mpr hcount.1,fun x => ho.mem_iff.trans (hcount.2 x)⟩
  refine ⟨a::b::o,prependFull ha (add_second_hole hab hb hco),?_⟩
  have hbp : p₁ b = false := by
    unfold p₁ toggled
    rw [hpb,adjSymm q b a,hno]
    rfl
  have hrest : Legal (Adj q) p₁ [] (b :: o) :=
    ⟨by simpa using hbp.symm, legal_prepend_adjust hl⟩
  exact ⟨by simpa using hpa.symm,legal_prepend_adjust hrest⟩

#print axioms odd_from_dual_residual
end ParityOrientation.TorusCoordinates
