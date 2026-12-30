import UltrafilterPointProduct
import FiniteLayerFilterInterval
import KatetovDoubleFilterCorrespondence

/-! The principal-ideal layer construction on a genuine finite product of
one-point ultrafilter spaces. Every abstract layer condition is verified. -/
namespace FiniteOpenFilterLattices
open Set Filter Cardinal AscendingOpenFilters
open scoped Topology Cardinal
universe u v

variable {n : ℕ} {A : Fin n → Type u} (U : ∀ i, Ultrafilter (A i))
variable {P : Type v} [PartialOrder P] (e : P ≃ Fin n)

def coordSet (p : P) : Set (Fin n) := {i | e.symm i≤p}

theorem coordSet_nonempty (p : P) : (coordSet e p).Nonempty :=
  ⟨e p,by simp [coordSet]⟩

theorem coordSet_subset_iff (p q : P) :
    coordSet e p⊆coordSet e q ↔ p≤q := by
  constructor
  · intro h
    have hp : e p∈coordSet e p := by simp [coordSet]
    simpa [coordSet] using h hp
  · exact fun h i hi => hi.trans h

def support (x : ProductSpace U) : Set (Fin n) := {i | x i≠Point.root (U i)}

@[simp] theorem support_root : support U (productRoot U)=∅ := by
  ext i
  simp [support,productRoot]

abbrev LayerSpace := {x : ProductSpace U // x=productRoot U ∨ ∃ p : P,support U x=coordSet e p}

def layerRoot : LayerSpace U e := ⟨productRoot U,Or.inl rfl⟩

def D (p : P) : Set (LayerSpace U e) := {x | support U x.val=coordSet e p}

theorem layer_root_out (p : P) : layerRoot U e∉D U e p := by
  intro h
  change support U (productRoot U)=coordSet e p at h
  rw [support_root] at h
  exact (coordSet_nonempty e p).ne_empty h.symm

theorem layer_unique {p q : P} {x : LayerSpace U e} (hp : x∈D U e p) (hq : x∈D U e q) :
    p=q := by
  have he : coordSet e p=coordSet e q := hp.symm.trans hq
  exact le_antisymm ((coordSet_subset_iff e p q).mp he.le) ((coordSet_subset_iff e q p).mp he.ge)

theorem layer_covers (x : LayerSpace U e) (hx : x≠layerRoot U e) : ∃ p,x∈D U e p := by
  rcases x.property with h|h
  · exact False.elim (hx (Subtype.ext h))
  · exact h

theorem layer_root_basis {G : Set (LayerSpace U e)} (hG : IsOpen G)
    (hr : layerRoot U e∈G) :
    ∃ C : ∀ i, Set (A i), (∀ i,C i∈U i) ∧ (Subtype.val ⁻¹' rootBox U C : Set (LayerSpace U e))⊆G := by
  obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp hG
  have hrW : productRoot U∈W := by
    rw [←he] at hr
    exact hr
  obtain ⟨C,hC,hsub⟩ := rootBox_basis U hW hrW
  refine ⟨C,hC,?_⟩
  rw [←he]
  exact Set.preimage_mono hsub

theorem layer_clopen_root_base [T2Space (LayerSpace U e)] :
    Doubled.ClopenRootBase (layerRoot U e) := by
  intro G hG hr
  obtain ⟨C,hC,hsub⟩ := layer_root_basis U e hG hr
  exact ⟨Subtype.val ⁻¹' rootBox U C,
    (rootBox_open U C hC).preimage continuous_subtype_val,
    (rootBox_clopen_compl U C).preimage continuous_subtype_val,
    rootBox_contains U C,hsub⟩

theorem layer_point_in_rootBox (C : ∀ i, Set (A i)) (hC : ∀ i,C i∈U i) (p : P) :
    ∃ x : LayerSpace U e, x.val∈rootBox U C ∧ x∈D U e p := by
  classical
  choose a ha using fun i => Filter.nonempty_of_mem (show C i∈(U i : Filter (A i)) from hC i)
  let x : ProductSpace U := fun i => if i∈coordSet e p then Point.isolated (U i) (a i) else Point.root (U i)
  have hx : support U x=coordSet e p := by
    ext i
    by_cases hi : i∈coordSet e p
    · simp [support,x,hi,Point.isolated_ne_root]
    · simp [support,x,hi]
  refine ⟨⟨x,Or.inr ⟨p,hx⟩⟩,?_ ,hx⟩
  intro i
  change x i∈Point.neigh (U i) (C i)
  by_cases hi : i∈coordSet e p
  · simpa [x,hi] using ha i
  · simp [x,hi,Point.root_mem_neigh]

theorem layer_root_meets (G : Set (LayerSpace U e)) (hG : IsOpen G)
    (hr : layerRoot U e∈G) (p : P) : (G∩D U e p).Nonempty := by
  obtain ⟨C,hC,hsub⟩ := layer_root_basis U e hG hr
  obtain ⟨x,hx,hxp⟩ := layer_point_in_rootBox U e C hC p
  exact ⟨x,hsub hx,hxp⟩

theorem layer_propagates (p q : P) (hpq : p≤q) (O : Set (LayerSpace U e))
    (hO : IsOpen O) (h : (O∩D U e p).Nonempty) : (O∩D U e q).Nonempty := by
  classical
  obtain ⟨x,hxO,hxp⟩ := h
  obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp hO
  have hxW : x.val∈W := by rw [←he] at hxO; exact hxO
  have hmem := hW.mem_nhds hxW
  rw [nhds_pi] at hmem
  obtain ⟨I,hI,R,hR,hsub⟩ := Filter.mem_pi.mp hmem
  choose V hVR hVopen hxV using fun i => mem_nhds_iff.mp (hR i)
  have hpSub := (coordSet_subset_iff e p q).mpr hpq
  have hxshape : support U x.val=coordSet e p := hxp
  have hxshape' : ∀ i, x.val i≠Point.root (U i) ↔ i∈coordSet e p :=
    fun i => Set.ext_iff.mp hxshape i
  have hchoose : ∀ i, ∃ y : Point (U i), y∈V i ∧
      (y≠Point.root (U i) ↔ i∈coordSet e q) := by
    intro i
    by_cases hp : i∈coordSet e p
    · exact ⟨x.val i,hxV i,iff_of_true ((hxshape' i).mpr hp) (hpSub hp)⟩
    · have hxroot : x.val i=Point.root (U i) := by
        by_contra hh
        exact hp ((hxshape' i).mp hh)
      by_cases hq : i∈coordSet e q
      · have hrV : Point.root (U i)∈V i := hxroot ▸ hxV i
        have hUV := (Point.isOpen_iff (U i) (V i)).mp (hVopen i) hrV
        obtain ⟨a,ha⟩ := Filter.nonempty_of_mem (show {a | Point.isolated (U i) a∈V i}∈(U i:Filter (A i)) from hUV)
        exact ⟨Point.isolated (U i) a,ha,iff_of_true (Point.isolated_ne_root (U i) a) hq⟩
      · exact ⟨x.val i,hxV i,iff_of_false (not_not.mpr hxroot) hq⟩
  choose y hy using hchoose
  have hyshape : support U y=coordSet e q := by ext i; exact (hy i).2
  let yy : LayerSpace U e := ⟨y,Or.inr ⟨q,hyshape⟩⟩
  refine ⟨yy,?_ ,hyshape⟩
  rw [←he]
  exact hsub (fun i _ => hVR i (hy i).1)

theorem principal_layer_open (p : P) :
    IsOpen {x : LayerSpace U e | coordSet e p⊆support U x.val} := by
  have he : {x : LayerSpace U e | coordSet e p⊆support U x.val} =
      ⋂ i : coordSet e p, (fun x : LayerSpace U e => x.val i.val) ⁻¹' ({Point.root (U i.val)}:Set (Point (U i.val)))ᶜ := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iInter.mpr fun i => hx i.property
    · intro hx i hi
      exact Set.mem_iInter.mp hx ⟨i,hi⟩
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    (Point.all_isolated_open (U i.val)).preimage ((continuous_apply i.val).comp continuous_subtype_val)

theorem layer_upset_open (S : Set P) (hS : IsUpperSet S) : IsOpen (canonical (D U e) S) := by
  have he : canonical (D U e) S =
      ⋃ p : S, {x : LayerSpace U e | coordSet e p.val⊆support U x.val} := by
    ext x
    constructor
    · rintro ⟨p,hp,hxp⟩
      exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,by change coordSet e p⊆support U x.val;rw [show support U x.val=coordSet e p from hxp]⟩
    · intro hx
      obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hx
      have hxr : x≠layerRoot U e := by
        intro he
        subst x
        obtain ⟨i,hi⟩ := coordSet_nonempty e p.val
        have hh := hp hi
        exact hh rfl
      obtain ⟨q,hq⟩ := layer_covers U e x hxr
      have hsub : coordSet e p.val⊆coordSet e q :=
        (show coordSet e p.val⊆support U x.val from hp).trans (le_of_eq hq)
      exact ⟨q,hS ((coordSet_subset_iff e p.val q).mp hsub) p.property,hq⟩
  rw [he]
  exact isOpen_iUnion fun p => principal_layer_open U e p.val

theorem layer_decision (hinf : ∀ i, ℵ₀≤#(A i)) (hinc : StrictMono (fun i => #(A i)))
    (hcomp : ∀ i, 0 < i.val → CardinalInterFilter (U i:Filter (A i)) (#(A i)))
    (p : P) (O : Set (LayerSpace U e)) :
    ∃ G : Set (LayerSpace U e), IsOpen G ∧ layerRoot U e∈G ∧
      (G∩D U e p⊆O ∨ G∩D U e p⊆Oᶜ) := by
  classical
  let V : ∀ i, Ultrafilter (Point (U i)) := fun i => Point.layerUltra (U i) (i∈coordSet e p)
  have hcard : ∀ i, #(Point (U i))=#(A i) := fun i => Point.cardinal_eq (U i) (hinf i)
  have hVcomp : ∀ i, 0 < i.val → CardinalInterFilter (V i:Filter (Point (U i))) (#(Point (U i))) := by
    intro i hi
    rw [hcard i]
    exact Point.layerUltra_complete (U i) _ _ (hcomp i hi)
  let B : Set (ProductSpace U) := Subtype.val '' O
  obtain ⟨R,hR,hRcase⟩ := rectangle_decision n (fun i => Point (U i)) V
    (fun i => (hcard i).symm ▸ hinf i) (fun i j hij => by change #(Point (U i)) < #(Point (U j)); rw [hcard i,hcard j]; exact hinc hij) hVcomp B
  let C : ∀ i, Set (A i) := fun i => if i∈coordSet e p then {a | Point.isolated (U i) a∈R i} else univ
  have hC : ∀ i,C i∈U i := by
    intro i
    by_cases hi : i∈coordSet e p
    · simp only [C,ite_eq_left hi]
      exact Point.layerUltra_true (U i) hi (hR i)
    · simp only [C,ite_eq_right hi]
      exact univ_mem
  let G : Set (LayerSpace U e) := Subtype.val ⁻¹' rootBox U C
  refine ⟨G,(rootBox_open U C hC).preimage continuous_subtype_val,rootBox_contains U C,?_⟩
  have hGR : ∀ x∈G∩D U e p,x.val∈rectangle R := by
    intro x hx i
    have hroot := hx.1 i
    have hxshape : x.val i≠Point.root (U i) ↔ i∈coordSet e p :=
      Set.ext_iff.mp hx.2 i
    by_cases hi : i∈coordSet e p
    · have hxr := hxshape.mpr hi
      have hex : ∃ a, x.val i=Point.isolated (U i) a := by
        apply Point.casesPoint (U i) (P:=fun z => z≠Point.root (U i) → ∃ a, z=Point.isolated (U i) a) ?_ ?_ (x.val i) hxr
        · intro hh; exact False.elim (hh rfl)
        · exact fun a _ => ⟨a,rfl⟩
      obtain ⟨a,ha⟩ := hex
      rw [ha] at hroot ⊢
      change Point.isolated (U i) a∈Point.neigh (U i) (C i) at hroot
      simpa only [Point.isolated_mem_neigh,C,ite_eq_left hi,Set.mem_ofPred_eq] using hroot
    · have hxroot : x.val i=Point.root (U i) := by
        by_contra hne; exact hi (hxshape.mp hne)
      rw [hxroot]
      exact Point.layerUltra_false (U i) hi (hR i)
  rcases hRcase with hpos|hneg
  · left
    intro x hx
    obtain ⟨y,hy,he⟩ := hpos (hGR x hx)
    exact (Subtype.ext he) ▸ hy
  · right
    intro x hx hO
    exact hneg (hGR x hx) ⟨x,hO,rfl⟩

theorem concrete_layer_axioms (hinf : ∀ i, ℵ₀≤#(A i)) (hinc : StrictMono (fun i => #(A i)))
    (hcomp : ∀ i, 0 < i.val → CardinalInterFilter (U i:Filter (A i)) (#(A i))) :
    LayerAxioms (layerRoot U e) (D U e) :=
  ⟨layer_root_out U e,layer_unique U e,layer_covers U e,layer_root_meets U e,
    layer_decision U e hinf hinc hcomp,layer_propagates U e,layer_upset_open U e⟩

theorem layer_hausdorff (hfree : ∀ i a, ({a}:Set (A i))ᶜ∈U i) : T2Space (LayerSpace U e) := by
  let _ : T2Space (ProductSpace U) := product_hausdorff U hfree
  infer_instance

end FiniteOpenFilterLattices
