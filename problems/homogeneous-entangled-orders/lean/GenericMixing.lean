import CantorMixing

noncomputable section
open Set Filter Function Topology TopologicalSpace
open scoped BigOperators Cardinal Ordinal Pointwise

namespace HomogeneousEntanglement

/-- Open dense relations have open dense sections on a residual set of parameters. -/
theorem residual_sections {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] {D : Set (X × Y)} (ho : IsOpen D) (hd : Dense D) :
    {x : X | IsOpen ((fun y : Y => (x,y)) ⁻¹' D) ∧ Dense ((fun y : Y => (x,y)) ⁻¹' D)}
      ∈ residual X := by
  classical
  let W := {U ∈ countableBasis Y | U.Nonempty}
  have hW : W.Countable := (countable_countableBasis Y).mono (fun _ h => h.1)
  let A : W → Set X := fun U => Prod.fst '' (D ∩ (univ ×ˢ U.val))
  have hAo (U : W) : IsOpen (A U) :=
    isOpenMap_fst _ (ho.inter (isOpen_univ.prod ((isBasis_countableBasis Y).isOpen U.property.1)))
  have hAd (U : W) : Dense (A U) := by
    rw [dense_iff_inter_open]
    intro V hv hvne
    obtain ⟨⟨x,y⟩,hxy,hD⟩ := (dense_iff_inter_open.mp hd) (V ×ˢ U.val)
      (hv.prod ((isBasis_countableBasis Y).isOpen U.property.1)) (hvne.prod U.property.2)
    exact ⟨x,hxy.1,⟨(x,y),⟨hD,mem_univ _,hxy.2⟩,rfl⟩⟩
  have : Countable W := hW
  have hr : (⋂ U : W, A U) ∈ residual X := by
    rw [countable_iInter_mem]
    exact fun U => residual_of_dense_open (hAo U) (hAd U)
  apply Filter.mem_of_superset hr
  intro x hx
  refine ⟨ho.preimage (continuous_const.prodMk continuous_id),?_⟩
  rw [dense_iff_inter_open]
  intro V hv hvne
  obtain ⟨y,hy⟩ := hvne
  obtain ⟨U,hU,hyU,hUV⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hy hv
  let U' : W := ⟨U,hU,⟨y,hyU⟩⟩
  obtain ⟨⟨x',z⟩,hz,hxx⟩ := mem_iInter.mp hx U'
  exact ⟨z,hUV hz.2.2, by simpa [← hxx] using hz.1⟩

def codedBox {d m : ℕ} (w : Fin d → Fin m → Bit) : Set (Tup d) :=
  {b | ∀ j (k : Fin m), b j k=w j k}

def boxCenter {d m : ℕ} (w : Fin d → Fin m → Bit) : Tup d :=
  fun j k => if h : k<m then w j ⟨k,h⟩ else 0

theorem codedBox_eq {d m} (w : Fin d → Fin m → Bit) : codedBox w=box (boxCenter w) m := by
  ext b
  constructor
  · intro h j k hk
    rw [boxCenter,dite_eq_left hk]
    exact h j ⟨k,hk⟩
  · intro h j k
    have he := h j k k.isLt
    simpa [boxCenter] using he

theorem codedBox_open {d m} (w : Fin d → Fin m → Bit) : IsOpen (codedBox w) :=
  codedBox_eq w ▸ box_open _ _

theorem codedBox_nonempty {d m} (w : Fin d → Fin m → Bit) : (codedBox w).Nonempty := by
  rw [codedBox_eq]
  exact ⟨_,self_box _ _⟩

theorem box_coded {d} (x : Tup d) (m : ℕ) : box x m=codedBox (fun j (k : Fin m) => x j k) := by
  ext b
  constructor
  · exact fun h j k => h j k k.isLt
  · exact fun h j k hk => h j ⟨k,hk⟩

/-- All finite choices in the mixing lemma form a genuinely countable type. -/
structure MixCode where
  r : ℕ
  d : ℕ
  n : ℕ
  m : ℕ
  u : Fin n → Fin r → Bit
  v : Fin n → Fin d → Bit
  eps : Fin n → Bit
  w : Fin d → Fin m → Bit

def MixCode.encoding : MixCode → Σ r d n m : ℕ,
    (Fin n → Fin r → Bit) × (Fin n → Fin d → Bit) × (Fin n → Bit) × (Fin d → Fin m → Bit) :=
  fun c => ⟨c.r,c.d,c.n,c.m,c.u,c.v,c.eps,c.w⟩

def MixCode.decode : (Σ r d n m : ℕ,
    (Fin n → Fin r → Bit) × (Fin n → Fin d → Bit) × (Fin n → Bit) × (Fin d → Fin m → Bit)) → MixCode :=
  fun ⟨r,d,n,m,u,v,e,w⟩ => ⟨r,d,n,m,u,v,e,w⟩

instance : Countable MixCode :=
  (show LeftInverse MixCode.decode MixCode.encoding from fun c => by cases c; rfl).injective.countable

def MixCode.Valid (c : MixCode) : Prop :=
  Injective (fun i => (c.u i,c.v i)) ∧ ∀ i, ∃ j, c.v i j=1

def MixCode.req (c : MixCode) : Set (Par × Tup c.r) := by
  classical
  exact if c.Valid then good c.u c.v (codedBox c.w) c.eps else univ

theorem MixCode.req_open (c : MixCode) : IsOpen c.req := by
  unfold MixCode.req
  split
  · exact good_open _ _ _ _
  · exact isOpen_univ

theorem MixCode.req_dense (c : MixCode) : Dense c.req := by
  unfold MixCode.req
  split
  next h => exact good_dense _ _ (codedBox_open _) (codedBox_nonempty _) _ h.1 h.2
  · exact dense_univ

def MixCode.section (c : MixCode) (s : Par) : Set (Tup c.r) :=
  (fun a => (s,a)) ⁻¹' c.req

/-- Having both bits arbitrarily late excludes every endpoint of the Cantor order. -/
def NonEndpoint (x : K) : Prop := ∀ (b : Bit) (m : ℕ), ∃ n≥m, x n=b

def farBit (b : Bit) (m : ℕ) : Set Par :=
  {s | ∃ n≥m, treeMap s 0 n=b}

theorem farBit_open (b : Bit) (m : ℕ) : IsOpen (farBit b m) := by
  have he : farBit b m = ⋃ n : {n : ℕ // m≤n}, {s : Par | s (PiNat.res (0:K) n)=b} := by
    ext s
    simp [farBit,treeMap]
  rw [he]
  exact isOpen_iUnion fun n => (isOpen_discrete (s := {b})).preimage
    (show Continuous (fun s : Par => s (PiNat.res (0:K) n)) from continuous_apply _)

theorem farBit_dense (b : Bit) (m : ℕ) : Dense (farBit b m) := by
  classical
  rw [dense_iff_inter_open]
  intro U ho hne
  obtain ⟨s,hs⟩ := hne
  obtain ⟨I,u,hu,hsub⟩ := isOpen_pi_iff.mp ho s hs
  let n := max m (I.sup List.length + 1)
  let w := PiNat.res (0:K) n
  have hn : m≤n := le_max_left _ _
  have hw : w∉I := by
    intro h
    have hh : w.length≤I.sup List.length := Finset.le_sup h
    rw [PiNat.res_length] at hh
    dsimp [n] at hh
    omega
  let t := Function.update s w b
  refine ⟨t,hsub ?_,⟨n,hn,?_⟩⟩
  · intro p hp
    have hne : p≠w := by
      rintro rfl
      exact hw hp
    simpa [t,Function.update_of_ne hne] using (hu p hp).2
  · change (0:Bit)+t w=b
    simp [t]

/-- A single genuine prefix-tree homeomorphism meets every finite mixing test
on an open dense set of root parameters, and avoids endpoints at zero. -/
theorem exists_mixing_parameter :
    ∃ s : Par, NonEndpoint (treeMap s 0) ∧
      ∀ c : MixCode, IsOpen (c.section s) ∧ Dense (c.section s) := by
  have hmix (c : MixCode) :
      {s : Par | IsOpen (c.section s) ∧ Dense (c.section s)} ∈ residual Par :=
    residual_sections (D := c.req) c.req_open c.req_dense
  have hmix' : (⋂ c : MixCode, {s : Par | IsOpen (c.section s) ∧ Dense (c.section s)}) ∈ residual Par := by
    rw [countable_iInter_mem]
    exact hmix
  have hbit : (⋂ b : Bit, ⋂ m : ℕ, farBit b m) ∈ residual Par := by
    rw [countable_iInter_mem]
    intro b
    rw [countable_iInter_mem]
    exact fun m => residual_of_dense_open (farBit_open _ _) (farBit_dense _ _)
  obtain ⟨s,hs,ht⟩ := (dense_of_mem_residual (inter_mem hbit hmix')).nonempty
  exact ⟨s,fun b m => mem_iInter.mp (mem_iInter.mp hs b) m, mem_iInter.mp ht⟩

#print axioms exists_mixing_parameter

end HomogeneousEntanglement
