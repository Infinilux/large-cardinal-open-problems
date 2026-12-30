import CantorPrefix

noncomputable section
open Set Filter Function Topology TopologicalSpace
open scoped BigOperators Cardinal Ordinal Pointwise

namespace HomogeneousEntanglement

def form {r d : ℕ} (u : Fin r → Bit) (v : Fin d → Bit) (a : Tup r) (b : Tup d) : K :=
  fun k => (∑ j, u j * a j k) + ∑ j, v j * b j k

theorem form_continuous {r d : ℕ} (u : Fin r → Bit) (v : Fin d → Bit) :
    Continuous (fun z : Tup r × Tup d => form u v z.1 z.2) := by
  apply continuous_pi
  intro k
  change Continuous (fun z : Tup r × Tup d => (∑ j, u j * z.1 j k) + ∑ j, v j * z.2 j k)
  let F : (Fin r → Bit) × (Fin d → Bit) → Bit :=
    fun z => (∑ j, u j*z.1 j) + ∑ j, v j*z.2 j
  have hF : Continuous F := continuous_of_discreteTopology
  have ha : Continuous (fun z : Tup r × Tup d => fun j : Fin r => z.1 j k) :=
    continuous_pi (fun j => (show Continuous (fun x : K => x k) from continuous_apply k).comp
      ((show Continuous (fun a : Tup r => a j) from continuous_apply j).comp continuous_fst))
  have hb : Continuous (fun z : Tup r × Tup d => fun j : Fin d => z.2 j k) :=
    continuous_pi (fun j => (show Continuous (fun x : K => x k) from continuous_apply k).comp
      ((show Continuous (fun a : Tup d => a j) from continuous_apply j).comp continuous_snd))
  exact hF.comp (ha.prodMk hb)

def sign (e : Bit) (x y : K) : Prop := if e=0 then lexLT x y else lexLT y x

theorem sign_open (e : Bit) : IsOpen {z : K × K | sign e z.1 z.2} := by
  by_cases h : e=0
  · simpa [sign,h] using isOpen_lex
  · have := isOpen_lex.preimage (continuous_snd.prodMk continuous_fst : Continuous (Prod.swap : K × K → K × K))
    simpa [sign,h] using this

def good {r d n : ℕ} (u : Fin n → Fin r → Bit) (v : Fin n → Fin d → Bit)
    (U : Set (Tup d)) (eps : Fin n → Bit) : Set (Par × Tup r) :=
  {z | ∃ b∈U, ∃ c∈U, ∀ i, sign (eps i)
    (treeMap z.1 (form (u i) (v i) z.2 b))
    (treeMap z.1 (form (u i) (v i) z.2 c))}

theorem good_open {r d n} (u : Fin n → Fin r → Bit) (v : Fin n → Fin d → Bit)
    (U : Set (Tup d)) (eps : Fin n → Bit) : IsOpen (good u v U eps) := by
  classical
  have he : good u v U eps =
    ⋃ b : U, ⋃ c : U, ⋂ i : Fin n, {z : Par × Tup r |
      sign (eps i) (treeMap z.1 (form (u i) (v i) z.2 b))
        (treeMap z.1 (form (u i) (v i) z.2 c))} := by
    ext z
    simp [good]
  rw [he]
  apply isOpen_iUnion
  intro b
  apply isOpen_iUnion
  intro c
  apply isOpen_iInter_of_finite
  intro i
  have hb : Continuous (fun z : Par × Tup r => treeMap z.1 (form (u i) (v i) z.2 b)) :=
    treeMap_continuous.comp (continuous_fst.prodMk ((form_continuous _ _).comp (continuous_snd.prodMk continuous_const)))
  have hc : Continuous (fun z : Par × Tup r => treeMap z.1 (form (u i) (v i) z.2 c)) :=
    treeMap_continuous.comp (continuous_fst.prodMk ((form_continuous _ _).comp (continuous_snd.prodMk continuous_const)))
  exact (sign_open (eps i)).preimage (hb.prodMk hc)

/-- Prescribe fresh one-hot coordinates, leaving every coordinate below N unchanged. -/
def encode {q : ℕ} (base : Tup q) (N start : ℕ) : Tup q :=
  fun j k => if k<N then base j k else if k=N+start+j then 1 else 0

theorem encode_mem {q} (base : Tup q) {N start m : ℕ} (hm : m ≤ N) :
    encode base N start ∈ box base m := by
  intro j k hk
  simp [encode,hk.trans_le hm]

theorem encode_own {q} (base : Tup q) (N start : ℕ) (j l : Fin q) :
    encode base N start j (N+start+l) = if j=l then 1 else 0 := by
  simp only [encode]
  have h : ¬N+start+(l:ℕ)<N := by omega
  rw [ite_eq_right h]
  have : N+start+(l:ℕ)=N+start+(j:ℕ) ↔ j=l := by
    constructor
    · intro hh
      apply Fin.ext
      omega
    · rintro rfl
      rfl
  simp only [this]

theorem form_encode_root {r d} (a₀ : Tup r) (b₀ : Tup d) (N : ℕ)
    (u : Fin r → Bit) (v : Fin d → Bit) (j : Fin r) :
    form u v (encode a₀ N 0) (encode b₀ N r) (N+j)=u j := by
  have hb (l : Fin d) : encode b₀ N r l (N+j)=0 := by
    unfold encode
    rw [ite_eq_right (by omega), ite_eq_right (by have := j.isLt; omega)]
  have ha (l : Fin r) : encode a₀ N 0 l (N+j)=if l=j then 1 else 0 := by
    simpa using encode_own a₀ N 0 l j
  simp [form,hb,ha,Finset.mem_univ]

theorem form_encode_moving {r d} (a₀ : Tup r) (b₀ : Tup d) (N : ℕ)
    (u : Fin r → Bit) (v : Fin d → Bit) (j : Fin d) :
    form u v (encode a₀ N 0) (encode b₀ N r) (N+r+j)=v j := by
  have ha (l : Fin r) : encode a₀ N 0 l (N+r+j)=0 := by
    unfold encode
    rw [ite_eq_right (by omega), ite_eq_right (by have := l.isLt; omega)]
  have hb (l : Fin d) := encode_own b₀ N r l j
  simp [form,ha,hb,Finset.mem_univ]

/-- Changing one fresh coordinate for each moving variable preserves all earlier bits. -/
def move {d : ℕ} (b : Tup d) (m : ℕ) : Tup d :=
  fun j k => b j k + if k=m+j then 1 else 0

theorem move_before {d} (b : Tup d) (m : ℕ) (j : Fin d) {k : ℕ} (hk : k<m) :
    move b m j k = b j k := by
  simp [move,show k≠m+(j:ℕ) by omega]

theorem form_move_before {r d} (a : Tup r) (b : Tup d) (u : Fin r → Bit) (v : Fin d → Bit)
    (m : ℕ) {k : ℕ} (hk : k<m) :
    form u v a (move b m) k = form u v a b k := by
  simp [form, move_before _ _ _ hk]

theorem form_move_ne {r d} (a : Tup r) (b : Tup d) (u : Fin r → Bit) (v : Fin d → Bit)
    (m : ℕ) (j : Fin d) (hv : v j=1) :
    form u v a (move b m) ≠ form u v a b := by
  intro he
  have hj (l : Fin d) : (if m+(j:ℕ)=m+(l:ℕ) then (1:Bit) else 0) = if l=j then 1 else 0 := by
    have : m+(j:ℕ)=m+(l:ℕ) ↔ l=j := by
      constructor
      · intro h
        apply Fin.ext
        omega
      · rintro rfl
        rfl
    simp only [this]
  have he' := congrFun he (m+j)
  simp only [form,move,mul_add,Finset.sum_add_distrib,hj] at he'
  have hs : (∑ l : Fin d, v l * if l=j then 1 else 0) = 1 := by simp [hv]
  rw [hs,← add_assoc] at he'
  exact one_ne_zero (add_left_cancel (he'.trans (add_zero _).symm))

/-- The finite local mixing requirement on the product of the tree parameter
space and the root tuples is genuinely dense. -/
theorem good_dense {r d n} (u : Fin n → Fin r → Bit) (v : Fin n → Fin d → Bit)
    {U : Set (Tup d)} (hU : IsOpen U) (hUne : U.Nonempty) (eps : Fin n → Bit)
    (huniq : Injective (fun i => (u i,v i))) (hmov : ∀ i, ∃ j, v i j=1) :
    Dense (good u v U eps) := by
  classical
  rw [dense_iff_inter_open]
  intro W hW hWne
  obtain ⟨⟨s₀,a₀⟩,hw⟩ := hWne
  obtain ⟨S,V,hS,hV,hs₀,ha₀,hSV⟩ := isOpen_prod_iff.mp hW s₀ a₀ hw
  obtain ⟨I,ss,hss,hI⟩ := isOpen_pi_iff.mp hS s₀ hs₀
  obtain ⟨ma,hma⟩ := exists_box hV ha₀
  obtain ⟨b₀,hb₀⟩ := hUne
  obtain ⟨mb,hmb⟩ := exists_box hU hb₀
  let N := max (max ma mb) (I.sup List.length + 1)
  let m := N+r+d
  let a := encode a₀ N 0
  let b := encode b₀ N r
  let c := move b m
  have hNma : ma≤N := by dsimp[N]; omega
  have hNmb : mb≤N := by dsimp[N]; omega
  have hma' : a∈V := hma (encode_mem _ hNma)
  have hmb' : b∈U := hmb (encode_mem _ hNmb)
  have hmc' : c∈U := by
    apply hmb
    intro j k hk
    change move b m j k = b₀ j k
    rw [move_before _ _ _ (show k<m by dsimp[m]; omega)]
    exact encode_mem (start := r) b₀ hNmb j k hk
  let X : Fin n → K := fun i => form (u i) (v i) a b
  let Y : Fin n → K := fun i => form (u i) (v i) a c
  have hne (i : Fin n) : X i ≠ Y i := by
    obtain ⟨j,hj⟩ := hmov i
    exact Ne.symm (form_move_ne a b (u i) (v i) m j hj)
  let k : Fin n → ℕ := fun i => PiNat.firstDiff (X i) (Y i)
  have hkm (i : Fin n) : m≤k i := by
    by_contra! h
    exact PiNat.apply_firstDiff_ne (hne i) (form_move_before a b (u i) (v i) m h).symm
  let w : Fin n → List Bit := fun i => PiNat.res (X i) (k i)
  have hwlen (i : Fin n) : (w i).length=k i := PiNat.res_length _ _
  have hwi : Injective w := by
    intro i j hij
    have hkj : k i=k j := by
      rw [← hwlen i, ← hwlen j,hij]
    have hres : PiNat.res (X i) (k i)=PiNat.res (X j) (k i) := by
      change w i=_
      rw [hkj]; exact hij
    have hpre := PiNat.res_eq_res.mp hres
    apply huniq
    apply Prod.ext
    · funext l
      have hl : N+(l:ℕ)<k i := by have := l.isLt; have := hkm i; dsimp[m] at *; omega
      have he := hpre hl
      change form (u i) (v i) a b (N+l)=form (u j) (v j) a b (N+l) at he
      simpa only [a,b,form_encode_root] using he
    · funext l
      have hl : N+r+(l:ℕ)<k i := by have := l.isLt; have := hkm i; dsimp[m] at *; omega
      have he := hpre hl
      change form (u i) (v i) a b (N+r+l)=form (u j) (v j) a b (N+r+l) at he
      simpa only [a,b,form_encode_moving] using he
  let s : Par := fun p => if hp : ∃ i, w i=p then
    eps hp.choose + X hp.choose (k hp.choose) else s₀ p
  have hs (i : Fin n) : s (w i)=eps i+X i (k i) := by
    unfold s
    split
    next h =>
      have he := hwi h.choose_spec
      rw [he]
    next h => exact False.elim (h ⟨i,rfl⟩)
  have hS' : s∈S := by
    apply hI
    intro p hp
    have hnot : ¬∃ i, w i=p := by
      rintro ⟨i,hi⟩
      have hlen : p.length ≤ I.sup List.length := Finset.le_sup hp
      rw [← hi,hwlen] at hlen
      have hki := hkm i
      dsimp [m,N] at hki
      omega
    have he : s p = s₀ p := dite_eq_right hnot
    rw [he]
    exact (hss p hp).2
  refine ⟨(s,a), hSV ⟨hS',hma'⟩, ⟨b,hmb',c,hmc',?_⟩⟩
  intro i
  have hp : ∀ j<k i,X i j=Y i j := fun j hj => PiNat.apply_eq_of_lt_firstDiff hj
  have hres : PiNat.res (X i) (k i)=PiNat.res (Y i) (k i) := PiNat.res_eq_res.mpr hp
  have hd : X i (k i)≠Y i (k i) := PiNat.apply_firstDiff_ne (hne i)
  change sign (eps i) (treeMap s (X i)) (treeMap s (Y i))
  have hsw : s (PiNat.res (X i) (k i))=eps i+X i (k i) := hs i
  rcases bit_cases (eps i) with he|he
  · simp only [sign,he]
    apply treeMap_first_sign hp
    · rw [hsw,he,zero_add,bit_add_self]
    · rw [hsw,he,zero_add]
      rcases (bit_ne_iff _ _).mp hd with ⟨hx,hy⟩|⟨hx,hy⟩ <;> rw [hx,hy] <;> decide
  · have h10 : (1:Bit)≠0 := one_ne_zero
    simp only [sign,he,ite_eq_right h10]
    apply treeMap_first_sign (fun j hj => (hp j hj).symm)
    · rw [← hres,hsw,he]
      rcases (bit_ne_iff _ _).mp hd with ⟨hx,hy⟩|⟨hx,hy⟩ <;> rw [hx,hy] <;> decide
    · rw [← hres,hsw,he]
      rcases bit_cases (X i (k i)) with hx|hx <;> rw [hx] <;> decide

#print axioms good_dense

end HomogeneousEntanglement
