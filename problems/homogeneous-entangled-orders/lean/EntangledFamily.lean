import DeltaSystem

noncomputable section
open Set Filter Function Topology TopologicalSpace
open scoped BigOperators Cardinal Ordinal Pointwise

namespace HomogeneousEntanglement
set_option maxHeartbeats 2000000

/-- Stronger than the source definition: the family need not have increasing
tuples, just injective tuples with disjoint coordinate sets. -/
def Entangled (E : Set K) : Prop :=
  ∀ (n : ℕ), 0<n → ∀ (A : Set (Tup n)), ¬A.Countable →
    (∀ t∈A, Injective t ∧ ∀ i, t i∈E) →
    A.Pairwise (fun t u => Disjoint (range t) (range u)) →
    ∀ eps : Fin n→Bit, ∃ t∈A, ∃ u∈A, t≠u ∧ ∀ i, sign (eps i) (t i) (u i)

theorem uncountable_ne {T : Type*} {M : Set T} (hM : ¬M.Countable) {t : T} :
    ∃ u∈M,u≠t := by
  by_contra! h
  exact hM ((countable_singleton t).mono (fun u hu => h u hu))

theorem weighted_sum {x : Index→K} (F S : Finset Index) {k : ℕ}
    (hF : F.card=k) (l : ℕ) :
    (∑ j : Fin k, (if F.orderEmbOfFin hF j∈S then 1 else 0 : Bit) *
      x (F.orderEmbOfFin hF j) l) = ∑ j∈F∩S,x j l := by
  classical
  let f : Index→Bit := fun j => if j∈S then x j l else 0
  have he : ∑ j : Fin k, (if F.orderEmbOfFin hF j∈S then 1 else 0 : Bit) *
      x (F.orderEmbOfFin hF j) l = ∑ j : Fin k, f (F.orderEmbOfFin hF j) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : F.orderEmbOfFin hF j∈S <;> simp [f,h]
  rw [he]
  have hm := Finset.sum_map (s := Finset.univ) (F.orderEmbOfFin hF).toEmbedding f
  rw [Finset.map_orderEmbOfFin_univ] at hm
  change (∑ j : Fin k, f ((F.orderEmbOfFin hF).toEmbedding j)) = _
  rw [← hm]
  simp only [f]
  rw [← Finset.sum_filter]
  congr 1

theorem weighted_form {x : Index→K} (R P S : Finset Index) {r d : ℕ}
    (hr : R.card=r) (hd : P.card=d) (hdis : Disjoint R P) (hsub : S⊆R∪P) :
    form (fun j : Fin r => if R.orderEmbOfFin hr j∈S then 1 else 0)
      (fun j : Fin d => if P.orderEmbOfFin hd j∈S then 1 else 0)
      (fun j => x (R.orderEmbOfFin hr j)) (fun j => x (P.orderEmbOfFin hd j))
      = ∑ j∈S,x j := by
  classical
  ext l
  change (∑ j : Fin r, _ * _) + (∑ j : Fin d, _ * _) = _
  rw [weighted_sum R S hr l,weighted_sum P S hd l]
  have hdis' : Disjoint (R∩S) (P∩S) := hdis.mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.sum_union hdis']
  have he : (R∩S) ∪ (P∩S)=S := by
    ext j
    constructor
    · simp only [Finset.mem_union, Finset.mem_inter]
      exact fun h => h.elim And.right And.right
    · intro hj
      rcases Finset.mem_union.mp (hsub hj) with h|h <;> simp [h,hj]
  rw [he]
  simp

/-- No countable initial segment of the index set can meet all the petals. -/
theorem exists_late_petal {T : Type*} {M : Set T} (hM : ¬M.Countable)
    (P : T→Finset Index) (hp : M.Pairwise (fun t u => Disjoint (P t) (P u))) (γ : Index) :
    ∃ t : T, t ∈ M ∧ ∀ i : Index, i ∈ P t → γ ≤ i := by
  classical
  let hit : Set.Iio γ → Set T := fun i => {t∈M | i.val∈P t}
  have hc (i : Set.Iio γ) : (hit i).Countable := by
    apply Set.Subsingleton.countable
    intro t ht u hu
    by_contra htu
    exact Finset.disjoint_left.mp (hp ht.1 hu.1 htu) ht.2 hu.2
  have hU : (⋃ i, hit i).Countable := Set.countable_iUnion hc
  by_contra! h
  apply hM
  apply hU.mono
  intro t ht
  obtain ⟨i,hi,hiγ⟩ := h t ht
  exact mem_iUnion.mpr ⟨⟨i,hiγ⟩,ht,hi⟩

/-- All finite entanglement patterns follow from the constructed generic sequence,
the actual Δ-system lemma and the genuine dense local comparison property. -/
theorem constructed_entangled (s : Par) (hs : ∀ c : MixCode, IsOpen (c.section s) ∧ Dense (c.section s))
    (enum : Index→DenseReq) (he : Surjective enum) (B : Set K) (hB : B.Countable)
    (visit : Index→CylinderCode) :
    let initial : MixCode→DenseReq := fun c => ⟨⟨c.r,c.section s⟩,hs c⟩
    let x := construct initial enum B hB visit
    Entangled (treeMap s '' finiteSums x) := by
  classical
  let initial : MixCode→DenseReq := fun c => ⟨⟨c.r,c.section s⟩,hs c⟩
  let x := construct initial enum B hB visit
  change Entangled (treeMap s '' finiteSums x)
  intro n hn A hA hAm hdA eps
  have hxmem (t : A) (i : Fin n) : ∃ F : Finset Index,
      treeMap s (∑ j∈F,x j)=t.val i := by
    obtain ⟨z,⟨F,rfl⟩,hz⟩ := (hAm t.val t.property).2 i
    exact ⟨F,hz⟩
  choose supp hsupp using hxmem
  let F : A→Finset Index := fun t => Finset.univ.biUnion (supp t)
  have hsub (t : A) (i : Fin n) : supp t i⊆F t := Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)
  have hUnc : ¬(univ : Set A).Countable := by
    intro h
    exact hA (by
      have h' : Countable A := Set.countable_univ_iff.mp h
      exact Set.to_countable _)
  obtain ⟨M,_,hM,R,hR⟩ := delta_system F univ hUnc
  have hRsub := delta_root_subset hM hR
  let P : A→Finset Index := fun t => F t \ R
  have hP := delta_petals_disjoint hR
  obtain ⟨d,hdM⟩ := uncountable_fiber hM (fun t => (P t).card)
  let M' : Set A := {t∈M | (P t).card=d}
  let r := R.card
  let root : Fin r→Index := R.orderEmbOfFin rfl
  obtain ⟨α₀,_⟩ := he (Classical.choice (inferInstance : Nonempty DenseReq))
  let petal : A→Fin d→Index := fun t =>
    if h : (P t).card=d then (P t).orderEmbOfFin h else fun _ => α₀
  have hpEq (t : A) (ht : t∈M') :
      petal t=(P t).orderEmbOfFin ht.2 := dite_eq_left ht.2
  let u' : A→Fin n→Fin r→Bit := fun t i j => if root j∈supp t i then 1 else 0
  let v' : A→Fin n→Fin d→Bit := fun t i j => if petal t j∈supp t i then 1 else 0
  obtain ⟨⟨u,v⟩,hM'⟩ := uncountable_fiber hdM (fun t => (u' t,v' t))
  let M'' : Set A := {t∈M' | (u' t,v' t)=(u,v)}
  change ¬M''.Countable at hM'
  let a : Tup r := fun j => x (root j)
  let bt : A→Tup d := fun t j => x (petal t j)
  have hRep (t : A) (ht : t∈M'') (i : Fin n) :
      t.val i=treeMap s (form (u i) (v i) a (bt t)) := by
    have hu : u' t=u := congrArg Prod.fst ht.2
    have hv : v' t=v := congrArg Prod.snd ht.2
    rw [← hu,← hv]
    have hdis : Disjoint R (P t) := Finset.disjoint_sdiff
    have hsb : supp t i ⊆ R∪P t := by
      intro j hj
      have hjF := hsub t i hj
      by_cases h : j∈R
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hjF,h⟩))
    have hw := weighted_form (x := x) R (P t) (supp t i) rfl ht.1.2 hdis hsb
    have hp' := hpEq t ht.1
    have hh := hsupp t i
    rw [← hh]
    congr 1
    simpa only [u',v',a,bt,root,hp'] using hw.symm
  obtain ⟨t₀,ht₀⟩ : M''.Nonempty := by
    by_contra! h
    exact hM' (by rw [h]; exact countable_empty)
  have huniq : Injective (fun i => (u i,v i)) := by
    intro i j h
    apply (hAm _ t₀.property).1
    have hu : u i=u j := congrArg Prod.fst h
    have hv : v i=v j := congrArg Prod.snd h
    rw [hRep t₀ ht₀ i,hRep t₀ ht₀ j,hu,hv]
  have hmov (i : Fin n) : ∃ j,v i j=1 := by
    by_contra! h
    have hv0 : v i = 0 := by
      funext j
      exact (bit_cases (v i j)).resolve_right (h j)
    obtain ⟨t₁,ht₁,hne⟩ := uncountable_ne hM' (t := t₀)
    have hne' : t₀.val≠t₁.val := fun h => hne (Subtype.ext h.symm)
    have hdis := hdA t₀.property t₁.property hne'
    apply Set.disjoint_left.mp hdis (mem_range_self i)
    refine ⟨i,?_⟩
    rw [hRep t₀ ht₀ i,hRep t₁ ht₁ i,hv0]
    congr 1
    funext k
    simp [form]
  let V : Set (Tup d) := bt '' M''
  have hcl : (interior (closure V)).Nonempty := by
    by_contra! h
    let D : DenseReq := ⟨⟨d,(closure V)ᶜ⟩,isClosed_closure.isOpen_compl,
      interior_eq_empty_iff_dense_compl.mp h⟩
    obtain ⟨γ,hγ⟩ := he D
    have hpair : M''.Pairwise (fun t u => Disjoint (P t) (P u)) :=
      hP.mono (fun _ ht => ht.1.1)
    obtain ⟨t,ht,hlate⟩ := exists_late_petal hM' P hpair γ
    have hp' := hpEq t ht.1
    have hmono : StrictMono (petal t) := by
      rw [hp']
      exact (P t).orderEmbOfFin ht.1.2 |>.strictMono
    have hborn (j : Fin d) : available initial enum (petal t j) D := by
      right
      refine ⟨γ,hlate _ ?_,hγ⟩
      rw [hp']
      exact Finset.orderEmbOfFin_mem _ _ _
    have hm := construct_tuple initial enum B hB visit D (petal t) hmono hborn
    have hV : bt t∈V := ⟨t,ht,rfl⟩
    exact hm (subset_closure hV)
  obtain ⟨b₀,hb₀⟩ := hcl
  obtain ⟨m,hm⟩ := exists_box isOpen_interior hb₀
  let C : MixCode := ⟨r,d,n,m,u,v,eps,fun j k => b₀ j k⟩
  have hC : C.Valid := ⟨huniq,hmov⟩
  have ha : a∈C.section s := by
    have hm' := construct_tuple initial enum B hB visit (initial C) root
      (R.orderEmbOfFin rfl).strictMono (fun _ => Or.inl ⟨C,rfl⟩)
    exact hm'
  have hgood : (s,a)∈good u v (codedBox C.w) eps := by
    change (s,a)∈C.req at ha
    simpa only [MixCode.req,ite_eq_left hC,C] using ha
  obtain ⟨b,hb,c,hc,hbc⟩ := hgood
  have hb' : b∈interior (closure V) := hm (box_coded b₀ m ▸ hb)
  have hc' : c∈interior (closure V) := hm (box_coded b₀ m ▸ hc)
  let L : Set (Tup d × Tup d) := {z | ∀ i, sign (eps i)
      (treeMap s (form (u i) (v i) a z.1))
      (treeMap s (form (u i) (v i) a z.2))}
  have hLo : IsOpen L := by
    have heq : L=⋂ i : Fin n, {z | sign (eps i)
        (treeMap s (form (u i) (v i) a z.1))
        (treeMap s (form (u i) (v i) a z.2))} := by ext z; simp [L]
    rw [heq]
    apply isOpen_iInter_of_finite
    intro i
    have h₁ : Continuous (fun z : Tup d × Tup d => treeMap s (form (u i) (v i) a z.1)) :=
      treeMap_continuous.comp (continuous_const.prodMk ((form_continuous _ _).comp (continuous_const.prodMk continuous_fst)))
    have h₂ : Continuous (fun z : Tup d × Tup d => treeMap s (form (u i) (v i) a z.2)) :=
      treeMap_continuous.comp (continuous_const.prodMk ((form_continuous _ _).comp (continuous_const.prodMk continuous_snd)))
    exact (sign_open _).preimage (h₁.prodMk h₂)
  obtain ⟨Ub,Uc,hUb,hUc,hbUb,hcUc,hLU⟩ := isOpen_prod_iff.mp hLo b c hbc
  have hbCl : b∈closure V := interior_subset hb'
  have hcCl : c∈closure V := interior_subset hc'
  obtain ⟨b',hbU,hbV⟩ := mem_closure_iff_nhds.mp hbCl Ub (hUb.mem_nhds hbUb)
  obtain ⟨c',hcU,hcV⟩ := mem_closure_iff_nhds.mp hcCl Uc (hUc.mem_nhds hcUc)
  obtain ⟨t,ht,rfl⟩ := hbV
  obtain ⟨t',ht',rfl⟩ := hcV
  have hcmp : ∀ i, sign (eps i) (t.val i) (t'.val i) := by
    intro i
    rw [hRep t ht i,hRep t' ht' i]
    have hH : (bt t,bt t')∈L := hLU ⟨hbU,hcU⟩
    exact hH i
  have hne : t.val≠t'.val := by
    intro h
    let i : Fin n := ⟨0,hn⟩
    have hh := hcmp i
    rw [h] at hh
    by_cases hp : eps i=0 <;> simp [sign,hp,lexLT] at hh <;> exact lt_irrefl _ hh
  exact ⟨t.val,t.property,t'.val,t'.property,hne,hcmp⟩

#print axioms constructed_entangled

end HomogeneousEntanglement
