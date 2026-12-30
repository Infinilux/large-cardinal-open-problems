import KYOriginal33RankTransfer
import KYFiniteOrbitReplacement

/-!
The negative conclusion of the finite-row construction for all owned
rank-critical graphs. The embedding can have a transitive set as domain:
its global extension, ultrapower origin, and a Tarski evaluation table
are not assumptions of this semantic rank lemma.
-/
namespace KYGroundModel.FiniteRowTransfer
open KaragilaYuan.InternalLos GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1300000

universe u
variable {A : Type u} {R : A → A → Prop} {D N : A → Prop}

def rankOrbitValueFormula : Formula 7 :=
  .ex ((Formula.mem 0 3).and ((selectorAt 4 5 0 2).and
    (.ex ((pairMemAt 8 1 0).and (pairMemAt 0 7 2)))))

theorem realize_rankOrbitValue (S a c η g i y : A) :
    realize R rankOrbitValueFormula (extend y (extend i (![S,a,c,η,g] : Fin 5 → A))) ↔
      ∃ f, R f S ∧ Selector R a c f i ∧ ∃ v, Edge R g f v ∧ Edge R v η y := by
  simp only [rankOrbitValueFormula,realize,realize_selector,realize_edge]
  rfl

theorem not_closed_of_owned_rank_orbits (M : ZFSyntax.WModelOfZF R)
    (hD : Transitive R D) (hN : Transitive R N) (e : Subtype D → Subtype N)
    (hE : Preserves (On R) (On R) e)
    {κ ω a c S g : A} {f : Index R ω → A}
    (hκD : D κ) (haD : D a) (hcD : D c) (hSD : ∀ x, R x S → D x)
    (hGraph : ∀ (x : Subtype D) y, Edge R g x.val y ↔ y=(e x).val)
    (hFix : ∀ b (hb : R b κ), (e ⟨b,hD hb hκD⟩).val=b)
    (hMove : R κ (e ⟨κ,hκD⟩).val) (hImg : NativeOrdinal R (e ⟨κ,hκD⟩).val)
    (hκ : NativeOrdinal R κ) (hωκ : R ω κ)
    (hSub : Subset R a κ) (hCo : Cofinal R a κ)
    (hFun : Functional R c) (hf : ∀ i, Functional R (f i))
    (hSel : ∀ i, Selector R a c (f i) i.val)
    (hRows : AllRows R a c ω) (hDisj : DisjointBlocks R a c)
    (O : OrbitFamily R a c κ ω S f) :
    ¬ ClosedAt R N ω := by
  classical
  let j (x : A) : Subtype N := if hx : D x then e ⟨x,hx⟩ else e ⟨κ,hκD⟩
  have j_at (x : A) (hx : D x) : j x=e ⟨x,hx⟩ := by simp only [j,dite_eq_left hx]
  have fix (x : A) (hx : R x κ) : (j x).val=x := by
    rw [j_at x (hD hx hκD)]
    exact hFix x hx
  have move : R κ (j κ).val := by rwa [j_at κ hκD]
  have img : NativeOrdinal R (j κ).val := by rwa [j_at κ hκD]
  have hj (x : A) (hx : D x) (y : A) : Edge R g x y ↔ y=(j x).val := by
    rw [j_at x hx]
    exact hGraph ⟨x,hx⟩ y
  have transfer' (t : Test) (ρ : Fin t.arity → A) (hρ : ∀ i, D (ρ i))
      (h : t.holds R ρ) : t.holds (On R) (j ∘ ρ) := by
    let σ : Fin t.arity → Subtype D := fun i => ⟨ρ i,hρ i⟩
    have he : e ∘ σ = j ∘ ρ := funext (fun i => (j_at (ρ i) (hρ i)).symm)
    rw [← he]
    exact rank_transfer hD hE t σ h
  have hωD := hD hωκ hκD
  have hiκ (i : Index R ω) : R i.val κ := hκ.1 ω i.val hωκ i.property
  have hc' : Functional (On R) (j c) :=
    transfer' .functional ![c] (fun i => by fin_cases i; exact hcD) hFun
  have hf' (u : A) (hu : D u) (hF : Functional R u) : Functional (On R) (j u) :=
    transfer' .functional ![u] (fun i => by fin_cases i; exact hu) hF
  have hco' : Cofinal (On R) (j a) (j κ) :=
    transfer' .cofinal ![a,κ] (fun i => by fin_cases i <;> first | exact haD | exact hκD) hCo
  have hsub' : Subset (On R) (j a) (j κ) :=
    transfer' .subset ![a,κ] (fun i => by fin_cases i <;> first | exact haD | exact hκD) hSub
  have hRows' : AllRows (On R) (j a) (j c) (j ω) :=
    transfer' .rows ![a,c,ω] (fun i => by fin_cases i <;> first | exact haD | exact hcD | exact hωD) hRows
  have selector' (i : Index R ω) : Selector (On R) (j a) (j c) (j (f i)) (j i.val) :=
    transfer' .selector ![a,c,f i,i.val] (fun k => by fin_cases k <;>
      first | exact haD | exact hcD | exact hSD _ (O.base_mem i) | exact hD (hiκ i) hκD) (hSel i)
  have tail' (i : Index R ω) (u b : A) (hu : R u S) (hb : R b κ)
      (ht : Tail R (f i) u a b) : Tail (On R) (j (f i)) (j u) (j a) (j b) :=
    transfer' .tail ![f i,u,a,b] (fun k => by fin_cases k <;>
      first | exact hSD _ (O.base_mem i) | exact hSD _ hu | exact haD | exact hD hb hκD) ht
  let κ' : Subtype N := ⟨κ,hN move (j κ).property⟩
  obtain ⟨η,hη,high⟩ := hco' κ' move
  have hηt := img.2 η.val (hsub' η hη)
  have high' : R κ η.val ∨ κ=η.val := high.imp id (congrArg Subtype.val)
  have bound (b : A) (hb : R b κ) : R (j b).val η.val :=
    (fix b hb).symm ▸ high'.elim (fun h => hηt κ b h hb) (fun he => he ▸ hb)
  obtain ⟨δ,hδ,hDom,hδFun,hNo⟩ := hRows' η hη
  have choose' (i : Index R ω) :
      ∃ b y : Subtype N, Edge (On R) δ (j i.val) b ∧
        Edge (On R) (j (f i)) η y ∧ R y.val b.val := by
    obtain ⟨d,b,v,hd,hb,hv,hV⟩ := selector' i η hη
    have hd' := hc' η d δ hd hδ
    exact ⟨b,v,hd' ▸ hb,hv,hV⟩
  have exists_val (i : Index R ω) : ∃ y : Subtype N, Edge (On R) (j (f i)) η y := by
    obtain ⟨_,y,_,hy,_⟩ := choose' i
    exact ⟨y,hy⟩
  let pick (i : Index R ω) : Subtype N := Classical.choose (exists_val i)
  have pick_spec (i : Index R ω) := Classical.choose_spec (exists_val i)
  obtain ⟨a₀,ha₀,_⟩ := hCo ω hωκ
  have unique (i : Index R ω) (u y : A) (hu : R u S) (hs : Selector R a c u i.val)
      (hy : Edge R (j u).val η.val y) : y=(pick i).val := by
    obtain ⟨hF,b,hb,hT⟩ := O.labelled ⟨a₀,ha₀⟩ hFun hDisj i u hu hs
    have hyN := (edge_mem_coordinates hN (j u).property hy).2
    let y' : Subtype N := ⟨y,hyN⟩
    have hy' := (edge_subtype_iff hN (j u) η y').2 hy
    obtain ⟨v,hv,hv'⟩ := tail' i u b hu hb hT η hη (Or.inl (bound b hb))
    have e₁ : y'=v := hf' u (hSD u hu) hF η y' v hy' hv'
    have e₂ := hf' (f i) (hSD _ (O.base_mem i)) (hf i) η v (pick i) hv (pick_spec i)
    exact congrArg Subtype.val (e₁.trans e₂)
  let p (i : A) := if hi : R i ω then (pick ⟨i,hi⟩).val else η.val
  let env : Fin 5 → A := ![S,a,c,η.val,g]
  have exactValue (i : A) (hi : R i ω) (y : A) :
      realize R rankOrbitValueFormula (extend y (extend i env)) ↔ y=p i := by
    rw [realize_rankOrbitValue S a c η.val g i y]
    simp only [p,dite_eq_left hi]
    constructor
    · rintro ⟨u,hu,hS,v,hv,hE⟩
      have he := (hj u (hSD u hu) v).1 hv
      exact unique ⟨i,hi⟩ u y hu hS (he ▸ hE)
    · intro eq
      let n : Index R ω := ⟨i,hi⟩
      exact ⟨f n,O.base_mem n,hSel n,(j (f n)).val,
        (hj (f n) (hSD _ (O.base_mem n)) _).2 rfl,
        eq.symm ▸ (edge_subtype_iff hN (j (f n)) η (pick n)).1 (pick_spec n)⟩
  obtain ⟨w,hw,hEdge⟩ := exists_exact_function_graph R M rankOrbitValueFormula env ω p exactValue
  have hW : GraphOn R ω w :=
    ⟨fun q hq => by obtain ⟨i,hi,h⟩ := (hw q).1 hq; exact ⟨i,p i,hi,h⟩,
      fun i hi => ⟨p i,(hEdge i (p i)).2 ⟨hi,rfl⟩⟩,
      fun i y y' hy hy' => ((hEdge i y).1 hy).2.trans ((hEdge i y').1 hy').2.symm⟩
  have hVals (i y : A) (h : Edge R w i y) : N y := by
    obtain ⟨hi,eq⟩ := (hEdge i y).1 h
    have eq' : y=(pick ⟨i,hi⟩).val := eq.trans (dite_eq_left hi)
    exact eq'.symm ▸ (pick ⟨i,hi⟩).property
  intro hCl
  let w' : Subtype N := ⟨w,hCl w hW hVals⟩
  apply hNo
  have correct (i : Index R ω) (y : A) (hy : Edge R w i.val y) :
      ∃ b, Edge (On R) δ (j i.val) b ∧ R y b.val := by
    obtain ⟨b,v,hb,hv,hV⟩ := choose' i
    have eq := hf' (f i) (hSD _ (O.base_mem i)) (hf i) η v (pick i) hv (pick_spec i)
    have hy' : y=(pick i).val := ((hEdge i.val y).1 hy).2.trans (dite_eq_left i.property)
    exact ⟨b,hb,hy'.symm ▸ eq ▸ hV⟩
  refine ⟨w',?_,?_,?_⟩
  · intro q hq
    obtain ⟨i,y,hi,hp⟩ := hW.entries q.val hq
    have hy : Edge R w i y := ⟨q.val,hq,hp⟩
    let n : Index R ω := ⟨i,hi⟩
    let y' : Subtype N := ⟨y,hVals i y hy⟩
    obtain ⟨b,hb,hV⟩ := correct n y hy
    exact ⟨j i,b,y',(pair_subtype_iff hN q (j i) y').2 ((fix i (hiκ n)).symm ▸ hp),hb,hV⟩
  · intro i b hb
    have hi : R i.val ω := (fix ω hωκ) ▸ hDom i b hb
    obtain ⟨y,hy⟩ := hW.total i.val hi
    let n : Index R ω := ⟨i.val,hi⟩
    let y' : Subtype N := ⟨y,hVals i.val y hy⟩
    obtain ⟨b',hb',hV⟩ := correct n y hy
    have hi' : j i.val=i := Subtype.ext (fix i.val (hiκ n))
    have e' := hδFun i b' b (hi' ▸ hb') hb
    exact ⟨y',e' ▸ hV,(edge_subtype_iff hN w' i y').2 hy⟩
  · intro i x y hx hy
    exact Subtype.ext (hW.functional _ _ _
      ((edge_subtype_iff hN w' i x).1 hx) ((edge_subtype_iff hN w' i y).1 hy))

#print axioms not_closed_of_owned_rank_orbits
end KYGroundModel.FiniteRowTransfer
