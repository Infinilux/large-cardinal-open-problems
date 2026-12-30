import KYPortableTailDiagram

/-! Full internal tail recursion for all literal source name codes and
all model-owned condition projections. Construct the entire bounded
chart by ZF; no code chart or well-founded ambient semantics is assumed. -/

set_option Elab.async false
set_option maxHeartbeats 1850000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS FiniteRowTransfer
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem rawEdge_iff (G a b : A) :
    Edge R G a b ↔ R (pair R M a b) G := by
  constructor
  · rintro ⟨p,hp,hPair⟩
    exact (PortableCheck.nativePair_iff_pair R M p a b).mp hPair ▸ hp
  · intro h
    exact ⟨pair R M a b,h,(PortableCheck.nativePair_iff_pair R M _ a b).mpr rfl⟩

theorem chart_of_existing_slices (Q L D : A) (hD : ChildClosed R M Q D)
    (hSlice : ∀ a, R a D → ∃ s, Slice R M Q L a s) :
    ∃ G, Chart R M Q L D G ∧
      ∀ a s, R (pair R M a s) G ↔ R a D ∧ Slice R M Q L a s := by
  let f (a : A) := if ha : R a D then Classical.choose (hSlice a ha) else a
  have hf (a : A) (ha : R a D) : Slice R M Q L a (f a) := by
    simpa only [f,dite_eq_left ha] using Classical.choose_spec (hSlice a ha)
  let ρ : Fin 2 → A := ![Q,L]
  have read (a : A) (ha : R a D) (s : A) :
      realize R (sliceAt 2 3 1 0) (extend s (extend a ρ)) ↔ s=f a :=
    (realize_sliceAt R M 2 3 1 0 _).trans
      ⟨fun h => slice_unique R M h (hf a ha),fun he => he.symm ▸ hf a ha⟩
  obtain ⟨G,hShape,hGraph⟩ := exists_exact_function_graph R M (sliceAt 2 3 1 0) ρ D f read
  have exactG (a s : A) : R (pair R M a s) G ↔ R a D ∧ Slice R M Q L a s := by
    rw [← rawEdge_iff R M,hGraph]
    exact ⟨fun ⟨ha,he⟩ => ⟨ha,he.symm ▸ hf a ha⟩,fun ⟨ha,hs⟩ => ⟨ha,slice_unique R M hs (hf a ha)⟩⟩
  refine ⟨G,⟨hD,?_,?_,?_⟩,exactG⟩
  · exact fun a ha => ⟨f a,(exactG a _).mpr ⟨ha,hf a ha⟩⟩
  · intro e he
    obtain ⟨a,ha,hp⟩ := (hShape e).mp he
    exact ⟨a,f a,ha,(PortableCheck.nativePair_iff_pair R M e a (f a)).mp hp⟩
  · intro a s hs e
    obtain ⟨ha,D',J,C,ha',hJ⟩ := (exactG a s).mp hs
    refine (C.rows a s hJ e).trans ?_
    have agree (b t : A) (hc : child R M Q b a) :
        R (pair R M b t) J ↔ R (pair R M b t) G := by
      have hbD := hD a ha b hc
      have hbD' := C.closed a ha' b hc
      constructor
      · intro h
        exact (exactG b t).mpr ⟨hbD,D',J,C,hbD',h⟩
      · intro h
        obtain ⟨v,hv⟩ := C.total b hbD'
        have eq := slice_unique R M ((exactG b t).mp h).2 ⟨D',J,C,hbD',hv⟩
        exact eq.symm ▸ hv
    constructor
    · rintro ⟨q,b,p,t,hq,haq,hqp,ht,he⟩
      exact ⟨q,b,p,t,hq,haq,hqp,(agree b t ⟨q,hq,haq⟩).mp ht,he⟩
    · rintro ⟨q,b,p,t,hq,haq,hqp,ht,he⟩
      exact ⟨q,b,p,t,hq,haq,hqp,(agree b t ⟨q,hq,haq⟩).mpr ht,he⟩

theorem extend_chart {Q L D G a s : A} (C : Chart R M Q L D G)
    (ha : ¬ R a D) (children : ∀ b, child R M Q b a → R b D)
    (hOut : Output R M Q L G a s) :
    Slice R M Q L a s := by
  let E := union R M D (single R M a)
  let J := union R M G (single R M (pair R M a s))
  have e (x : A) : R x E ↔ R x D ∨ x=a :=
    (mem_union R M _ _ _).trans (Iff.rfl.or (mem_single R M _ _))
  have j (x : A) : R x J ↔ R x G ∨ x=pair R M a s :=
    (mem_union R M _ _ _).trans (Iff.rfl.or (mem_single R M _ _))
  have jPair (x y : A) : R (pair R M x y) J ↔ R (pair R M x y) G ∨ (x=a ∧ y=s) :=
    (j _).trans (Iff.rfl.or
      ⟨pair_inj R M,fun ⟨hx,hy⟩ => congrArg₂ (pair R M) hx hy⟩)
  have old (x y : A) (hx : R x D) : R (pair R M x y) J ↔ R (pair R M x y) G :=
    (jPair x y).trans ⟨fun h => h.elim id (fun hd => (ha (hd.1 ▸ hx)).elim),Or.inl⟩
  have new (y : A) : R (pair R M a y) J ↔ y=s :=
    (jPair a y).trans ⟨fun h => h.elim (fun hd => (ha (chart_domain R M C hd)).elim) And.right,
      fun h => .inr ⟨rfl,h⟩⟩
  refine ⟨E,J,⟨?_,?_,?_,?_⟩,(e a).mpr (.inr rfl),(new s).mpr rfl⟩
  · intro x hx b hb
    rcases (e x).mp hx with hxD|rfl
    · exact (e b).mpr (.inl (C.closed x hxD b hb))
    · exact (e b).mpr (.inl (children b hb))
  · intro x hx
    rcases (e x).mp hx with hxD|rfl
    · obtain ⟨v,hv⟩ := C.total x hxD
      exact ⟨v,(old x v hxD).mpr hv⟩
    · exact ⟨s,(new s).mpr rfl⟩
  · intro x hx
    rcases (j x).mp hx with hxG|rfl
    · obtain ⟨b,t,hb,he⟩ := C.shape x hxG
      exact ⟨b,t,(e b).mpr (.inl hb),he⟩
    · exact ⟨a,s,(e a).mpr (.inr rfl),rfl⟩
  · intro x y hy w
    have hx : R x D ∨ x=a :=
      ((jPair x y).mp hy).elim (fun h => .inl (chart_domain R M C h)) (fun h => .inr h.1)
    have row : Output R M Q L G x y := by
      rcases hx with h|rfl
      · exact C.rows x y ((old x y h).mp hy)
      · exact ((new y).mp hy).symm ▸ hOut
    have hbD (b : A) (hb : child R M Q b x) : R b D := by
      rcases hx with h|rfl
      · exact C.closed x h b hb
      · exact children b hb
    refine (row w).trans ?_
    constructor
    · rintro ⟨q,b,p,t,hq,hqb,hqp,hbt,he⟩
      exact ⟨q,b,p,t,hq,hqb,hqp,(old b t (hbD b ⟨q,hq,hqb⟩)).mpr hbt,he⟩
    · rintro ⟨q,b,p,t,hq,hqb,hqp,hbt,he⟩
      exact ⟨q,b,p,t,hq,hqb,hqp,(old b t (hbD b ⟨q,hq,hqb⟩)).mp hbt,he⟩

theorem exists_slice (Q L a : A) : ∃ s, Slice R M Q L a s := by
  obtain ⟨E,hE,ha,_⟩ := childCover_of_ZF R M Q a a
  let f : InternalZF.Def R (fun b => ∃ s, Slice R M Q L b s) :=
    ⟨2,.ex (sliceAt 2 3 1 0),![Q,L],fun b => by simp only [realize,realize_sliceAt R M];rfl⟩
  let D := InternalZF.sep R M E f
  have d (b : A) : R b D ↔ R b E ∧ ∃ s, Slice R M Q L b s := mem_sep R M E f b
  have hD : ChildClosed R M Q D := by
    intro x hx b hb
    obtain ⟨hxE,s,hs⟩ := (d x).mp hx
    exact (d b).mpr ⟨hE x hxE b hb,slice_child R M hs hb⟩
  obtain ⟨G,C,_⟩ := chart_of_existing_slices R M Q L D hD (fun x hx => ((d x).mp hx).2)
  apply inductionOn_def R M (child_setWF R M Q E)
    (show InternalZF.Def R (fun b => ¬ ∃ s, Slice R M Q L b s) from
      ⟨2,.not f.formula,f.env,fun b => not_congr (f.exact b)⟩) _ a ha
  intro b hb ih
  by_cases h : R b D
  · exact ((d b).mp h).2
  · obtain ⟨s,hs⟩ := exists_output R M Q L G b
    exact ⟨s,extend_chart R M C h (fun c hc => (d c).mpr ⟨hE b hb c hc,ih c (hE b hb c hc) hc⟩) hs⟩

theorem existsUnique_slice (Q L a : A) : ∃! s, Slice R M Q L a s := by
  obtain ⟨s,hs⟩ := exists_slice R M Q L a
  exact ⟨s,hs,fun t ht => slice_unique R M ht hs⟩

theorem exists_bounded_slice_chart (Q L D : A) (hD : ChildClosed R M Q D) :
    ∃ G, Chart R M Q L D G ∧ ∀ a s, R (pair R M a s) G ↔ R a D ∧ Slice R M Q L a s :=
  chart_of_existing_slices R M Q L D hD (fun a _ => exists_slice R M Q L a)

theorem slice_row_exact {Q L a s : A} (hs : Slice R M Q L a s) (e : A) :
    R e s ↔ ∃ q b p v, R q Q ∧ R (pair R M q b) a ∧ R (pair R M q p) L ∧
      Slice R M Q L b v ∧ e=pair R M p v := by
  obtain ⟨D,G,C,ha,hs⟩ := hs
  refine (C.rows a s hs e).trans ⟨?_,?_⟩
  · rintro ⟨q,b,p,v,hq,hqb,hqp,hbv,he⟩
    exact ⟨q,b,p,v,hq,hqb,hqp,⟨D,G,C,C.closed a ha b ⟨q,hq,hqb⟩,hbv⟩,he⟩
  · rintro ⟨q,b,p,v,hq,hqb,hqp,hv,he⟩
    have hbd := C.closed a ha b ⟨q,hq,hqb⟩
    obtain ⟨w,hw⟩ := C.total b hbd
    have eq := slice_unique R M hv ⟨D,G,C,hbd,hw⟩
    exact ⟨q,b,p,v,hq,hqb,hqp,eq.symm ▸ hw,he⟩

#print axioms existsUnique_slice
#print axioms exists_bounded_slice_chart
#print axioms slice_row_exact

end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

