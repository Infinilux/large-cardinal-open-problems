import KYPortableCheckDiagram

set_option Elab.async false
set_option maxHeartbeats 1750000

/-! Produce a check-name chart for every source object by actual
Separation, Replacement and Foundation. No external recurrence on
names, standard ω or transitive universe is used. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem nativePair_iff_pair (p a b : A) : NativePair R p a b ↔ p=pair R M a b :=
  (realize_pair R 0 1 2 (![p,a,b] : Fin 3 → A)).symm.trans
    (realize_pairAt_any R M 0 1 2 ![p,a,b])

include M in
theorem diagram_on_checkable (top D : A) (hD : PortableMove.TransitiveSet R D)
    (hcheck : ∀ x, R x D → ∃ y, Check R top x y) :
    ∃ G, Diagram R D G top ∧ ∀ x y, Edge R G x y ↔ R x D ∧ Check R top x y := by
  classical
  let f (x : A) := if h : R x D then Classical.choose (hcheck x h) else top
  have hf (x : A) (hx : R x D) : Check R top x (f x) := by
    simpa only [f,dite_eq_left hx] using Classical.choose_spec (hcheck x hx)
  have ex (x : A) (hx : R x D) (y : A) :
      realize R (checkAt 2 1 0) (extend y (extend x (fun _ : Fin 1 => top))) ↔ y=f x :=
    (realize_checkAt R 2 1 0 _).trans
      ⟨fun h => check_unique R M h (hf x hx),fun he => he.symm ▸ hf x hx⟩
  obtain ⟨G,hG,hEdge⟩ := exists_exact_function_graph R M (checkAt 2 1 0)
    (fun _ : Fin 1 => top) D f ex
  have e (x y : A) : Edge R G x y ↔ R x D ∧ Check R top x y := by
    rw [hEdge x y]
    exact ⟨fun ⟨hx,he⟩ => ⟨hx,he.symm ▸ hf x hx⟩,
      fun ⟨hx,hy⟩ => ⟨hx,check_unique R M hy (hf x hx)⟩⟩
  refine ⟨G,⟨hD,?_ ,?_⟩,e⟩
  · exact ⟨fun p hp => by obtain ⟨x,hx,hp'⟩ := (hG p).mp hp; exact ⟨x,f x,hx,hp'⟩,
      fun x hx => ⟨f x,(hEdge x (f x)).mpr ⟨hx,rfl⟩⟩,
      fun x y z hy hz => ((hEdge x y).mp hy).2.trans ((hEdge x z).mp hz).2.symm⟩
  · intro x hx t ht p
    obtain ⟨D',G',hG',hx',ht'⟩ := ((e x t).mp ht).2
    refine (hG'.rows x hx' t ht' p).trans ?_
    apply exists_congr; intro b
    apply exists_congr; intro y
    apply and_congr_right; intro hb
    have eh : Edge R G' b y ↔ Edge R G b y := by
      constructor
      · intro h
        exact (e b y).mpr ⟨hD hb hx,D',G',hG',hG'.transitive hb hx',h⟩
      · intro h
        obtain ⟨v,hv⟩ := hG'.graph.total b (hG'.transitive hb hx')
        have he := check_unique R M ((e b y).mp h).2
          ⟨D',G',hG',hG'.transitive hb hx',hv⟩
        exact he.symm ▸ hv
    exact eh.and Iff.rfl

private def wrappedAt {n} (top x p : Fin n) : Formula n :=
  .ex ((checkAt top.succ x.succ 0).and (pairAt p.succ top.succ 0))

private theorem realize_wrapped {n} (top x p : Fin n) (ρ : Fin n → A) :
    realize R (wrappedAt top x p) ρ ↔ ∃ y, Check R (ρ top) (ρ x) y ∧
        NativePair R (ρ p) (ρ top) y := by
  simp only [wrappedAt,realize,realize_checkAt R,realize_pair R]
  rfl

include M in
theorem exists_check_row (D G top a : A) (hChildren : ∀ x, R x a → R x D)
    (hMap : ∀ x y, Edge R G x y ↔ R x D ∧ Check R top x y)
    (hGraph : GraphOn R D G) :
    ∃ t, Row R G top a t := by
  let φ := wrappedAt (n:=3) 2 1 0
  let ρ : Fin 1 → A := fun _ => top
  have read (x p : A) : realize R φ (extend p (extend x ρ)) ↔
      ∃ y, Check R top x y ∧ NativePair R p top y :=
    realize_wrapped R 2 1 0 (extend p (extend x ρ))
  obtain ⟨t,ht⟩ := (ZFSyntax.realize_axReplacement R φ ρ).mp
    ((ZFSyntax.realize_allClose R _).mp (M _ (.replacement φ)) ρ) a (by
    intro x hx
    obtain ⟨y,hy⟩ := hGraph.total x (hChildren x hx)
    let p := pair R M top y
    refine ⟨p,(read x p).mpr ⟨y,((hMap x y).mp hy).2,
      (nativePair_iff_pair R M p top y).mpr rfl⟩,?_⟩
    intro q hq
    obtain ⟨u,hu,hPair⟩ := (read x q).mp hq
    have he := check_unique R M hu ((hMap x y).mp hy).2
    exact (nativePair_iff_pair R M q top y).mp (he ▸ hPair))
  refine ⟨t,fun p => (ht p).trans ?_⟩
  apply exists_congr; intro x
  constructor
  · rintro ⟨hx,hread⟩
    obtain ⟨y,hy,hpair⟩ := (read x p).mp hread
    exact ⟨y,hx,(hMap x y).mpr ⟨hChildren x hx,hy⟩,hpair⟩
  · rintro ⟨y,hx,hy,hpair⟩
    exact ⟨hx,(read x p).mpr ⟨y,((hMap x y).mp hy).2,hpair⟩⟩

include M in
theorem extend_diagram {D G top a t : A} (hG : Diagram R D G top)
    (hMissing : ¬ R a D) (hChildren : ∀ b, R b a → R b D)
    (ha : Row R G top a t) : Check R top a t := by
  let D' := union R M D (single R M a)
  let G' := union R M G (single R M (pair R M a t))
  have d (x : A) : R x D' ↔ R x D ∨ x=a :=
    (mem_union R M D (single R M a) x).trans (Iff.rfl.or (mem_single R M a x))
  have g (p : A) : R p G' ↔ R p G ∨ p=pair R M a t :=
    (mem_union R M G (single R M (pair R M a t)) p).trans
      (Iff.rfl.or (mem_single R M _ p))
  have e (x y : A) : Edge R G' x y ↔ Edge R G x y ∨ (x=a ∧ y=t) := by
    constructor
    · rintro ⟨p,hp,hPair⟩
      rcases (g p).mp hp with hold|hnew
      · exact .inl ⟨p,hold,hPair⟩
      · exact .inr (pair_inj R M (((nativePair_iff_pair R M p x y).mp hPair).symm.trans hnew))
    · rintro (⟨p,hp,hPair⟩|⟨ex,ey⟩)
      · exact ⟨p,(g p).mpr (.inl hp),hPair⟩
      · subst x
        subst y
        exact ⟨_,(g _).mpr (.inr rfl),(nativePair_iff_pair R M _ a t).mpr rfl⟩
  have eOld (x y : A) (hx : R x D) : Edge R G' x y ↔ Edge R G x y := by
    rw [e]
    exact ⟨fun h => h.elim id (fun h => (hMissing (h.1 ▸ hx)).elim),Or.inl⟩
  have eNew (y : A) : Edge R G' a y ↔ y=t := by
    rw [e]
    exact ⟨fun h => h.elim (fun h => (hMissing (hG.graph.edge_index h)).elim) And.right,
      fun h => .inr ⟨rfl,h⟩⟩
  refine ⟨D',G',⟨?_,?_,?_⟩,(d a).mpr (.inr rfl),(eNew t).mpr rfl⟩
  · intro x y hxy hy
    rcases (d y).mp hy with hyD|he
    · exact (d x).mpr (.inl (hG.transitive hxy hyD))
    · exact (d x).mpr (.inl (hChildren x (he ▸ hxy)))
  · refine ⟨?_,?_,?_⟩
    · intro p hp
      rcases (g p).mp hp with hOld|hNew
      · obtain ⟨x,y,hx,hp'⟩ := hG.graph.entries p hOld
        exact ⟨x,y,(d x).mpr (.inl hx),hp'⟩
      · exact ⟨a,t,(d a).mpr (.inr rfl),(nativePair_iff_pair R M p a t).mpr hNew⟩
    · intro x hx
      rcases (d x).mp hx with hxD|rfl
      · obtain ⟨y,hy⟩ := hG.graph.total x hxD
        exact ⟨y,(eOld x y hxD).mpr hy⟩
      · exact ⟨t,(eNew t).mpr rfl⟩
    · intro x y z hy hz
      have hx : R x D' := by
        rcases (e x y).mp hy with hOld|⟨ex,_⟩
        · exact (d x).mpr (.inl (hG.graph.edge_index hOld))
        · exact (d x).mpr (.inr ex)
      rcases (d x).mp hx with hxD|rfl
      · exact hG.graph.functional x y z ((eOld x y hxD).mp hy) ((eOld x z hxD).mp hz)
      · exact ((eNew y).mp hy).trans ((eNew z).mp hz).symm
  · intro x hx y hy p
    have base : Row R G top x y := by
      rcases (d x).mp hx with hxD|rfl
      · exact hG.rows x hxD y ((eOld x y hxD).mp hy)
      · exact ((eNew y).mp hy).symm ▸ ha
    refine (base p).trans ?_
    apply exists_congr; intro b
    apply exists_congr; intro v
    apply and_congr_right; intro hb
    have hbD : R b D := by
      rcases (d x).mp hx with hxD|he
      · exact hG.transitive hb hxD
      · exact hChildren b (he ▸ hb)
    exact (eOld b v hbD).symm.and Iff.rfl

include M in
theorem exists_check (top x : A) : ∃ y, Check R top x y := by
  obtain ⟨E,hxE,hE⟩ := InternalOmega.exists_transitive_bound R M x
  let φ : InternalZF.Def R (fun a => ∃ y, Check R top a y) :=
    ⟨1,.ex (checkAt 2 1 0),fun _ => top,fun a => by
      simp only [realize,realize_checkAt R]
      rfl⟩
  let D := InternalZF.sep R M E φ
  have d (a : A) : R a D ↔ R a E ∧ ∃ y, Check R top a y :=
    mem_sep R M E φ a
  have hD : PortableMove.TransitiveSet R D := by
    intro b a hb ha
    obtain ⟨haE,y,hy⟩ := (d a).mp ha
    exact (d b).mpr ⟨hE hb haE,check_child R hy hb⟩
  obtain ⟨G,hG,hMap⟩ := diagram_on_checkable R M top D hD (fun a ha => ((d a).mp ha).2)
  let ψ : InternalZF.Def R (fun a => ¬∃ y, Check R top a y) :=
    ⟨1,.not φ.formula,φ.env,fun z => not_congr (φ.exact z)⟩
  let B := InternalZF.sep R M E ψ
  by_contra hBad
  have hxB : R x B := (mem_sep R M E ψ x).mpr ⟨hxE,hBad⟩
  obtain ⟨a,ha,hmin⟩ := (Axioms.realize_axFoundation R).mp (M _ .foundation) B ⟨x,hxB⟩
  obtain ⟨haE,hNo⟩ := (mem_sep R M E ψ a).mp ha
  have hChildren (b : A) (hb : R b a) : R b D := by
    have hbE := hE hb haE
    apply (d b).mpr ⟨hbE,?_⟩
    by_contra hh
    exact hmin b hb ((mem_sep R M E ψ b).mpr ⟨hbE,hh⟩)
  obtain ⟨t,ht⟩ := exists_check_row R M D G top a hChildren hMap hG.graph
  exact hNo ⟨t,extend_diagram R M hG (fun h => hNo ((d a).mp h).2) hChildren ht⟩

include M in
theorem existsUnique_check (top x : A) : ∃! y, Check R top x y := by
  obtain ⟨y,hy⟩ := exists_check R M top x
  exact ⟨y,hy,fun _ h => check_unique R M h hy⟩

#print axioms existsUnique_check
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
