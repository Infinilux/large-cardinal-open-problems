import CographJump

open Set Function SimpleGraph FirstOrder FirstOrder.Language
open scoped FirstOrder Classical
namespace CographJump
noncomputable section

/-- Arbitrary disjoint unions of cographs remain cographs, since a path
lies in one component. This instance includes genuinely infinite unions. -/
def sigmaGraph {I : Type} {A : I→Type} (G : ∀ i, SimpleGraph (A i)) : SimpleGraph (Σ i,A i) where
  Adj x y := ∃ h : x.1=y.1, (G x.1).Adj x.2 (h.symm ▸ y.2)
  symm := ⟨by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨h,he⟩
    have h' : i=j := h
    subst j
    exact ⟨rfl,he.symm⟩⟩
  loopless := ⟨by rintro ⟨i,x⟩ ⟨h,he⟩; exact (G i).loopless.irrefl x he⟩

theorem sigmaGraph_adj_same {I : Type} {A : I→Type} (G : ∀ i, SimpleGraph (A i)) (i : I) (x y : A i) :
    (sigmaGraph G).Adj ⟨i,x⟩ ⟨i,y⟩ ↔ (G i).Adj x y :=
  ⟨fun ⟨_h,he⟩ => he,fun he => ⟨rfl,he⟩⟩

theorem sigmaGraph_p4free {I : Type} {A : I→Type} (G : ∀ i, SimpleGraph (A i))
    (h : ∀ i,P4Free (G i)) : P4Free (sigmaGraph G) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ ⟨l,d⟩ hab hac had hbc hbd hcd ab bc cd ac ad bd
  obtain ⟨hij,ab'⟩ := ab
  have hij' : i=j := hij
  subst j
  obtain ⟨hik,bc'⟩ := bc
  have hik' : i=k := hik
  subst k
  obtain ⟨hil,cd'⟩ := cd
  have hil' : i=l := hil
  subst l
  exact h i a b c d
    (fun e => hab (congrArg (Sigma.mk i) e))
    (fun e => hac (congrArg (Sigma.mk i) e))
    (fun e => had (congrArg (Sigma.mk i) e))
    (fun e => hbc (congrArg (Sigma.mk i) e))
    (fun e => hbd (congrArg (Sigma.mk i) e))
    (fun e => hcd (congrArg (Sigma.mk i) e))
    ab' bc' cd'
    (fun he => ac ⟨rfl,he⟩) (fun he => ad ⟨rfl,he⟩) (fun he => bd ⟨rfl,he⟩)

/-- Universal connected cograph: a disjoint union of all finite
zero-rooted cograph codes, joined with a single apex vertex. -/
abbrev Pieces := Σ T : Pat 0, Fin T.n
abbrev U := Unit ⊕ Pieces

def UGraph : SimpleGraph U := sumGraph true ⊥ (sigmaGraph (fun T : Pat 0 => T.G))

def apex : U := .inl ()

instance : Countable (Pat 0) := Pat.countable 0
instance : Countable U := inferInstanceAs (Countable (Unit ⊕ Pieces))

instance : Infinite U := by
  let t (n : ℕ) : Pat 0 := ⟨n+1,⊥,fun _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ => h,Fin.elim0⟩
  let f (n : ℕ) : U := .inr ⟨t n,0⟩
  refine Infinite.of_injective f ?_
  intro x y h
  have hh := congrArg (fun p : Pieces => p.1.n) (Sum.inr.inj h)
  exact Nat.succ.inj hh

theorem up4 : P4Free UGraph := P4Free.sumGraph true (by intro _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _; exact h)
  (sigmaGraph_p4free _ (fun T : Pat 0 => T.free))

theorem apex_dom (x : U) : x=apex ∨ UGraph.Adj x apex := by
  cases x with
  | inl u => cases u; exact Or.inl rfl
  | inr _ => exact Or.inr rfl

/-- Every finite P4-free graph admits an induced embedding into U. -/
theorem universal_U {A : Type} [Finite A] (G : SimpleGraph A) (hp : P4Free G) :
    ∃ e : A↪U, ∀ x y, UGraph.Adj (e x) (e y) ↔ G.Adj x y := by
  let eq := Finite.equivFin A
  let H := G.comap eq.symm
  have hh : P4Free H := hp.of_embed eq.symm.toEmbedding (fun _ _ => Iff.rfl)
  let T : Pat 0 := ⟨Nat.card A,H,hh,Fin.elim0⟩
  let e : A↪U := ⟨fun x => Sum.inr ⟨T,eq x⟩,fun x y h => eq.injective (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)⟩
  refine ⟨e,fun x y => ?_⟩
  change (sigmaGraph (fun T : Pat 0 => T.G)).Adj ⟨T,eq x⟩ ⟨T,eq y⟩ ↔ G.Adj x y
  rw [sigmaGraph_adj_same]
  change G.Adj (eq.symm (eq x)) (eq.symm (eq y)) ↔ G.Adj x y
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

/-- Finite component disjoint union, on a product rather than a
dependent sum. -/
def blockGraph (m : ℕ) : SimpleGraph (Fin m×U) where
  Adj x y := x.1=y.1 ∧ UGraph.Adj x.2 y.2
  symm := ⟨by intro x y h; exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => UGraph.loopless.irrefl _ h.2⟩

theorem block_p4 (m : ℕ) : P4Free (blockGraph m) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ ⟨l,d⟩ hab hac had hbc hbd hcd ⟨hij,ab⟩ ⟨hik,bc⟩ ⟨hil,cd⟩ ac ad bd
  change i=j at hij; change j=k at hik; change k=l at hil
  subst j; subst k; subst l
  exact up4 a b c d (fun h => hab (Prod.ext rfl h)) (fun h => hac (Prod.ext rfl h))
    (fun h => had (Prod.ext rfl h)) (fun h => hbc (Prod.ext rfl h))
    (fun h => hbd (Prod.ext rfl h)) (fun h => hcd (Prod.ext rfl h))
    ab bc cd (fun h => ac ⟨rfl,h⟩) (fun h => ad ⟨rfl,h⟩) (fun h => bd ⟨rfl,h⟩)

abbrev A (r : ℕ) := Fin (r+1)×U
abbrev B (r : ℕ) := Fin (r+2)×U

def inc (r : ℕ) : A r↪B r :=
  ⟨fun x => (x.1.castSucc,x.2),fun _x _y h =>
    Prod.ext (Fin.castSucc_injective _ (congrArg (fun z : B r => z.1) h)) (congrArg (fun z : B r => z.2) h)⟩

theorem inc_adj {r : ℕ} (x y : A r) :
    (blockGraph (r+2)).Adj (inc r x) (inc r y) ↔ (blockGraph (r+1)).Adj x y := by
  change (x.1.castSucc=y.1.castSucc ∧ UGraph.Adj x.2 y.2) ↔ (x.1=y.1 ∧ UGraph.Adj x.2 y.2)
  simp

/-- The exact finite-pattern transport lemma: a tuple of at most r
points occupies at most r of r+1 components. All witnesses in touched
components stay fixed; all other witness vertices move as an induced
finite graph into one untouched universal component. -/
theorem block_pattern {r k : ℕ} (hk : k≤r) (a : Fin k→A r) (T : Pat k)
    (h : T.Realizes (blockGraph (r+2)) (inc r ∘ a)) :
    T.Realizes (blockGraph (r+1)) a := by
  obtain ⟨e,he,her⟩ := h
  let S : Finset (Fin (r+1)) := Finset.univ.image (fun i : Fin k => (a i).1)
  have hS : S.card≤r := (Finset.card_image_le.trans (by simpa using hk))
  have hx : ∃ p : Fin (r+1), p∉S := by
    by_contra! h
    have h' : S=Finset.univ := Finset.eq_univ_of_forall h
    rw [h',Finset.card_univ,Fintype.card_fin] at hS
    omega
  obtain ⟨p,hp⟩ := hx
  let touch (x : Fin T.n) := ∃ i : Fin k, (e x).1=(inc r (a i)).1
  have old_exists (x : Fin T.n) (h : touch x) : ∃ b : A r, inc r b=e x := by
    obtain ⟨i,hi⟩ := h
    refine ⟨((a i).1,(e x).2),?_⟩
    exact Prod.ext hi.symm rfl
  let old (x : Fin T.n) (h : touch x) := (old_exists x h).choose
  have hold (x : Fin T.n) (h : touch x) : inc r (old x h)=e x := (old_exists x h).choose_spec
  have old_mem (x : Fin T.n) (h : touch x) : (old x h).1∈S := by
    obtain ⟨i,hi⟩ := h
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    apply Fin.castSucc_injective (r+1)
    exact hi.symm.trans (congrArg Prod.fst (hold x ⟨i,hi⟩)).symm
  have old_ne (x : Fin T.n) (h : touch x) : (old x h).1≠p := fun hh => hp (hh ▸ old_mem x h)
  let D := {x : Fin T.n // ¬touch x}
  obtain ⟨g,hg⟩ := universal_U (T.G.induce ({x | ¬touch x} : Set (Fin T.n))) (T.free.induce _)
  let f (x : Fin T.n) : A r := if h : touch x then old x h else (p,g ⟨x,h⟩)
  have f_old (x : Fin T.n) (h : touch x) : f x=old x h := dite_eq_left h
  have f_new (x : Fin T.n) (h : ¬touch x) : f x=(p,g ⟨x,h⟩) := dite_eq_right h
  have hinj : Injective f := by
    intro x y hxy
    by_cases hx : touch x <;> by_cases hy : touch y
    · rw [f_old x hx,f_old y hy] at hxy
      exact e.injective ((hold x hx).symm.trans ((congrArg (inc r) hxy).trans (hold y hy)))
    · rw [f_old x hx,f_new y hy] at hxy
      exact (old_ne x hx (congrArg Prod.fst hxy)).elim
    · rw [f_new x hx,f_old y hy] at hxy
      exact (old_ne y hy (congrArg Prod.fst hxy).symm).elim
    · rw [f_new x hx,f_new y hy] at hxy
      exact congrArg Subtype.val (g.injective (congrArg Prod.snd hxy))
  have hAdj (x y : Fin T.n) : (blockGraph (r+1)).Adj (f x) (f y) ↔ T.G.Adj x y := by
    by_cases hx : touch x <;> by_cases hy : touch y
    · rw [f_old x hx,f_old y hy,←inc_adj,hold x hx,hold y hy]
      exact he x y
    · rw [f_old x hx,f_new y hy]
      have hl : ¬(blockGraph (r+1)).Adj (old x hx) (p,g ⟨y,hy⟩) := fun h => old_ne x hx h.1
      have hR : ¬T.G.Adj x y := by
        intro h
        have h' := (he x y).mpr h
        obtain ⟨i,hi⟩ := hx
        exact hy ⟨i,h'.1.symm.trans hi⟩
      exact ⟨fun h => (hl h).elim,fun h => (hR h).elim⟩
    · rw [f_new x hx,f_old y hy]
      have hl : ¬(blockGraph (r+1)).Adj (p,g ⟨x,hx⟩) (old y hy) := fun h => old_ne y hy h.1.symm
      have hR : ¬T.G.Adj x y := by
        intro h
        have h' := (he x y).mpr h
        obtain ⟨i,hi⟩ := hy
        exact hx ⟨i,h'.1.trans hi⟩
      exact ⟨fun h => (hl h).elim,fun h => (hR h).elim⟩
    · rw [f_new x hx,f_new y hy]
      change (p=p ∧ UGraph.Adj (g ⟨x,hx⟩) (g ⟨y,hy⟩)) ↔ T.G.Adj x y
      exact ⟨fun h => (hg _ _).mp h.2,fun h => ⟨rfl,(hg _ _).mpr h⟩⟩
  refine ⟨⟨f,hinj⟩,hAdj,?_⟩
  intro i
  have ht : touch (T.root i) := ⟨i,congrArg Prod.fst (her i)⟩
  change f (T.root i)=a i
  rw [f_old _ ht]
  exact (inc r).injective ((hold _ ht).trans (her i))

/-- All actual Σ-inf-1 formulas on at most r parameters agree across the
proper induced embedding. Hence so do all Π-inf-1 formulas of this arity. -/
theorem block_sigma {r k : ℕ} (hk : k≤r) (a : Fin k→A r) (s : SigmaOne GL k) :
    @SigmaOne.Realize GL k (A r) (graphStructure (blockGraph (r+1))) s a ↔
      @SigmaOne.Realize GL k (B r) (graphStructure (blockGraph (r+2))) s (inc r ∘ a) := by
  obtain ⟨F,hF⟩ := sigma_patterns s
  rw [hF _ _ (block_p4 _),hF _ _ (block_p4 _)]
  constructor
  · rintro ⟨T,hT,h⟩
    exact ⟨T,hT,Pat.realizes_embed (inc r) inc_adj h⟩
  · rintro ⟨T,hT,h⟩
    exact ⟨T,hT,block_pattern hk a T h⟩

#print axioms universal_U
#print axioms block_pattern
#print axioms block_sigma
end
end CographJump
