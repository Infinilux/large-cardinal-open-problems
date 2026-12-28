import CographUniversal

open Set Function SimpleGraph FirstOrder FirstOrder.Language
open scoped FirstOrder Classical
namespace CographJump
noncomputable section

/-- A general family of additional uniformly Σ-inf-1 or Π-inf-1 relation
symbols. The polarity bit selects a formula or its complement. -/
abbrev XL (New : ℕ→Type) : Language := ⟨fun _ => Empty,fun n => GRel n⊕New n⟩

@[instance_reducible] def extStructure (New : ℕ→Type)
    (spec : ∀ n,New n→SigmaOne GL n) (pol : ∀ n,New n→Bool)
    {A : Type} (G : SimpleGraph A) : (XL New).Structure A where
  funMap := fun {_} f => f.elim
  RelMap := fun r v => match r with
    | .inl .edge => G.Adj (v 0) (v 1)
    | .inr R => if pol _ R then @SigmaOne.Realize GL _ A (graphStructure G) (spec _ R) v
      else ¬ @SigmaOne.Realize GL _ A (graphStructure G) (spec _ R) v

/-- The natural embedding remains an embedding in every such expansion
whose new symbols have bounded arity. -/
def expandedInc (r : ℕ) (New : ℕ→Type) (spec : ∀ n,New n→SigmaOne GL n)
    (pol : ∀ n,New n→Bool) (hb : ∀ n,New n→n≤r) :
    @(XL New).Embedding (A r) (B r)
      (extStructure New spec pol (blockGraph (r+1)))
      (extStructure New spec pol (blockGraph (r+2))) := by
  let _ : (XL New).Structure (A r) := extStructure New spec pol (blockGraph (r+1))
  let _ : (XL New).Structure (B r) := extStructure New spec pol (blockGraph (r+2))
  refine {toEmbedding:=inc r,map_fun':=fun {_} f => f.elim,map_rel':=?_}
  intro n R v
  cases R with
  | inl R => cases R; exact inc_adj _ _
  | inr R =>
    have h := block_sigma (hb n R) v (spec n R)
    change (if pol n R then @SigmaOne.Realize GL n (B r) (graphStructure (blockGraph (r+2))) (spec n R) (inc r ∘ v)
      else ¬@SigmaOne.Realize GL n (B r) (graphStructure (blockGraph (r+2))) (spec n R) (inc r ∘ v)) ↔
      (if pol n R then @SigmaOne.Realize GL n (A r) (graphStructure (blockGraph (r+1))) (spec n R) v
      else ¬@SigmaOne.Realize GL n (A r) (graphStructure (blockGraph (r+1))) (spec n R) v)
    rw [←h]

/-- The finitary existential sentence with free parameters saying there
is a vertex neither equal nor adjacent to any of the named vertices. -/
def avoidF (r : ℕ) : GL.BoundedFormula (Fin (r+1)) 1 :=
  BoundedFormula.iInf fun i : Fin (r+1) => (eqF (.inr 0) (.inl i)).not ⊓ (edgeF (.inr 0) (.inl i)).not

theorem avoidF_qf (r : ℕ) : (avoidF r).IsQF :=
  qf_iInf _ (fun _ => (eqF_qf _ _).not.inf (edgeF_qf _ _).not)

def avoidSigma (r : ℕ) : SigmaOne GL (r+1) := SigmaOne.single (avoidF r) (avoidF_qf r)

theorem avoid_real {A : Type} (r : ℕ) (G : SimpleGraph A) (a : Fin (r+1)→A) :
    @SigmaOne.Realize GL (r+1) A (graphStructure G) (avoidSigma r) a ↔
      ∃ x : A, ∀ i, x≠a i ∧ ¬G.Adj x (a i) := by
  let _ : GL.Structure A := graphStructure G
  change (avoidSigma r).Realize a ↔ _
  rw [avoidSigma,SigmaOne.realize_single]
  have he (b : Fin 1→A) : (avoidF r).Realize a b ↔ (∀ i, b 0≠a i ∧ ¬G.Adj (b 0) (a i)) := by
    simp only [avoidF,BoundedFormula.realize_iInf,BoundedFormula.realize_inf,BoundedFormula.realize_not,
      eqF,edgeF,BoundedFormula.realize_bdEqual,BoundedFormula.realize_rel,Term.realize_var,Sum.elim_inr,Sum.elim_inl]
    rfl
  exact ⟨fun ⟨b,hb⟩ => ⟨b 0,(he b).mp hb⟩,fun ⟨x,hx⟩ => ⟨fun _ => x,(he _).mpr hx⟩⟩

def a (r : ℕ) (i : Fin (r+1)) : A r := (i,apex)

theorem avoid_false_A (r : ℕ) :
    ¬@SigmaOne.Realize GL (r+1) (A r) (graphStructure (blockGraph (r+1))) (avoidSigma r) (a r) := by
  rw [avoid_real]
  rintro ⟨⟨i,x⟩,h⟩
  rcases apex_dom x with hx|hx
  · exact (h i).1 (Prod.ext rfl hx)
  · exact (h i).2 ⟨rfl,hx⟩

theorem avoid_true_B (r : ℕ) :
    @SigmaOne.Realize GL (r+1) (B r) (graphStructure (blockGraph (r+2))) (avoidSigma r) (inc r ∘ a r) := by
  rw [avoid_real]
  refine ⟨(Fin.last (r+1),apex),fun i=>⟨?_,?_⟩⟩
  · intro h
    have h' : Fin.last (r+1)=i.castSucc := congrArg Prod.fst h
    exact Fin.castSucc_ne_last i h'.symm
  · intro h
    exact Fin.castSucc_ne_last i h.1.symm

/-- The arity hierarchy: even allowing arbitrarily many new relations,
if all their arities are ≤ r and all are uniformly Σ-inf-1/Π-inf-1
definable, the displayed original (r+1)-ary Π-inf-1 relation still has
no Σ-inf-1 definition. This quantifies over actual countably infinite
P4-free graphs and genuine expanded-language syntax. -/
theorem no_bounded_jump (r : ℕ) (New : ℕ→Type)
    (spec : ∀ n,New n→SigmaOne GL n) (pol : ∀ n,New n→Bool) (hb : ∀ n,New n→n≤r) :
    ¬∃ q : SigmaOne (XL New) (r+1), ∀ (V : Type) [Countable V] [Infinite V]
      (G : SimpleGraph V), P4Free G → ∀ a : Fin (r+1)→V,
      @SigmaOne.Realize (XL New) (r+1) V (extStructure New spec pol G) q a ↔
        ¬ @SigmaOne.Realize GL (r+1) V (graphStructure G) (avoidSigma r) a := by
  rintro ⟨q,hq⟩
  have : Infinite (A r) := Infinite.of_injective (fun u : U => (0,u)) (fun _ _ h => congrArg Prod.snd h)
  have : Infinite (B r) := Infinite.of_injective (fun u : U => (0,u)) (fun _ _ h => congrArg Prod.snd h)
  have ha := (hq (A r) (blockGraph (r+1)) (block_p4 _) (a r)).mpr (avoid_false_A r)
  have hb' := hq (B r) (blockGraph (r+2)) (block_p4 _) (inc r ∘ a r)
  let _ : (XL New).Structure (A r) := extStructure New spec pol (blockGraph (r+1))
  let _ : (XL New).Structure (B r) := extStructure New spec pol (blockGraph (r+2))
  let f := expandedInc r New spec pol hb
  have h := q.map f (a r) ha
  exact (hb'.mp h) (avoid_true_B r)

/-- Countability of the canonical new relation symbols. -/
theorem countable_jump_language : Countable JL.Symbols := by
  have : ∀ n : ℕ, Countable (Pat n) := Pat.countable
  let f : JL.Symbols→Unit ⊕ (Σ n : ℕ,Pat n) := fun s =>
    match s with
    | .inl ⟨_,h⟩ => h.elim
    | .inr ⟨_,.edge⟩ => .inl ()
    | .inr ⟨r,.nonembed T _ _ _⟩ => .inr ⟨r,T⟩
  apply Function.Injective.countable (f:=f)
  rintro (⟨_,h⟩|⟨_,x⟩) (⟨_,h'⟩|⟨_,y⟩) h0
  · exact h.elim
  · exact h.elim
  · exact h'.elim
  cases x <;> cases y
  · rfl
  · contradiction
  · contradiction
  · rename_i r r' T hi hn he T' hi' hn' he'
    have h1 := Sum.inr.inj h0
    have hr : r=r' := congrArg Sigma.fst h1
    subst r'
    have hT : T=T' := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    subst T'
    rfl

#print axioms countable_jump_language
#print axioms no_bounded_jump
#print axioms jump_sigma_one
end
end CographJump
