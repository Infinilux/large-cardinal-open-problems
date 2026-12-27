import KYDescendantNames
import KYCohenNoChoice

/-! Recover a value-name by forcing comprehension over the actual small
hereditary closure of a graph name. This avoids a symmetric maximum
principle. -/
namespace KYForcingNames.Name

open Set Relation
open KYForcingNames.FirstOrder KYForcingNames.Atomic
universe u v
variable {P : Type u}

/-- Every ambient membership descendant of the evaluated value is itself
the evaluation of an actual descendant name. -/
theorem evaluated_descendant_lift (F : Set P) (x : Name P) (a : ZFSet.{u})
    (h : ReflTransGen (fun y z : ZFSet.{u} => y ∈ z) a (val F x)) :
    ∃ y ∈ descendants x, val F y = a := by
  induction x using child_wf.induction with
  | h x ih =>
    rcases h.cases_tail with he | ⟨b, hb, hm⟩
    · exact ⟨x, ReflTransGen.refl, he⟩
    · obtain ⟨p, hp, z, hz, rfl⟩ := (mem_val_iff F x b).1 hm
      obtain ⟨y, hy, he⟩ := ih z ⟨p,hz⟩ hb
      exact ⟨y, ReflTransGen.tail hy ⟨p,hz⟩, he⟩

/-- At a literal pair in the evaluated graph, every member of the second
coordinate already has a descendant name of the original graph name. -/
theorem member_of_graphValue_lifts (F : Set P) (x : Name P)
    (i a b : ZFSet.{u}) (hgraph : ZFSet.pair i a ∈ val F x) (hb : b ∈ a) :
    ∃ y ∈ descendants x, val F y = b := by
  apply evaluated_descendant_lift F x b
  have hsecond : a ∈ ({i,a} : ZFSet) := ZFSet.mem_pair.2 (Or.inr rfl)
  have hpair : ({i,a} : ZFSet) ∈ ZFSet.pair i a := ZFSet.mem_pair.2 (Or.inr rfl)
  have step : ReflTransGen (fun y z : ZFSet.{u} => y ∈ z) b a := .single hb
  exact ((step.tail hsecond).tail hpair).tail hgraph

variable [Preorder P]

noncomputable def witnessValueName (W : Set (Name P)) (x : Name P)
    {n : Nat} (φ : Formula (n+1)) (ρ : Fin n → Name P) : Name P :=
  descendantName x (fun p y => Forces W φ p (Fin.cons y ρ))

/-- The literal condition-refined descendant name evaluates to the desired
set once the graph equation is expressed by the tested formula. Both
directions of the choice of its entries use the same actual generic. -/
theorem val_witnessValueName_of_descendants (W : Set (Name P)) (F : Set P)
    (generic : GenericOver (obligations W W) F)
    (closed : ∀ ⦃x y⦄, x ∈ W → Child y x → y ∈ W)
    {n : Nat} (φ : Formula (n+1)) (ρ : Fin n → Name P) (hρ : EnvIn W ρ)
    (x : Name P) (hx : x ∈ W) (a : ZFSet.{u})
    (beneath : ∀ b ∈ a, ReflTransGen (fun y z : ZFSet.{u} => y ∈ z) b (val F x))
    (test : ∀ y ∈ descendants x,
      Sat (values W F) φ (val F ∘ Fin.cons y ρ) ↔ val F y ∈ a) :
    val F (witnessValueName W x φ ρ) = a := by
  have helper : ∀ {x y : Name P}, ReflTransGen Child y x → x ∈ W → y ∈ W := by
    intro x y hy
    induction hy with
    | refl => exact id
    | tail _ hEdge ih => intro hlast; exact ih (closed hlast hEdge)
  have closedDesc : ∀ y ∈ descendants x, y ∈ W := fun _ hy => helper hy hx
  apply val_descendantName F x _ a
  · intro p hp y hy hf
    exact (test y hy).1 ((truth_childClosed W F generic closed φ _
      (envIn_cons (closedDesc y hy) hρ)).1 ⟨p,hp,hf⟩)
  · intro b hb
    obtain ⟨y,hy,hev⟩ := evaluated_descendant_lift F x b (beneath b hb)
    have hs := (test y hy).2 (hev.symm ▸ hb)
    obtain ⟨p,hp,hf⟩ := (truth_childClosed W F generic closed φ _
      (envIn_cons (closedDesc y hy) hρ)).2 hs
    exact ⟨y,hy,p,hp,hf,hev⟩

theorem val_witnessValueName (W : Set (Name P)) (F : Set P)
    (generic : GenericOver (obligations W W) F)
    (closed : ∀ ⦃x y⦄, x ∈ W → Child y x → y ∈ W)
    {n : Nat} (φ : Formula (n+1)) (ρ : Fin n → Name P) (hρ : EnvIn W ρ)
    (x : Name P) (hx : x ∈ W) (i a : ZFSet.{u})
    (hgraph : ZFSet.pair i a ∈ val F x)
    (test : ∀ y ∈ descendants x,
      Sat (values W F) φ (val F ∘ Fin.cons y ρ) ↔ val F y ∈ a) :
    val F (witnessValueName W x φ ρ) = a := by
  apply val_witnessValueName_of_descendants W F generic closed φ ρ hρ x hx a _ test
  intro b hb
  have hsecond : a ∈ ({i,a} : ZFSet) := ZFSet.mem_pair.2 (Or.inr rfl)
  have hpair : ({i,a} : ZFSet) ∈ ZFSet.pair i a := ZFSet.mem_pair.2 (Or.inr rfl)
  have step : ReflTransGen (fun y z : ZFSet.{u} => y ∈ z) b a := .single hb
  exact ((step.tail hsecond).tail hpair).tail hgraph

variable {G : Type v} [Group G] [MulAction G P]

/-- Translate the guard, all parameters, and the witness name together.
There is no requirement that the original guard also be in the same
generic as its translate. -/
theorem smul_witnessValueName (W : Set (Name P))
    (invariant : ∀ (g : G) ⦃x : Name P⦄, x ∈ W → g • x ∈ W)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (g : G) (x : Name P) (hx : g • x = x)
    {n : Nat} (φ : Formula (n+1)) (ρ : Fin n → Name P) :
    g • witnessValueName W x φ ρ = witnessValueName W x φ (actEnv g ρ) := by
  apply eq_iff_entries.mpr
  ext v
  rcases v with ⟨p,a⟩
  simp only [entries_smul, witnessValueName]
  rw [mem_entries_descendantName]
  constructor
  · rintro ⟨⟨r,b⟩, hr, he⟩
    have hpr : g • r = p := congrArg Prod.fst he
    have hab : g • b = a := congrArg Prod.snd he
    obtain ⟨hb, hd⟩ := (mem_entries_descendantName _ _ _ _).1 hr
    rw [← hpr, ← hab]
    refine ⟨(fixed_descendants g hx).2 hb, ?_⟩
    rw [← actEnv_cons]
    exact (symmetry W invariant ord φ g r _).2 hd
  · rintro ⟨ha, hd⟩
    have hp : g • (g⁻¹ • p) = p := smul_inv_smul _ _
    have hb : g • (g⁻¹ • a) = a := smul_inv_smul _ _
    refine ⟨(g⁻¹ • p,g⁻¹ • a), (mem_entries_descendantName _ _ _ _).2 ⟨?_,?_⟩,
      Prod.ext hp hb⟩
    · apply (fixed_descendants g hx).1
      rwa [hb]
    · apply (symmetry W invariant ord φ g _ _).1
      rwa [actEnv_cons,hp,hb]

/-- Hereditary symmetry of the witness name follows from a common support
for the anchor and finite parameter tuple and from forcing symmetry. -/
theorem hs_witnessValueName (W : Set (Name P))
    (invariant : ∀ (g : G) ⦃x : Name P⦄, x ∈ W → g • x ∈ W)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (S : Set (Subgroup G)) (H : Subgroup G) (hH : H ∈ S)
    (up : ∀ {U V : Subgroup G}, U ∈ S → U ≤ V → V ∈ S)
    (x : Name P) (hx : HS S x) (hfix : ∀ g ∈ H, g • x = x)
    {n : Nat} (φ : Formula (n+1)) (ρ : Fin n → Name P)
    (hρ : ∀ g ∈ H, ∀ j, g • ρ j = ρ j) :
    HS S (witnessValueName W x φ ρ) := by
  apply (hs_iff _ _).2
  constructor
  · apply up hH
    intro g hg
    apply MulAction.mem_stabilizer_iff.mpr
    have he : actEnv g ρ = ρ := funext (hρ g hg)
    rw [smul_witnessValueName W invariant ord g x (hfix g hg),he]
  · rintro y ⟨p,hp⟩
    exact descendants_hs hx ((mem_entries_descendantName x _ p y).1 hp).1

#print axioms evaluated_descendant_lift
#print axioms val_witnessValueName
#print axioms smul_witnessValueName
#print axioms hs_witnessValueName

end KYForcingNames.Name
