
import KYImageValueNames

/-! The formula tested in the §5 finite descendant pool says
`b ∈ E(f)(η)` using two actual graph memberships. -/
namespace KYForcingNames.Name

open KYForcingNames.FirstOrder KYForcingNames.Atomic KYCohenNames.ChoiceTruth
open Relation
universe u v

def imageMemberF : Formula 4 :=
  .exists_ (.exists_ (.conj (graphF 3 4 1) (.conj (graphF 1 5 0) (.member 2 0))))

theorem sat_imageMemberF {M : Set ZFSet.{u}} (hM : TransitiveValues M)
    {b E f η : ZFSet.{u}} (_hb : b ∈ M) (hE : E ∈ M) (hf : f ∈ M) (hη : η ∈ M) :
    Sat M imageMemberF (Fin.cons b (tripleEnv E f η)) ↔
      ∃ U y, ZFSet.pair f U ∈ E ∧ ZFSet.pair η y ∈ U ∧ b ∈ y := by
  constructor
  · rintro ⟨U,hU,y,hy,hEU,hUy,hby⟩
    exact ⟨U,y,
      (sat_graphF hM (Fin.cons y (Fin.cons U (Fin.cons b (tripleEnv E f η)))) 3 4 1 hE hf hU).mp hEU,
      (sat_graphF hM (Fin.cons y (Fin.cons U (Fin.cons b (tripleEnv E f η)))) 1 5 0 hU hη hy).mp hUy,
      hby⟩
  · rintro ⟨U,y,hEU,hUy,hby⟩
    have hU : U ∈ M :=
      hM (ZFSet.mem_pair.mpr (Or.inr rfl)) (hM (ZFSet.mem_pair.mpr (Or.inr rfl) :
        ({f,U} : ZFSet.{u}) ∈ ZFSet.pair f U) (hM hEU hE))
    have hy : y ∈ M :=
      hM (ZFSet.mem_pair.mpr (Or.inr rfl)) (hM (ZFSet.mem_pair.mpr (Or.inr rfl) :
        ({η,y} : ZFSet.{u}) ∈ ZFSet.pair η y) (hM hUy hU))
    exact ⟨U,hU,y,hy,
      (sat_graphF hM (Fin.cons y (Fin.cons U (Fin.cons b (tripleEnv E f η)))) 3 4 1 hE hf hU).mpr hEU,
      (sat_graphF hM (Fin.cons y (Fin.cons U (Fin.cons b (tripleEnv E f η)))) 1 5 0 hU hη hy).mpr hUy,
      hby⟩

variable {P : Type u} [Preorder P]

noncomputable def nestedValueName (W : Set (Name P)) (E f η : Name P) : Name P :=
  witnessValueName W E imageMemberF (tripleEnv E f η)

omit [Preorder P] in
theorem descendant_mem_pool {W : Set (Name P)}
    (closed : ∀ ⦃x y⦄, x ∈ W → Child y x → y ∈ W)
    {E : Name P} (hE : E ∈ W) {b : Name P} (hb : b ∈ descendants E) : b ∈ W := by
  change ReflTransGen Child b E at hb
  induction hb with
  | refl => exact hE
  | tail _ he ih => exact ih (closed hE he)

omit [Preorder P] in
theorem values_are_transitive (W : Set (Name P)) (Γ : Set P)
    (closed : ∀ ⦃x y⦄, x ∈ W → Child y x → y ∈ W) :
    TransitiveValues (values W Γ) := by
  intro a b hab hb
  obtain ⟨t,ht,rfl⟩ := hb
  obtain ⟨p,_,q,hq,he⟩ := (mem_val_iff Γ t a).mp hab
  exact ⟨q,closed ht ⟨p,hq⟩,he⟩

theorem val_nestedValueName {W : Set (Name P)} {Γ : Set P}
    (generic : GenericOver (obligations W W) Γ)
    (closed : ∀ ⦃x y⦄, x ∈ W → Child y x → y ∈ W)
    {E f η : Name P} (hE : E∈W) (hf : f∈W) (hη : η∈W)
    (U a : ZFSet.{u})
    (hOuter : ZFSet.pair (val Γ f) U ∈ val Γ E)
    (hInner : ZFSet.pair (val Γ η) a ∈ U)
    (uOuter : ∀ v, ZFSet.pair (val Γ f) v ∈ val Γ E → v=U)
    (uInner : ∀ v, ZFSet.pair (val Γ η) v ∈ U → v=a) :
    val Γ (nestedValueName W E f η) = a := by
  have hPool : EnvIn W (tripleEnv E f η) := envIn_cons hE (envIn_cons hf (envIn_cons hη (fun j => Fin.elim0 j)))
  have hBelow : ∀ b ∈ a, ReflTransGen (fun x y : ZFSet.{u} => x ∈ y) b (val Γ E) := by
    intro b hb
    have d₁ : a ∈ ({val Γ η,a} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inr rfl)
    have d₂ : ({val Γ η,a} : ZFSet.{u}) ∈ ZFSet.pair (val Γ η) a := ZFSet.mem_pair.mpr (Or.inr rfl)
    have d₃ : U ∈ ({val Γ f,U} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inr rfl)
    have d₄ : ({val Γ f,U} : ZFSet.{u}) ∈ ZFSet.pair (val Γ f) U := ZFSet.mem_pair.mpr (Or.inr rfl)
    have h₁ : ReflTransGen (fun x y : ZFSet.{u} => x ∈ y) b a := .single hb
    exact (((((h₁.tail d₁).tail d₂).tail hInner).tail d₃).tail d₄).tail hOuter
  apply val_witnessValueName_of_descendants W Γ generic closed imageMemberF _ hPool E hE a hBelow
  intro b hb
  have hv : val Γ ∘ Fin.cons b (tripleEnv E f η) =
      Fin.cons (val Γ b) (tripleEnv (val Γ E) (val Γ f) (val Γ η)) := by
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    refine Fin.cases rfl (fun k => ?_) i
    exact Fin.cases rfl (fun l => Fin.cases rfl (fun i => Fin.elim0 i) l) k
  rw [hv,sat_imageMemberF (values_are_transitive W Γ closed)
    ⟨b,descendant_mem_pool closed hE hb,rfl⟩ ⟨E,hE,rfl⟩ ⟨f,hf,rfl⟩ ⟨η,hη,rfl⟩]
  constructor
  · rintro ⟨v,c,hv',hc,hb'⟩
    rw [uOuter v hv'] at hc
    exact uInner c hc ▸ hb'
  · intro h
    exact ⟨U,a,hOuter,hInner,h⟩

variable {G : Type v} [Group G] [MulAction G P]

theorem smul_nestedValueName {W : Set (Name P)}
    (invar : ∀ (g : G) ⦃x : Name P⦄, x∈W → g • x∈W)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p≤q)
    (g : G) {E f η : Name P} (hE : g • E=E) (hη : g • η=η) :
    g • nestedValueName W E f η = nestedValueName W E (g • f) η := by
  unfold nestedValueName
  rw [smul_witnessValueName W invar ord g E hE]
  congr 1
  funext j
  refine Fin.cases hE (fun i => ?_) j
  exact Fin.cases rfl (fun k => Fin.cases hη (fun i => Fin.elim0 i) k) i

/-- Unlike an assumption about all generic filters through one
condition, this is a calculation in the single given Γ. The original
guard is not a premise, and no moved condition is needed to establish
this value once the two actual graph memberships are known. -/
theorem val_smul_nestedValueName {W : Set (Name P)} {Γ : Set P}
    (generic : GenericOver (obligations W W) Γ)
    (closed : ∀ ⦃x y⦄, x∈W → Child y x → y∈W)
    (invar : ∀ (g : G) ⦃x : Name P⦄, x∈W → g • x∈W)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p≤q)
    {E f η : Name P} (hE : E∈W) (hf : f∈W) (hη : η∈W)
    (g : G) (fixE : g • E=E) (fixη : g • η=η) (U a : ZFSet.{u})
    (hOuter : ZFSet.pair (val Γ (g • f)) U ∈ val Γ E)
    (hInner : ZFSet.pair (val Γ η) a ∈ U)
    (uOuter : ∀ v, ZFSet.pair (val Γ (g • f)) v ∈ val Γ E → v=U)
    (uInner : ∀ v, ZFSet.pair (val Γ η) v ∈ U → v=a) :
    val Γ (g • nestedValueName W E f η) = a := by
  rw [smul_nestedValueName invar ord g fixE fixη]
  exact val_nestedValueName generic closed hE (invar g hf) hη U a hOuter hInner uOuter uInner

theorem hs_nestedValueName (W : Set (Name P))
    (invar : ∀ (g : G) ⦃x : Name P⦄, x∈W → g • x∈W)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p≤q)
    (S : Set (Subgroup G)) (H : Subgroup G) (hH : H ∈ S)
    (up : ∀ {U V : Subgroup G}, U∈S → U≤V → V∈S)
    {E f η : Name P} (hE : HS S E)
    (fixE : ∀ g ∈ H, g • E=E) (fixf : ∀ g ∈ H, g • f=f) (fixη : ∀ g ∈ H, g • η=η) :
    HS S (nestedValueName W E f η) := by
  apply hs_witnessValueName W invar ord S H hH up E hE fixE
  intro g hg j
  refine Fin.cases (fixE g hg) (fun i => ?_) j
  exact Fin.cases (fixf g hg) (fun k => Fin.cases (fixη g hg) (fun i => Fin.elim0 i) k) i

#print axioms KYForcingNames.Name.sat_imageMemberF
#print axioms KYForcingNames.Name.val_smul_nestedValueName
end KYForcingNames.Name

