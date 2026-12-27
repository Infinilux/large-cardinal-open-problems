import SupportLosBridge

namespace UniformSupportChoice.LosBridge

universe u v w i x
variable {G : Type u} [Group G] {P : Type v} [MulAction G P]
variable {A : Type w} [MulAction G A] {I : Type i} {V : Type x}
variable {H : ℕ → Subgroup G} {child : A → A → Prop}
variable {Γ : Set P} {eval : A → V}

theorem realized_whole (hΓ : Γ.Nonempty) : RealizedSet H Γ (fun _ : I => True) := by
  refine ⟨Set.univ,⟨0,fun _ _ _ _ => Iff.rfl⟩,?_⟩
  funext i
  apply propext
  constructor
  · intro _
    obtain ⟨p,hp⟩ := hΓ
    exact ⟨p,hp,Set.mem_univ _⟩
  · intro _
    trivial

theorem realized_empty : RealizedSet H Γ (fun _ : I => False) := by
  refine ⟨∅,⟨0,fun _ _ _ _ => Iff.rfl⟩,?_⟩
  funext i
  apply propext
  exact ⟨False.elim,fun ⟨_,_,hf⟩ => hf⟩

theorem realized_union_graph (hH : Antitone H) {R S : I → V → Prop}
    (hR : RealizedGraph H child Γ eval R) (hS : RealizedGraph H child Γ eval S) :
    RealizedGraph H child Γ eval (fun i v => R i v ∨ S i v) := by
  obtain ⟨N,⟨⟨m,hm⟩,hN⟩,rfl⟩ := hR
  obtain ⟨T,⟨⟨n,hn⟩,hT⟩,rfl⟩ := hS
  refine ⟨N ∪ T,⟨⟨max m n,?_⟩,?_⟩,?_⟩
  · intro g hg p i a
    change ((g • p,(i,g • a)) ∈ N ∨ (g • p,(i,g • a)) ∈ T) ↔
      ((p,(i,a)) ∈ N ∨ (p,(i,a)) ∈ T)
    rw [hm g (hH (Nat.le_max_left _ _) hg),hn g (hH (Nat.le_max_right _ _) hg)]
  · rintro p i a (h|h)
    · exact hN _ _ _ h
    · exact hT _ _ _ h
  · funext i v
    apply propext
    constructor
    · rintro (⟨a,⟨p,hp,hN⟩,ha⟩|⟨a,⟨p,hp,hT⟩,ha⟩)
      · exact ⟨a,⟨p,hp,Or.inl hN⟩,ha⟩
      · exact ⟨a,⟨p,hp,Or.inr hT⟩,ha⟩
    · rintro ⟨a,⟨p,hp,(hN|hT)⟩,ha⟩
      · exact Or.inl ⟨a,⟨p,hp,hN⟩,ha⟩
      · exact Or.inr ⟨a,⟨p,hp,hT⟩,ha⟩

def constantGraphName (N : Set (P × I)) (a : A) : Set (P × (I × A)) :=
  {s | (s.1,s.2.1) ∈ N ∧ s.2.2 = a}

theorem realized_constant_graph (hH : Antitone H) {S : I → Prop}
    (hS : RealizedSet H Γ S) {a : A} (ha : HS H child a) :
    RealizedGraph H child Γ eval (fun i v => S i ∧ v = eval a) := by
  obtain ⟨N,⟨m,hm⟩,rfl⟩ := hS
  obtain ⟨n,hn⟩ := ha a .refl
  refine ⟨constantGraphName N a,⟨⟨max m n,?_⟩,?_⟩,?_⟩
  · intro g hg p i b
    have he := hn g (hH (Nat.le_max_right _ _) hg)
    have hbe : g • b = a ↔ b = a := by
      constructor
      · intro hb
        have hh := congrArg (fun t : A => g⁻¹ • t) (hb.trans he.symm)
        simpa only [inv_smul_smul] using hh
      · intro hb
        rw [hb]
        exact he
    change ((g • p,i) ∈ N ∧ g • b = a) ↔ ((p,i) ∈ N ∧ b = a)
    rw [hm g (hH (Nat.le_max_left _ _) hg),hbe]
  · rintro p i b ⟨_,hb⟩
    change b = a at hb
    exact hb.symm ▸ ha
  · funext i v
    apply propext
    constructor
    · rintro ⟨⟨p,hp,hN⟩,rfl⟩
      exact ⟨a,⟨p,hp,hN,rfl⟩,rfl⟩
    · rintro ⟨b,⟨p,hp,hN,hb⟩,hv⟩
      change b = a at hb
      exact ⟨⟨p,hp,hN⟩,(hb ▸ hv).symm⟩

section ConditionAlgebra
variable [Preorder P]

def InterName (S T : Set (P × I)) : Set (P × I) :=
  {q | ∃ p r, q.1 ≤ p ∧ q.1 ≤ r ∧ (p,q.2) ∈ S ∧ (r,q.2) ∈ T}

def Compatible (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q

/-- A condition belongs to the negative code exactly where it is
incompatible with every condition carrying the positive entry. -/
def NegName (N : Set (P × I)) : Set (P × I) :=
  {q | ∀ p, (p,q.2) ∈ N → ¬Compatible q.1 p}

def Decisions (N : Set (P × I)) (i : I) : Set P :=
  {p | (∃ q, p ≤ q ∧ (q,i) ∈ N) ∨ (p,i) ∈ NegName N}

theorem decisions_dense (N : Set (P × I)) (i : I) :
    ∀ p : P, ∃ p' ∈ Decisions N i, p' ≤ p := by
  intro p
  by_cases h : ∃ q, (q,i) ∈ N ∧ Compatible p q
  · obtain ⟨q,hq,r,hr,hqr⟩ := h
    exact ⟨r,Or.inl ⟨q,hqr,hq⟩,hr⟩
  · exact ⟨p,Or.inr (fun q hq hc => h ⟨q,hq,hc⟩),le_rfl⟩

/-- The generic meets the just-proved ground dense decisions for each
supported ground name. No meeting property for arbitrary external sets
is requested. -/
structure CodeGeneric (H : ℕ → Subgroup G) (Γ : Set P) : Prop where
  nonempty : Γ.Nonempty
  upwards : ∀ {p q}, p ∈ Γ → p ≤ q → q ∈ Γ
  directed : ∀ p ∈ Γ, ∀ q ∈ Γ, ∃ r ∈ Γ, r ≤ p ∧ r ≤ q
  meetsDecisions :
    ∀ (N : Set (P × I)), (∃ m, GroundFixedAt H m N) →
      ∀ i, ∃ p ∈ Γ, p ∈ Decisions N i

theorem compatible_smul
    (hact : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (g : G) (p q : P) :
    Compatible (g • p) (g • q) ↔ Compatible p q := by
  constructor
  · rintro ⟨r,hrp,hrq⟩
    have hp := (hact g⁻¹ r (g • p)).mpr hrp
    have hq := (hact g⁻¹ r (g • q)).mpr hrq
    exact ⟨g⁻¹ • r,by simpa only [inv_smul_smul] using hp,
      by simpa only [inv_smul_smul] using hq⟩
  · rintro ⟨r,hrp,hrq⟩
    exact ⟨g • r,(hact g r p).mpr hrp,(hact g r q).mpr hrq⟩

theorem negName_fixed
    (hact : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    {m : ℕ} {N : Set (P × I)} (hN : GroundFixedAt H m N) :
    GroundFixedAt H m (NegName N) := by
  intro g hg p i
  constructor
  · intro h q hq hc
    have h' := h (g • q) ((hN g hg q i).mpr hq)
    exact h' ((compatible_smul hact g p q).mpr hc)
  · intro h q hq hc
    have hqq : (g⁻¹ • q,i) ∈ N := by
      have he := hN g hg (g⁻¹ • q) i
      rw [smul_inv_smul] at he
      exact he.mp hq
    apply h _ hqq
    apply (compatible_smul hact g p (g⁻¹ • q)).mp
    simpa only [smul_inv_smul] using hc

theorem interName_fixed
    (hact : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (hH : Antitone H) {m n : ℕ} {S T : Set (P × I)}
    (hs : GroundFixedAt H m S) (ht : GroundFixedAt H n T) :
    GroundFixedAt H (max m n) (InterName S T) := by
  intro g hg p i
  have hsg := hs g (hH (Nat.le_max_left _ _) hg)
  have htg := ht g (hH (Nat.le_max_right _ _) hg)
  constructor
  · rintro ⟨r,s,hr,hs',hR,hS⟩
    have hr' := (hact g⁻¹ (g • p) r).mpr hr
    have hs'' := (hact g⁻¹ (g • p) s).mpr hs'
    have hRR := hsg (g⁻¹ • r) i
    have hSS := htg (g⁻¹ • s) i
    rw [smul_inv_smul] at hRR hSS
    exact ⟨g⁻¹ • r,g⁻¹ • s,by simpa only [inv_smul_smul] using hr',
      by simpa only [inv_smul_smul] using hs'',hRR.mp hR,hSS.mp hS⟩
  · rintro ⟨r,s,hr,hs',hR,hS⟩
    exact ⟨g • r,g • s,(hact g p r).mpr hr,(hact g p s).mpr hs',
      (hsg r i).mpr hR,(htg s i).mpr hS⟩

theorem realized_inter
    (hact : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (hH : Antitone H) (hΓ : CodeGeneric (I := I) H Γ) {S T : I → Prop}
    (hs : RealizedSet H Γ S) (ht : RealizedSet H Γ T) :
    RealizedSet H Γ (fun i => S i ∧ T i) := by
  obtain ⟨N,⟨m,hm⟩,rfl⟩ := hs
  obtain ⟨M,⟨n,hn⟩,rfl⟩ := ht
  refine ⟨InterName N M,⟨max m n,interName_fixed hact hH hm hn⟩,?_⟩
  funext i
  apply propext
  constructor
  · rintro ⟨⟨p,hp,hN⟩,⟨q,hq,hM⟩⟩
    obtain ⟨r,hr,hrp,hrq⟩ := hΓ.directed p hp q hq
    exact ⟨r,hr,p,q,hrp,hrq,hN,hM⟩
  · rintro ⟨r,hr,p,q,hrp,hrq,hN,hM⟩
    exact ⟨⟨p,hΓ.upwards hr hrp,hN⟩,⟨q,hΓ.upwards hr hrq,hM⟩⟩

theorem realized_complement
    (hact : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (hΓ : CodeGeneric (I := I) H Γ) {S : I → Prop} (hs : RealizedSet H Γ S) :
    RealizedSet H Γ (fun i => ¬S i) := by
  obtain ⟨N,⟨m,hm⟩,rfl⟩ := hs
  refine ⟨NegName N,⟨m,negName_fixed hact hm⟩,?_⟩
  funext i
  apply propext
  constructor
  · intro h
    obtain ⟨p,hp,hd⟩ := hΓ.meetsDecisions N ⟨m,hm⟩ i
    rcases hd with ⟨q,hpq,hN⟩ | hneg
    · exact (h ⟨q,hΓ.upwards hp hpq,hN⟩).elim
    · exact ⟨p,hp,hneg⟩
  · rintro ⟨p,hp,hneg⟩ ⟨q,hq,hN⟩
    obtain ⟨r,_,hrp,hrq⟩ := hΓ.directed p hp q hq
    exact hneg q hN ⟨r,hrp,hrq⟩

/-- The ordinary W-admissibility operations follow from explicit names,
generic decisions and available HS representatives of individual values. -/
theorem closure_of_generic
    (hact : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (hH : Antitone H) (hΓ : CodeGeneric (I := I) H Γ)
    (hV : ∀ v : V, ∃ a, HS H child a ∧ eval a = v) :
    RealizationClosure (I := I) H child Γ eval where
  whole := realized_whole hΓ.nonempty
  empty := realized_empty
  inter := realized_inter hact hH hΓ
  compl := realized_complement hact hΓ
  const := by
    intro S hS v
    obtain ⟨a,ha,hev⟩ := hV v
    exact hev ▸ realized_constant_graph hH hS ha
  unionGraph := realized_union_graph hH

end ConditionAlgebra

#print axioms UniformSupportChoice.LosBridge.decisions_dense
#print axioms UniformSupportChoice.LosBridge.closure_of_generic

end UniformSupportChoice.LosBridge

