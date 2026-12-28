import KYOriginal33RankTransfer
import KYSyntacticHartogs
import KYPortableCheckFormation

/-! Rank-fragment well-orders, order-isomorphisms, and initial ordinals.
Their syntax is interpreted on transitive subdomains without assuming ZF
for a fragment or target. -/
namespace KYGroundModel.FiniteRowTransfer

open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF ZFSyntax GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop)

structure FragmentBij (f a b : A) : Prop where
  entries : ∀ p, R p f → ∃ x, R x a ∧ ∃ y, R y b ∧ NativePair R p x y
  total : ∀ x, R x a → ∃ y, R y b ∧ Edge R f x y
  onto : ∀ y, R y b → ∃ x, R x a ∧ Edge R f x y
  single : ∀ x y z, Edge R f x y → Edge R f x z → y=z
  one : ∀ x y z, Edge R f x z → Edge R f y z → x=y

def fragmentBijAt {n} (f a b : Fin n) : Formula n :=
  (ba f (be a.succ (be b.succ.succ (GroundDischarge.pairAt 2 1 0)))).and
  ((ba a (be b.succ (pairMemAt f.succ.succ 1 0))).and
  ((ba b (be a.succ (pairMemAt f.succ.succ 0 1))).and
   ((functionalAt f).and (Axioms.all (Axioms.all (Axioms.all
    (Axioms.imp ((pairMemAt f.succ.succ.succ 2 0).and (pairMemAt f.succ.succ.succ 1 0))
      (.eq 2 1))))))))

theorem realize_fragmentBijAt {n} (f a b : Fin n) (ρ : Fin n → A) :
    realize R (fragmentBijAt f a b) ρ ↔ FragmentBij R (ρ f) (ρ a) (ρ b) := by
  simp only [fragmentBijAt,realize_ba,realize_be,realize_pair,realize_edge,
    realize_functional,Functional,Axioms.realize_all,Axioms.realize_imp,realize]
  change ((∀ p, R p (ρ f) → ∃ x, R x (ρ a) ∧ ∃ y, R y (ρ b) ∧ NativePair R p x y) ∧
    (∀ x, R x (ρ a) → ∃ y, R y (ρ b) ∧ Edge R (ρ f) x y) ∧
    (∀ y, R y (ρ b) → ∃ x, R x (ρ a) ∧ Edge R (ρ f) x y) ∧
    (∀ x y z, Edge R (ρ f) x y → Edge R (ρ f) x z → y=z) ∧
    (∀ x y z, (Edge R (ρ f) x z ∧ Edge R (ρ f) y z) → x=y)) ↔ _
  exact ⟨fun ⟨h₀,h₁,h₂,h₃,h₄⟩ => ⟨h₀,h₁,h₂,h₃,fun _ _ _ h h' => h₄ _ _ _ ⟨h,h'⟩⟩,
    fun h => ⟨h.entries,h.total,h.onto,h.single,fun _ _ _ h' => h.one _ _ _ h'.1 h'.2⟩⟩

variable {D : A → Prop}

theorem fragmentBij_restrict_iff (tr : Transitive R D) (f a b : Subtype D) :
    FragmentBij (On R) f a b ↔ FragmentBij R f.val a.val b.val := by
  constructor
  · intro h
    constructor
    · intro p hp
      let p' : Subtype D := ⟨p,tr hp f.property⟩
      obtain ⟨x,hx,y,hy,ep⟩ := h.entries p' hp
      exact ⟨x.val,hx,y.val,hy,(pair_subtype_iff tr p' x y).1 ep⟩
    · intro x hx
      let x' : Subtype D := ⟨x,tr hx a.property⟩
      obtain ⟨y,hy,he⟩ := h.total x' hx
      exact ⟨y.val,hy,(edge_subtype_iff tr f x' y).1 he⟩
    · intro y hy
      let y' : Subtype D := ⟨y,tr hy b.property⟩
      obtain ⟨x,hx,he⟩ := h.onto y' hy
      exact ⟨x.val,hx,(edge_subtype_iff tr f x y').1 he⟩
    · intro x y z hy hz
      obtain ⟨hx,hy'⟩ := edge_mem_coordinates tr f.property hy
      have hz' := (edge_mem_coordinates tr f.property hz).2
      exact congrArg Subtype.val (h.single ⟨x,hx⟩ ⟨y,hy'⟩ ⟨z,hz'⟩
        ((edge_subtype_iff tr f ⟨x,hx⟩ ⟨y,hy'⟩).2 hy)
        ((edge_subtype_iff tr f ⟨x,hx⟩ ⟨z,hz'⟩).2 hz))
    · intro x y z hx hy
      obtain ⟨hx',hz⟩ := edge_mem_coordinates tr f.property hx
      have hy' := (edge_mem_coordinates tr f.property hy).1
      exact congrArg Subtype.val (h.one ⟨x,hx'⟩ ⟨y,hy'⟩ ⟨z,hz⟩
        ((edge_subtype_iff tr f ⟨x,hx'⟩ ⟨z,hz⟩).2 hx)
        ((edge_subtype_iff tr f ⟨y,hy'⟩ ⟨z,hz⟩).2 hy))
  · intro h
    constructor
    · intro p hp
      obtain ⟨x,hx,y,hy,ep⟩ := h.entries p.val hp
      let x' : Subtype D := ⟨x,tr hx a.property⟩
      let y' : Subtype D := ⟨y,tr hy b.property⟩
      exact ⟨x',hx,y',hy,(pair_subtype_iff tr p x' y').2 ep⟩
    · intro x hx
      obtain ⟨y,hy,he⟩ := h.total x.val hx
      let y' : Subtype D := ⟨y,tr hy b.property⟩
      exact ⟨y',hy,(edge_subtype_iff tr f x y').2 he⟩
    · intro y hy
      obtain ⟨x,hx,he⟩ := h.onto y.val hy
      let x' : Subtype D := ⟨x,tr hx a.property⟩
      exact ⟨x',hx,(edge_subtype_iff tr f x' y).2 he⟩
    · intro x y z hy hz
      exact Subtype.ext (h.single _ _ _ ((edge_subtype_iff tr f x y).1 hy)
        ((edge_subtype_iff tr f x z).1 hz))
    · intro x y z hx hy
      exact Subtype.ext (h.one _ _ _ ((edge_subtype_iff tr f x z).1 hx)
        ((edge_subtype_iff tr f y z).1 hy))

variable (M : WModelOfZF R)

theorem fragmentBij_iff_coded (f a b : A) :
    FragmentBij R f a b ↔ CodedBijection R M a b f := by
  have he (x y : A) : Edge R f x y ↔ ordEdge R M f x y := by
    constructor
    · rintro ⟨p,hp,ep⟩
      have h := (InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).1 ep
      change R (pair R M x y) f
      exact h ▸ hp
    · intro h
      exact ⟨_,h,(InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).2 rfl⟩
  constructor
  · intro h
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := h.total x hx
      exact ⟨y,hy,(he _ _).1 hxy⟩
    · intro p hp
      obtain ⟨x,hx,y,hy,e⟩ := h.entries p hp
      exact ⟨x,y,hx,hy,(InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).1 e⟩
    · intro x y z hy hz
      exact h.single x y z ((he _ _).2 hy) ((he _ _).2 hz)
    · intro x y z hx hy
      exact h.one x y z ((he _ _).2 hx) ((he _ _).2 hy)
    · intro y hy
      obtain ⟨x,hx,hxy⟩ := h.onto y hy
      exact ⟨x,hx,(he _ _).1 hxy⟩
  · intro h
    constructor
    · intro p hp
      obtain ⟨x,y,hx,hy,e⟩ := h.entries p hp
      exact ⟨x,hx,y,hy,(InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).2 e⟩
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := h.total x hx
      exact ⟨y,hy,(he _ _).2 hxy⟩
    · intro y hy
      obtain ⟨x,hx,hxy⟩ := h.onto y hy
      exact ⟨x,hx,(he _ _).2 hxy⟩
    · intro x y z hy hz
      exact h.single x y z ((he _ _).1 hy) ((he _ _).1 hz)
    · intro x y z hx hy
      exact h.one x y z ((he _ _).1 hx) ((he _ _).1 hy)

#print axioms realize_fragmentBijAt
#print axioms fragmentBij_restrict_iff
#print axioms fragmentBij_iff_coded
end
end KYGroundModel.FiniteRowTransfer
