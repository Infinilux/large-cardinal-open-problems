import KYOriginal33BoundedBijection
import KYSyntacticSeedMeasure

/-! Transfer of the Dedekind-finiteness test in the published §3.3 proof,
and the final closure contradiction once an actual countable injection
into the image set has been found. The target need not satisfy ZF. -/
namespace KYGroundModel.FiniteRowTransfer
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open ZFSyntax InternalZF GroundHS
set_option Elab.async false
set_option maxHeartbeats 650000
universe u
variable {A : Type u} (R : A → A → Prop)

structure FragmentInj (f a b : A) : Prop where
  entries : ∀ p, R p f → ∃ x, R x a ∧ ∃ y, R y b ∧ NativePair R p x y
  total : ∀ x, R x a → ∃ y, R y b ∧ Edge R f x y
  single : ∀ x y z, Edge R f x y → Edge R f x z → y=z
  one : ∀ x y z, Edge R f x z → Edge R f y z → x=y

def fragmentInjAt {n} (f a b : Fin n) : Formula n :=
  (ba f (be a.succ (be b.succ.succ (GroundDischarge.pairAt 2 1 0)))).and
  ((ba a (be b.succ (pairMemAt f.succ.succ 1 0))).and
   ((functionalAt f).and (Axioms.all (Axioms.all (Axioms.all
    (Axioms.imp ((pairMemAt f.succ.succ.succ 2 0).and (pairMemAt f.succ.succ.succ 1 0))
      (.eq 2 1)))))))

theorem realize_fragmentInjAt {n} (f a b : Fin n) (ρ : Fin n → A) :
    realize R (fragmentInjAt f a b) ρ ↔ FragmentInj R (ρ f) (ρ a) (ρ b) := by
  simp only [fragmentInjAt,realize_ba,realize_be,realize_pair,realize_edge,
    realize_functional,Functional,Axioms.realize_all,Axioms.realize_imp,realize]
  exact ⟨fun ⟨h₀,h₁,h₂,h₃⟩ => ⟨h₀,h₁,h₂,fun _ _ _ h h' => h₃ _ _ _ ⟨h,h'⟩⟩,
    fun h => ⟨h.entries,h.total,h.single,fun _ _ _ h' => h.one _ _ _ h'.1 h'.2⟩⟩

variable {D : A → Prop}

theorem fragmentInj_restrict_iff (tr : Transitive R D) (f a b : Subtype D) :
    FragmentInj (On R) f a b ↔ FragmentInj R f.val a.val b.val := by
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
    · intro x y z hy hz
      exact Subtype.ext (h.single _ _ _ ((edge_subtype_iff tr f x y).1 hy)
        ((edge_subtype_iff tr f x z).1 hz))
    · intro x y z hx hy
      exact Subtype.ext (h.one _ _ _ ((edge_subtype_iff tr f x z).1 hx)
        ((edge_subtype_iff tr f y z).1 hy))

theorem fragmentInj_of_coded (M : WModelOfZF R) {f a b : A}
    (h : CodedInjection R M a b f) : FragmentInj R f a b := by
  have he (x y : A) : Edge R f x y ↔ ordEdge R M f x y := by
    constructor
    · rintro ⟨p,hp,ep⟩
      change R (pair R M x y) f
      rw [←(InternalAtomic.PortableCheck.nativePair_iff_pair R M p x y).1 ep]
      exact hp
    · intro hh
      exact ⟨_,hh,(InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).2 rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,y,hx,hy,ep⟩ := h.entries p hp
    exact ⟨x,hx,y,hy,(InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).2 ep⟩
  · intro x hx
    obtain ⟨y,hy,hex⟩ := h.total x hx
    exact ⟨y,hy,(he x y).2 hex⟩
  · intro x y z hy hz
    exact h.single _ _ _ ((he x y).1 hy) ((he x z).1 hz)
  · intro x y z hx hy
    exact h.one _ _ _ ((he x z).1 hx) ((he y z).1 hy)

variable {N : A → Prop}

def noFragmentInjAt {n} (a b : Fin n) : Formula n :=
  .not (.ex (fragmentInjAt 0 a.succ b.succ))

theorem realize_noFragmentInjAt {n} (a b : Fin n) (ρ : Fin n → A) :
    realize R (noFragmentInjAt a b) ρ ↔ ¬∃ f, FragmentInj R f (ρ a) (ρ b) := by
  simp only [noFragmentInjAt,realize,realize_fragmentInjAt]
  rfl

theorem not_closed_of_target_no_omega
    (trN : Transitive R N) (ω x : Subtype N)
    (noTarget : ¬∃ f, FragmentInj (On R) f ω x)
    (M : WModelOfZF R) (g : A) (inj : CodedInjection R M ω.val x.val g) :
    ¬ ClosedAt R N ω.val := by
  intro clos
  have hg := fragmentInj_of_coded R M inj
  have graph : GraphOn R ω.val g := by
    refine ⟨?_,?_,hg.single⟩
    · intro p hp
      obtain ⟨n,hn,y,_,he⟩ := hg.entries p hp
      exact ⟨n,y,hn,he⟩
    · intro n hn
      obtain ⟨y,_,he⟩ := hg.total n hn
      exact ⟨y,he⟩
  have contained (n y : A) (he : Edge R g n y) : N y := by
    obtain ⟨p,hp,hpair⟩ := he
    obtain ⟨_,_,u,hu,e'⟩ := hg.entries p hp
    have first := (InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).1 hpair
    have second := (InternalAtomic.PortableCheck.nativePair_iff_pair R M _ _ _).1 e'
    have eq := (pair_inj R M (first.symm.trans second)).2
    exact eq.symm ▸ trN hu x.property
  let g' : Subtype N := ⟨g,clos g graph contained⟩
  exact noTarget ⟨g',(fragmentInj_restrict_iff R trN g' ω x).2 hg⟩

theorem not_closed_of_transferred_no_omega
    (trD : Transitive R D) (trN : Transitive R N)
    (e : Subtype D → Subtype N) (hE : InternalSeed.Elementary (On R) (On R) e)
    (ω x : Subtype D) (fix : (e ω).val=ω.val)
    (noOld : ¬∃ f, FragmentInj R f ω.val x.val)
    (M : WModelOfZF R) (g : A) (inj : CodedInjection R M ω.val (e x).val g) :
    ¬ ClosedAt R N ω.val := by
  let ρ : Fin 2 → Subtype D := ![ω,x]
  have old : realize (On R) (noFragmentInjAt (0 : Fin 2) 1) ρ :=
    (realize_noFragmentInjAt (On R) 0 1 ρ).2
      (fun ⟨f,hf⟩ => noOld ⟨f.val,(fragmentInj_restrict_iff R trD f ω x).1 hf⟩)
  have new : ¬∃ f, FragmentInj (On R) f (e ω) (e x) :=
    (realize_noFragmentInjAt (On R) 0 1 (e ∘ ρ)).1 ((hE _ ρ).2 old)
  have neg := not_closed_of_target_no_omega R trN (e ω) (e x) new M g
    (by simpa only [fix] using inj)
  simpa only [fix] using neg

#print axioms not_closed_of_transferred_no_omega
end KYGroundModel.FiniteRowTransfer
