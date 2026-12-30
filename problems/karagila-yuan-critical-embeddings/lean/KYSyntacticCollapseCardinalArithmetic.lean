import KYSyntacticPreparedEndpoint

/-! Two internal cardinal-arithmetic steps for the preparatory collapse:
Cantor's diagonal argument on the old-index powerset, and comparison
of a coded increasing injection between ordinal objects. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (Graph edge edge_read)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem no_injection_power_into_base (K : A) :
    ¬ ∃ F, CodedInjection R M (power R M K) K F := by
  rintro ⟨f,hf⟩
  let P (i : A) := ∃ s, ordEdge R M f s i ∧ ¬ R i s
  let φ : Formula 2 := .ex ((pairMemAt 2 0 1).and (.not (.mem 1 0)))
  have hDef : Def R P := ⟨1,φ,extend f Axioms.emptyEnv,by
    intro i
    simp only [P,φ,ordEdge,realize,realize_pairMemAt_any R M]
    rfl⟩
  let b := sep R M K hDef
  have hb : R b (power R M K) := (mem_power R M _ _).2
    (fun i hi => ((mem_sep R M _ hDef i).1 hi).1)
  obtain ⟨j,hj,he⟩ := hf.total b hb
  by_cases hjb : R j b
  · obtain ⟨_, s, hs, hns⟩ := (mem_sep R M _ hDef j).1 hjb
    exact hns ((hf.one b s j he hs) ▸ hjb)
  · exact hjb ((mem_sep R M _ hDef j).2 ⟨hj,b,he,hjb⟩)

theorem ordinal_sub_of_coded_increasing {a b f : A}
    (ha : CodedOrdinal R a) (hb : CodedOrdinal R b)
    (hf : CodedInjection R M a b f)
    (hInc : ∀ x y v w, R x a → R y a → R x y →
      ordEdge R M f x v → ordEdge R M f y w → R v w) :
    sub R a b := by
  let P (x : A) := ∃ y, ordEdge R M f x y ∧ R y x
  let φ : Formula 2 := .ex ((pairMemAt 2 1 0).and (.mem 0 1))
  have hDef : Def R P := ⟨1,φ,extend f Axioms.emptyEnv,by
    intro x
    simp only [P,φ,ordEdge,realize,realize_pairMemAt_any R M]
    rfl⟩
  let bad := sep R M a hDef
  have hbad (x : A) : R x bad ↔ R x a ∧ P x := mem_sep R M a hDef x
  have noBad (x : A) : ¬ R x bad := by
    intro hx
    obtain ⟨m,hm,hmin⟩ := membership_setWF R M a bad
      (fun y hy => ((hbad _).1 hy).1) ⟨x,hx⟩
    obtain ⟨hma,v,hmv,hvm⟩ := (hbad m).1 hm
    have hva := ha.1 _ _ hvm hma
    obtain ⟨w,_,hvw⟩ := hf.total v hva
    have hwv : R w v := hInc v m w v hva hma hvm hvw hmv
    exact hmin v ((hbad _).2 ⟨hva,w,hvw,hwv⟩) hvm
  by_contra h
  have hba : sub R b a := (CodedOrdinal.sub_or_sub R M ha hb).resolve_left h
  have hmem : R b a := by
    rcases CodedOrdinal.eq_or_mem_of_sub R M hb ha hba with he|hm
    · exact (h (fun x hx => he.symm ▸ hx)).elim
    · exact hm
  obtain ⟨v,hv,he⟩ := hf.total b hmem
  exact noBad b ((hbad _).2 ⟨hmem,v,he,hv⟩)

/-- Pick least preimages using internal Separation and internal
Foundation. The injection graph itself belongs to the model. -/
theorem coded_injection_of_ordinal_surjection {a b f : A}
    (ha : CodedOrdinal R a) (hF : Graph R M f a b)
    (onto : ∀ x, R x b → ∃ y, R y a ∧ edge R M f y x) :
    ∃ g, CodedInjection R M b a g := by
  let least (x y : A) := edge R M f y x ∧
    ∀ z, R z a → edge R M f z x → ¬ R z y
  let φ : Formula 3 := .ex (.ex ((pairAt 2 1 0).and
    ((pairMemAt 4 0 1).and (Axioms.all (Axioms.imp
      ((Formula.mem 0 4).and (pairMemAt 5 0 2)) (.not (.mem 0 1)))))))
  have hDef : Def R (fun p => ∃ x y, p=pair R M x y ∧ least x y) := by
    refine ⟨2,φ,extend a (extend f Axioms.emptyEnv),?_⟩
    intro p
    simp only [φ,least,edge,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,
      Axioms.realize_all,Axioms.realize_imp]
    exact ⟨fun ⟨x,y,h,he,hm⟩ => ⟨x,y,h,he,fun z hz hz' => hm z ⟨hz,hz'⟩⟩,
      fun ⟨x,y,h,he,hm⟩ => ⟨x,y,h,he,fun z hz => hm z hz.1 hz.2⟩⟩
  obtain ⟨g,hg,hEnt⟩ := owned_graph_trace R M b a least hDef
  refine ⟨g,CodedInjection.of_trace R M hg hEnt ?_ ?_ ?_⟩
  · intro x hx
    let pred : Def R (fun y => edge R M f y x) :=
      ⟨2,pairMemAt 2 0 1,extend x (extend f Axioms.emptyEnv),
        fun _ => realize_pairMemAt_any R M 2 0 1 _⟩
    let T := sep R M a pred
    obtain ⟨y,hy,he⟩ := onto x hx
    obtain ⟨z,hz,hMin⟩ := membership_setWF R M a T
      (fun u hu => ((mem_sep R M _ pred u).1 hu).1)
      ⟨y,(mem_sep R M _ pred y).2 ⟨hy,he⟩⟩
    obtain ⟨hza,hzx⟩ := (mem_sep R M _ pred z).1 hz
    exact ⟨z,hza,hzx,fun w hw hw' => hMin w ((mem_sep R M _ pred w).2 ⟨hw,hw'⟩)⟩
  · intro x y z _ hy hz h₁ h₂
    rcases ha.2 y z hy hz with h | h | h
    · exact h
    · exact (h₂.2 y hy h₁.1 h).elim
    · exact (h₁.2 z hz h₂.1 h).elim
  · intro x y z _ _ _ hx hy
    exact hF.single z x y hx.1 hy.1

#print axioms coded_injection_of_ordinal_surjection
#print axioms no_injection_power_into_base
#print axioms ordinal_sub_of_coded_increasing
end KaragilaYuan.SyntacticForcingModel.InternalZF
