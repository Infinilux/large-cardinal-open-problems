import KYSyntacticInternalOrderSyntax

/-! Graph-coded injections in an arbitrary membership model of ZF.
Every graph constructed below is obtained by a finite Separation formula. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.CriticalSentenceParts (arrowAt)
open KYGroundModel.UltrapowerSentence (oneToOneAt)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 900000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

structure CodedInjection (d b F : A) : Prop where
  total : ∀ x, R x d → ∃ y, R y b ∧ ordEdge R M F x y
  entries : ∀ p, R p F → ∃ x y, R x d ∧ R y b ∧ p=pair R M x y
  single : ∀ x y z, ordEdge R M F x y → ordEdge R M F x z → y=z
  one : ∀ x y z, ordEdge R M F x z → ordEdge R M F y z → x=y

theorem CodedInjection.read {d b F x y : A} (h : CodedInjection R M d b F)
    (he : ordEdge R M F x y) : R x d ∧ R y b := by
  obtain ⟨a,c,ha,hc,hh⟩ := h.entries _ he
  obtain ⟨rfl,rfl⟩ := pair_inj R M hh
  exact ⟨ha,hc⟩

theorem CodedInjection.function_data {d b F : A} (h : CodedInjection R M d b F) :
    ∃ g : A → A, (∀ x, R x d → R (g x) b) ∧
      (∀ x y, R x d → (ordEdge R M F x y ↔ y=g x)) ∧
      (∀ x y, R x d → R y d → g x=g y → x=y) := by
  classical
  let g (x : A) := if hxd : R x d then (h.total x hxd).choose else b
  have hg (x : A) (hx : R x d) : R (g x) b ∧ ordEdge R M F x (g x) := by
    simp only [g,dite_eq_left hx]
    exact (h.total x hx).choose_spec
  refine ⟨g,fun x hx => (hg x hx).1,fun x y hx => ?_,fun x y hx hy e => ?_⟩
  · exact ⟨fun he => h.single x y _ he (hg x hx).2,fun e => e.symm ▸ (hg x hx).2⟩
  · exact h.one x y _ (hg x hx).2 (e.symm ▸ (hg y hy).2)

theorem CodedInjection.sub_codomain {d b c F : A}
    (h : CodedInjection R M d b F) (hbc : sub R b c) : CodedInjection R M d c F := by
  refine ⟨fun x hx => ?_,fun p hp => ?_,h.single,h.one⟩
  · obtain ⟨y,hy,e⟩ := h.total x hx
    exact ⟨y,hbc y hy,e⟩
  · obtain ⟨x,y,hx,hy,e⟩ := h.entries p hp
    exact ⟨x,y,hx,hbc y hy,e⟩

def injectionAt {n} (d b f : Fin n) : Formula n :=
  (arrowAt f d b).and (Axioms.all (Axioms.all (Axioms.all
    (Axioms.imp ((pairMemAt f.succ.succ.succ 2 0).and
      (pairMemAt f.succ.succ.succ 1 0)) (.eq 2 1)))))

theorem realize_injectionAt {n} (d b f : Fin n) (env : Fin n → A) :
    realize R (injectionAt d b f) env ↔ CodedInjection R M (env d) (env b) (env f) := by
  simp only [injectionAt,arrowAt,realize,Axioms.realize_all,Axioms.realize_imp,
    realize_pairAt_any R M,realize_pairMemAt_any R M]
  constructor
  · rintro ⟨⟨ht,he,hs⟩,hi⟩
    exact ⟨ht,he,fun x y z h h' => hs x y z ⟨h,h'⟩,fun x y z h h' => hi x y z ⟨h,h'⟩⟩
  · intro h
    exact ⟨⟨h.total,h.entries,fun x y z e => h.single x y z e.1 e.2⟩,
      fun x y z e => h.one x y z e.1 e.2⟩

def embedsAt {n} (d b : Fin n) : Formula n :=
  .ex (injectionAt d.succ b.succ 0)

theorem realize_embedsAt {n} (d b : Fin n) (env : Fin n → A) :
    realize R (embedsAt d b) env ↔ ∃ F, CodedInjection R M (env d) (env b) F := by
  simp only [embedsAt,realize,realize_injectionAt R M]
  rfl

/-- Turn a finitely definable binary relation into an actual graph. -/
theorem owned_graph_trace (d b : A) (P : A → A → Prop)
    (hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ P x y)) :
    ∃ F : A, (∀ x y, ordEdge R M F x y ↔ R x d ∧ R y b ∧ P x y) ∧
      (∀ p, R p F → ∃ x y, R x d ∧ R y b ∧ p=pair R M x y) := by
  let F := sep R M (product R M d b) hφ
  refine ⟨F,fun x y => ?_,fun p hp => ?_⟩
  · change R (pair R M x y) F ↔ _
    rw [mem_sep R M,pair_mem_product R M]
    constructor
    · rintro ⟨⟨hx,hy⟩,x',y',eq,hP⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M eq
      exact ⟨hx,hy,hP⟩
    · rintro ⟨hx,hy,hP⟩
      exact ⟨⟨hx,hy⟩,x,y,rfl,hP⟩
  · exact (mem_product R M _ _ _).1 ((mem_sep R M _ hφ _).1 hp).1

theorem CodedInjection.of_trace {d b F : A} {P : A → A → Prop}
    (hTrace : ∀ x y, ordEdge R M F x y ↔ R x d ∧ R y b ∧ P x y)
    (hEnt : ∀ p, R p F → ∃ x y, R x d ∧ R y b ∧ p=pair R M x y)
    (hTotal : ∀ x, R x d → ∃ y, R y b ∧ P x y)
    (hSingle : ∀ x y z, R x d → R y b → R z b → P x y → P x z → y=z)
    (hOne : ∀ x y z, R x d → R y d → R z b → P x z → P y z → x=y) :
    CodedInjection R M d b F := by
  refine ⟨fun x hx => ?_,hEnt,fun x y z e e' => ?_,fun x y z e e' => ?_⟩
  · obtain ⟨y,hy,h⟩ := hTotal x hx
    exact ⟨y,hy,(hTrace _ _).2 ⟨hx,hy,h⟩⟩
  · obtain ⟨hx,hy,h⟩ := (hTrace _ _).1 e
    obtain ⟨_,hz,h'⟩ := (hTrace _ _).1 e'
    exact hSingle x y z hx hy hz h h'
  · obtain ⟨hx,hz,h⟩ := (hTrace _ _).1 e
    obtain ⟨hy,_,h'⟩ := (hTrace _ _).1 e'
    exact hOne x y z hx hy hz h h'

theorem coded_inclusion {d b : A} (h : sub R d b) :
    ∃ F, CodedInjection R M d b F := by
  let φ : Formula 1 := .ex (.ex ((pairAt 2 1 0).and (.eq 1 0)))
  have hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ x=y) :=
    ⟨0,φ,Fin.elim0,by intro p; simp only [φ,realize,realize_pairAt_any R M]; rfl⟩
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M d b _ hφ
  exact ⟨F,CodedInjection.of_trace R M hF hEnt
    (fun x hx => ⟨x,h x hx,rfl⟩) (fun _ _ _ _ _ _ e e' => e.symm.trans e')
    (fun _ _ _ _ _ _ e e' => e.trans e'.symm)⟩

theorem coded_compose {d b c F G : A}
    (hF : CodedInjection R M d b F) (hG : CodedInjection R M b c G) :
    ∃ H, CodedInjection R M d c H := by
  let φ : Formula 3 := .ex (.ex ((pairAt 2 1 0).and
    (.ex ((pairMemAt 4 2 0).and (pairMemAt 5 0 1)))))
  let P x z := ∃ y, ordEdge R M F x y ∧ ordEdge R M G y z
  have hφ : Def R (fun p => ∃ x z, p=pair R M x z ∧ P x z) :=
    ⟨2,φ,![F,G],by intro p; simp only [φ,P,ordEdge,realize,realize_pairAt_any R M,
      realize_pairMemAt_any R M]; rfl⟩
  obtain ⟨H,hH,hEnt⟩ := owned_graph_trace R M d c P hφ
  exact ⟨H,CodedInjection.of_trace R M hH hEnt
    (by
      intro x hx
      obtain ⟨y,hy,e⟩ := hF.total x hx
      obtain ⟨z,hz,e'⟩ := hG.total y hy
      exact ⟨z,hz,y,e,e'⟩)
    (by
      rintro x y z _ _ _ ⟨a,ha,hay⟩ ⟨b,hb,hbz⟩
      have eq := hF.single _ _ _ ha hb
      exact hG.single _ _ _ hay (eq.symm ▸ hbz))
    (by
      rintro x y z _ _ _ ⟨a,ha,haz⟩ ⟨b,hb,hbz⟩
      have eq := hG.one _ _ _ haz hbz
      exact hF.one _ _ _ ha (eq.symm ▸ hb))⟩

theorem coded_inverse_onto_window {d b F x y : A}
    (h : CodedInjection R M d b F)
    (hWindow : ∀ v, R v x → ∃ z, R z y ∧ ordEdge R M F z v) :
    ∃ G, CodedInjection R M x y G := by
  let φ : Formula 2 := .ex (.ex ((pairAt 2 1 0).and (pairMemAt 3 0 1)))
  have hφ : Def R (fun p => ∃ v z, p=pair R M v z ∧ ordEdge R M F z v) :=
    ⟨1,φ,![F],by intro p; simp only [φ,ordEdge,realize,realize_pairAt_any R M,
      realize_pairMemAt_any R M]; rfl⟩
  obtain ⟨G,hG,hEnt⟩ := owned_graph_trace R M x y _ hφ
  exact ⟨G,CodedInjection.of_trace R M hG hEnt hWindow
    (fun _ _ _ _ _ _ e e' => h.one _ _ _ e e')
    (fun _ _ _ _ _ _ e e' => h.single _ _ _ e e')⟩

theorem coded_product {a b c d F G : A}
    (hF : CodedInjection R M a c F) (hG : CodedInjection R M b d G) :
    ∃ H, CodedInjection R M (product R M a b) (product R M c d) H := by
  let P x y := ∃ x₁ x₂ y₁ y₂, x=pair R M x₁ x₂ ∧ y=pair R M y₁ y₂ ∧
    ordEdge R M F x₁ y₁ ∧ ordEdge R M G x₂ y₂
  let φ : Formula 3 := .ex (.ex (.and (pairAt 2 1 0)
    (.ex (.ex (.ex (.ex (.and (pairAt 5 3 2)
      (.and (pairAt 4 1 0) (.and (pairMemAt 7 3 1) (pairMemAt 8 2 0))))))))))
  have hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ P x y) :=
    ⟨2,φ,![F,G],by intro p; simp only [φ,P,ordEdge,realize,realize_pairAt_any R M,
      realize_pairMemAt_any R M]; rfl⟩
  obtain ⟨H,hH,hEnt⟩ := owned_graph_trace R M (product R M a b) (product R M c d) P hφ
  refine ⟨H,CodedInjection.of_trace R M hH hEnt ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨x₁,x₂,h₁,h₂,rfl⟩ := (mem_product R M _ _ _).1 hx
    obtain ⟨y₁,hy₁,e₁⟩ := hF.total x₁ h₁
    obtain ⟨y₂,hy₂,e₂⟩ := hG.total x₂ h₂
    exact ⟨_,(pair_mem_product R M _ _ _ _).2 ⟨hy₁,hy₂⟩,x₁,x₂,y₁,y₂,rfl,rfl,e₁,e₂⟩
  · rintro x y z _ _ _ ⟨x₁,x₂,y₁,y₂,rfl,rfl,e₁,e₂⟩ ⟨u₁,u₂,z₁,z₂,hx,rfl,h₁,h₂⟩
    obtain ⟨rfl,rfl⟩ := pair_inj R M hx
    rw [hF.single _ _ _ e₁ h₁,hG.single _ _ _ e₂ h₂]
  · rintro x y z _ _ _ ⟨x₁,x₂,y₁,y₂,rfl,rfl,e₁,e₂⟩ ⟨u₁,u₂,z₁,z₂,rfl,hz,h₁,h₂⟩
    obtain ⟨rfl,rfl⟩ := pair_inj R M hz
    rw [hF.one _ _ _ e₁ h₁,hG.one _ _ _ e₂ h₂]

/-- This is the exact old-set graph input consumed by the
no-new-subsets theorem. -/
theorem coded_small_square {d κ E S : A}
    (hE : CodedInjection R M d κ E)
    (hS : CodedInjection R M (product R M κ κ) κ S) :
    ∃ (c : A) (g : A → A),
      (∀ x, R x (product R M d d) → R (g x) κ) ∧
      (∀ x y, R x (product R M d d) → R y κ →
        (R (pair R M x y) c ↔ y=g x)) ∧
      (∀ x y, R x (product R M d d) → R y (product R M d d) →
        g x=g y → x=y) := by
  obtain ⟨P,hP⟩ := coded_product R M hE hE
  obtain ⟨c,hc⟩ := coded_compose R M hP hS
  obtain ⟨g,h₁,h₂,h₃⟩ := hc.function_data R M
  exact ⟨c,g,h₁,fun x y hx _ => h₂ x y hx,h₃⟩

#print axioms coded_inverse_onto_window
#print axioms coded_product
#print axioms coded_small_square
end KaragilaYuan.SyntacticForcingModel.InternalZF
