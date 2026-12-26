import YesMetaZFC.SetTheory.Filter.Extension
/- A separate proof in an arbitrary YesMetaZFC model of ZF.
All events, traces, transversals and filters below are internal sets. -/
set_option autoImplicit false

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

def Same (M : Structure.{u}) (F A B : M.Domain) :=
  ∃ C, M.mem C F ∧ ∀ x, M.mem x C → (M.mem x A ↔ M.mem x B)

def Pos (M : Structure.{u}) (F A : M.Domain) :=
  ∀ C, M.mem C F → ∃ x, M.mem x C ∧ M.mem x A

def Covers (M : Structure.{u}) (X F R : M.Domain) :=
  ∀ A, M.MemberSubset A X → ∃ B, M.mem B R ∧ Same M F A B

structure Section (M : Structure.{u}) (X F R : M.Domain) : Prop where
  bound : ∀ B, M.mem B R → M.MemberSubset B X
  cover : Covers M X F R
  unique : ∀ A B, M.mem A R → M.mem B R → Same M F A B → A = B

def Pattern (M : Structure.{u}) (R D y : M.Domain) :=
  ∀ B, M.mem B R → (M.mem B D ↔ M.mem y B)

def Miss (M : Structure.{u}) (R D C : M.Domain) :=
  ∀ y, M.mem y C → ¬ Pattern M R D y

def Atomic (M : Structure.{u}) (X F : M.Domain) :=
  ∀ A, M.MemberSubset A X → Pos M F A →
    ∃ B, M.MemberSubset B A ∧ Pos M F B ∧
      ∃ G, Maximal_d (ℳ := M) X G ∧ ∀ t, M.mem t G ↔ M.MemberSubset t X ∧
        ∃ C, M.mem C F ∧ ∀ x, M.mem x C → M.mem x B → M.mem x t

variable {X F R K : M.Domain}

theorem compose (hf : IsFilter_d (ℳ := M) X F)
    {A B C} (ab : Same M F A B) (bc : Same M F B C) : Same M F A C := by
  obtain ⟨U,hu,e⟩ := ab
  obtain ⟨V,hv,d⟩ := bc
  obtain ⟨W,hw,u,v⟩ := hf.2.2.2 U V hu hv
  exact ⟨W,hw,fun x hx => (e x (u x hx)).trans (d x (v x hx))⟩

theorem turn {A B} (h : Same M F A B) : Same M F B A := by
  obtain ⟨C,hc,e⟩ := h
  exact ⟨C,hc,fun x hx => (e x hx).symm⟩

/-- Restrict a covering family to one member K of F on which equivalent
members agree. This constructs the entire transversal by Separation. -/
theorem transversal (z : M.Models ZF) (hf : IsFilter_d (ℳ := M) X F)
    (hk : M.mem K F) (cover : Covers M X F R)
    (agree : ∀ A B, M.mem A R → M.mem B R → Same M F A B →
        ∀ x, M.mem x K → (M.mem x A ↔ M.mem x B)) :
    ∃ S, Section M X F S := by
  obtainₛ S, hs := ⟪B ∈ 𝒫(X) | ∃ A ∈ R, ∀ x, x ∈ B ↔ x ∈ K ∧ x ∈ A⟫
  have eqv (A B : M.Domain)
      (e : ∀ x, M.mem x B ↔ M.mem x K ∧ M.mem x A) : Same M F A B :=
    ⟨K,hk,fun x hx => ⟨fun a => (e x).mpr ⟨hx,a⟩,fun b => ((e x).mp b).2⟩⟩
  refine ⟨S,fun B hb => ((hs B).mp hb).1,?_,?_⟩
  · intro U hU
    obtain ⟨A,ha,e⟩ := cover U hU
    obtainₛ B, hb := ⟪x ∈ K | x ∈ A⟫
    exact ⟨B,(hs B).mpr ⟨fun x h => hf.1 K hk x ((hb x).mp h).1,A,ha,hb⟩,
      compose hf e (eqv _ _ hb)⟩
  · intro B C hb hc same
    obtain ⟨_,A,ha,e⟩ := (hs B).mp hb
    obtain ⟨_,D,hd,f⟩ := (hs C).mp hc
    have ad := compose hf (compose hf (eqv A B e) same) (turn (eqv D C f))
    apply z.1.eq_of_same_members B C
    intro x
    rw [e x,f x]
    exact ⟨fun h => ⟨h.1,(agree A D ha hd ad x h.1).mp h.2⟩,
      fun h => ⟨h.1,(agree A D ha hd ad x h.1).mpr h.2⟩⟩

/-- A positive pattern inside any given positive A generates an internal
maximal proper filter. This uses KP adjunction and the actual power set. -/
theorem atomic_of_patterns (z : M.Models ZF) (em : ∀ P : Prop, P ∨ ¬P)
    (hf : IsFilter_d (ℳ := M) X F) (hk : M.mem K F)
    (cover : Covers M X F R)
    (rich : ∀ x, M.mem x K → ∀ C, M.mem C F →
      ∃ y, M.mem y C ∧ ∀ B, M.mem B R → (M.mem x B ↔ M.mem y B)) :
    Atomic M X F := by
  intro A sub pos
  obtain ⟨U,hu,C,hc,e⟩ := cover A sub
  obtain ⟨W,hw,wk,wc⟩ := hf.2.2.2 K C hk hc
  obtain ⟨x,hx,xa⟩ := pos W hw
  obtainₛ B, hb := ⟪y ∈ A | ∀ V ∈ R, x ∈ V ↔ y ∈ V⟫
  have ba : M.MemberSubset B A := fun y hy => ((hb y).mp hy).1
  have bx : M.MemberSubset B X := fun y hy => sub y (ba y hy)
  have pb : Pos M F B := by
    intro T ht
    obtain ⟨D,hd,dt,dc⟩ := hf.2.2.2 T C ht hc
    obtain ⟨y,hy,same⟩ := rich x (wk x hx) D hd
    have xu := (e x (wc x hx)).mp xa
    exact ⟨y,dt y hy,(hb y).mpr ⟨(e y (dc y hy)).mpr ((same _ hu).mp xu),same⟩⟩
  obtainₛ P, hp := ⟪𝒫(X)⟫
  have kp := ZF.modelsKP z
  obtain ⟨G,hg,_,_,spec⟩ := adjoin_exists_d kp hp hf bx
  have proper : Proper_d (ℳ := M) G := by
    intro T ht
    obtain ⟨_,D,hd,d⟩ := (spec _).mp ht
    obtain ⟨y,hy,b⟩ := pb D hd
    exact ⟨y,d y hy b⟩
  refine ⟨B,ba,pb,G,maximal_of_decides_d kp hg proper ?_,spec⟩
  intro T V tx comp
  obtain ⟨U',hu',D,hd,k⟩ := cover T tx
  rcases em (M.mem x U') with yes | no
  · exact Or.inl ((spec T).mpr ⟨tx,D,hd,fun y hy b =>
      (k y hy).mpr ((((hb y).mp b).2 U' hu').mp yes)⟩)
  · refine Or.inr ((spec V).mpr ⟨fun y h => ((comp y).mp h).1,D,hd,?_⟩)
    intro y hy b
    exact (comp y).mpr ⟨bx y b,fun t =>
      no ((((hb y).mp b).2 U' hu').mpr ((k y hy).mp t))⟩

end Goldberg.Internal
