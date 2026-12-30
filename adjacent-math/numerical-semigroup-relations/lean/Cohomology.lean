import Monomial

namespace TangentCone
open Lean.Grind Std

variable {V R : Type} [IntModule R]

/-- A coordinate in degree i uses faces of length i; deletion lowers
length by one, including the augmented degree i=0. -/
theorem boundary_degree (f : List V → R) (i : Nat)
    (h : ∀ F,F.length≠i → f F=0) (F : List V) (hF : F.length≠i+1) :
    boundaryEval F f=0 := by
  rw [boundaryEval_deletions]
  apply sumDeletes_zero
  intro t ht
  apply h
  obtain ⟨u,v,he,hr⟩ := deletion_split ht
  simp [he,hr] at hF ⊢
  omega

namespace Generators
variable {e : Nat} (S : Generators e) {R : Type} [IntModule R] {s d i : Nat}

theorem supported_sub {f g : Cochain e R} (hf : S.supported s d f)
    (hg : S.supported s d g) :
    S.supported s d (fun F => f F-g F) := by
  intro F hF
  dsimp; rw [hf F hF,hg F hF]; grind

theorem supported_add {f g : Cochain e R} (hf : S.supported s d f)
    (hg : S.supported s d g) :
    S.supported s d (fun F => f F+g F) := by
  intro F hF
  dsimp; rw [hf F hF,hg F hF]; grind

theorem coboundary_sub {f g : Cochain e R} (hf : S.supported s d f)
    (hg : S.supported s d g) :
    S.coboundary s d (fun F => f F-g F)=
      fun F => S.coboundary s d f F-S.coboundary s d g F := by
  funext F
  by_cases hF : S.active s d F
  · rw [S.coboundary_at hF (S.supported_sub hf hg),S.coboundary_at hF hf,
      S.coboundary_at hF hg,boundaryEval_sub]
  · rw [S.coboundary_supported _ _ _ _ hF,S.coboundary_supported _ _ f _ hF,
      S.coboundary_supported _ _ g _ hF]; grind

theorem coboundary_add {f g : Cochain e R} (hf : S.supported s d f)
    (hg : S.supported s d g) :
    S.coboundary s d (fun F => f F+g F)=
      fun F => S.coboundary s d f F+S.coboundary s d g F := by
  funext F
  by_cases hF : S.active s d F
  · rw [S.coboundary_at hF (S.supported_add hf hg),S.coboundary_at hF hf,
      S.coboundary_at hF hg,boundaryEval_add]
  · rw [S.coboundary_supported _ _ _ _ hF,S.coboundary_supported _ _ f _ hF,
      S.coboundary_supported _ _ g _ hF]; grind

theorem coboundary_zero :
    S.coboundary s d (fun _ => (0:R))=fun _ => 0 := by
  funext F
  by_cases hF : S.active s d F
  · rw [S.coboundary_at hF (fun _ _ => rfl),boundaryEval_zero]
  · exact S.coboundary_supported _ _ _ _ hF

def RelativeExact (f : Cochain e R) : Prop :=
  ∃ g,S.supported s d g ∧ S.coboundary s d g=f

theorem relativeExact_zero : S.RelativeExact (s:=s) (d:=d) (fun _ => (0:R)) :=
  ⟨fun _ => 0,fun _ _ => rfl,S.coboundary_zero⟩

theorem relativeExact_sub {f g : Cochain e R}
    (hf : S.RelativeExact (s:=s) (d:=d) f) (hg : S.RelativeExact (s:=s) (d:=d) g) :
    S.RelativeExact (s:=s) (d:=d) (fun F => f F-g F) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,he'⟩ := hg
  exact ⟨fun F => a F-b F,S.supported_sub ha hb,by rw [S.coboundary_sub ha hb,he,he']⟩

theorem relativeExact_add {f g : Cochain e R}
    (hf : S.RelativeExact (s:=s) (d:=d) f) (hg : S.RelativeExact (s:=s) (d:=d) g) :
    S.RelativeExact (s:=s) (d:=d) (fun F => f F+g F) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,he'⟩ := hg
  exact ⟨fun F => a F+b F,S.supported_add ha hb,by rw [S.coboundary_add ha hb,he,he']⟩

/-- Exactness in a homogeneous degree is the actual graded exactness,
since the primitive can be replaced with its degree i-1 component.
At i=0 the primitive is zero. -/
theorem exact_homogeneous {f : Cochain e R}
    (h : S.RelativeExact (s:=s) (d:=d) f) (hi : homogeneous i f) :
    ∃ g,S.supported s d g ∧ S.coboundary s d g=f ∧
      ∀ F,F.length+1≠i → g F=0 := by
  obtain ⟨a,ha,he⟩ := h
  let g : Cochain e R := fun F => if F.length+1=i then a F else 0
  have hg : S.supported s d g := by
    intro F hF; simp [g,ha F hF]
  refine ⟨g,hg,?_,fun F hF => by simp [g,hF]⟩
  funext F
  by_cases hF : S.active s d F
  · rw [S.coboundary_at hF hg]
    by_cases hlen : F.length=i
    · rw [← he,S.coboundary_at hF ha]
      apply boundaryEval_delete_congr
      intro t ht
      obtain ⟨u,v,hu,hv⟩ := deletion_split ht
      have hl : t.rest.length+1=i := by simp [hu,hv] at hlen ⊢; omega
      simp [g,hl]
    · rw [hi F hlen,boundaryEval_deletions]
      apply sumDeletes_zero
      intro t ht
      obtain ⟨u,v,hu,hv⟩ := deletion_split ht
      have hl : t.rest.length+1≠i := by simp [hu,hv] at hlen ⊢; omega
      simp [g,hl]
  · rw [S.coboundary_supported _ _ _ _ hF,← he,S.coboundary_supported _ _ _ _ hF]

structure RelativeCycle (s d i : Nat) (S : Generators e) (R : Type) [IntModule R] where
  val : Cochain e R
  support : S.supported s d val
  degree : homogeneous i val
  closed : ∀ F,S.coboundary s d val F=0

def relativeRel (a b : RelativeCycle s d i S R) : Prop :=
  S.RelativeExact (s:=s) (d:=d) (fun F => a.val F-b.val F)

def relativeSetoid : Setoid (RelativeCycle s d i S R) where
  r := S.relativeRel
  iseqv := by
    constructor
    · intro a
      unfold relativeRel
      rw [show (fun F => a.val F-a.val F)=(fun _ => 0) from funext fun _ => by grind]
      exact S.relativeExact_zero
    · intro a b h
      unfold relativeRel at *
      have hh := S.relativeExact_sub (S.relativeExact_zero (s:=s) (d:=d) (R:=R)) h
      rw [show (fun F => 0-(a.val F-b.val F))=(fun F => b.val F-a.val F) from funext fun _ => by grind] at hh
      exact hh
    · intro a b c h h'
      unfold relativeRel at *
      have hh := S.relativeExact_add h h'
      rw [show (fun F => (a.val F-b.val F)+(b.val F-c.val F))=(fun F => a.val F-c.val F) from funext fun _ => by grind] at hh
      exact hh

abbrev RelativeH (s d i : Nat) (S : Generators e) (R : Type) [IntModule R] :=
  Quotient (S.relativeSetoid (s:=s) (d:=d) (i:=i) (R:=R))

structure OrdinaryCycle (s d i : Nat) (S : Generators e) (R : Type) [IntModule R] where
  val : OrdinaryCochain s d S R
  base_degree : homogeneous i val.base
  cone_degree : ∀ F,F.length+1≠i → val.cone F=0
  closed : S.ordinaryClosed val

def cycleInclude (a : RelativeCycle s d i S R) : OrdinaryCycle s d i S R :=
  ⟨S.includeRelative a.val a.support,a.degree,fun _ _ => rfl,S.inclusion_closed a.support a.closed⟩

noncomputable def cycleProject (a : OrdinaryCycle s d i S R) : RelativeCycle s d i S R where
  val := S.toRelative a.val
  support := S.toRelative_supported a.val a.closed
  closed := S.toRelative_closed a.val a.closed
  degree := by
    intro F hF
    unfold toRelative deltaMask
    split
    · dsimp; rw [a.base_degree F hF,boundaryEval_deletions]
      have he : sumDeletes (deletions F) a.val.cone=0 := by
        apply sumDeletes_zero
        intro t ht
        obtain ⟨u,v,hu,hv⟩ := deletion_split ht
        apply a.cone_degree
        simp [hu,hv] at hF ⊢
        omega
      rw [he]; grind
    · rfl

theorem project_include (a : RelativeCycle s d i S R) :
    S.cycleProject (S.cycleInclude a)=a := by
  cases a with
  | mk f hf hi hc =>
    suffices h : (S.cycleProject (S.cycleInclude (⟨f,hf,hi,hc⟩ : RelativeCycle s d i S R))).val=f by
      cases hh : S.cycleProject (S.cycleInclude (⟨f,hf,hi,hc⟩ : RelativeCycle s d i S R))
      rw [hh] at h
      simp only at h
      subst_vars
      rfl
    funext F
    change S.deltaMask s d (fun U => f U-boundaryEval U (fun _ => 0)) F=f F
    by_cases hF : S.delta s d F
    · rw [S.deltaMask_at _ hF,boundaryEval_zero]; grind
    · rw [S.deltaMask_supported _ _ _ F hF,S.active_delta_supported hf F hF]

def ordinarySub (a b : OrdinaryCochain s d S R) : OrdinaryCochain s d S R :=
  ⟨fun F => a.base F-b.base F,fun F => a.cone F-b.cone F,
    fun F hF => by dsimp; rw [a.base_support F hF,b.base_support F hF]; grind,
    fun F hF => by dsimp; rw [a.cone_support F hF,b.cone_support F hF]; grind⟩

theorem toRelative_sub (a b : OrdinaryCochain s d S R) :
    S.toRelative (S.ordinarySub a b)=fun F => S.toRelative a F-S.toRelative b F := by
  funext F
  unfold toRelative deltaMask
  split <;> rename_i hF
  · simp only [ordinarySub,boundaryEval_sub]; grind
  · grind

theorem ordinarySub_closed {a b : OrdinaryCochain s d S R}
    (ha : S.ordinaryClosed a) (hb : S.ordinaryClosed b) : S.ordinaryClosed (S.ordinarySub a b) := by
  constructor
  · intro F hF
    change boundaryEval F (fun U => a.base U-b.base U)=0
    rw [boundaryEval_sub,ha.1 F hF,hb.1 F hF]; grind
  · intro F hF
    change a.base F-b.base F-boundaryEval F (fun U => a.cone U-b.cone U)=0
    rw [boundaryEval_sub]
    have h := ha.2 F hF
    have h' := hb.2 F hF
    grind

/-- A closed ordinary cochain is exact iff its projected cochain is
exact. The explicit primitives do not use an exact-sequence premise. -/
theorem ordinary_exact_iff (c : OrdinaryCochain s d S R) (hc : S.ordinaryClosed c) :
    S.ordinaryExact c ↔ S.RelativeExact (s:=s) (d:=d) (S.toRelative c) := by
  constructor
  · rintro ⟨a,ha,hb⟩
    let g := S.deltaMask s d (fun F => a.base F-boundaryEval F a.cone-c.cone F)
    have hgs : S.supported s d g := by
      intro F hn
      by_cases hF : S.delta s d F
      · have hi : S.delta s (d+1) F := by
          by_cases hh : S.delta s (d+1) F
          · exact hh
          · exact False.elim (hn ((S.active_relative s d F).mpr ⟨hF,hh⟩))
        dsimp [g]
        rw [S.deltaMask_at _ hF,← hb F hi]; grind
      · exact S.deltaMask_supported _ _ _ F hF
    refine ⟨g,hgs,?_⟩
    funext F
    by_cases hF : S.active s d F
    · have ho := ((S.active_relative s d F).mp hF).1
      rw [S.coboundary_at hF hgs]
      dsimp [g,toRelative]
      rw [S.mask_boundary_at ho,boundaryEval_sub,boundaryEval_sub,boundaryEval_squared,
        S.deltaMask_at _ ho,ha F ho]
      grind
    · rw [S.coboundary_supported _ _ _ _ hF,S.toRelative_supported c hc F hF]
  · rintro ⟨g,hg,he⟩
    let a : OrdinaryCochain s d S R :=
      ⟨fun F => g F+c.cone F,fun _ => 0,
        fun F hF => by
          have hh : ¬ S.delta s (d+1) F := fun h => hF (S.delta_nested h)
          dsimp; rw [S.active_delta_supported hg F hF,c.cone_support F hh]; grind,
        fun _ _ => rfl⟩
    refine ⟨a,?_,?_⟩
    · intro F hF
      change c.base F=boundaryEval F (fun U => g U+c.cone U)
      rw [boundaryEval_add]
      by_cases hi : S.delta s (d+1) F
      · have hh := hc.2 F hi
        rw [S.inner_boundary_zero hg hi]; grind
      · have hact := (S.active_relative s d F).mpr ⟨hF,hi⟩
        have hh := congrFun he F
        rw [S.coboundary_at hact hg,toRelative,S.deltaMask_at _ hF] at hh
        grind
    · intro F hF
      change c.cone F=g F+c.cone F-boundaryEval F (fun _ => 0)
      rw [hg F (fun h => ((S.active_relative s d F).mp h).2 hF),boundaryEval_zero]
      grind

def ordinaryRel (a b : OrdinaryCycle s d i S R) : Prop :=
  S.ordinaryExact (S.ordinarySub a.val b.val)

theorem ordinaryRel_iff (a b : OrdinaryCycle s d i S R) :
    S.ordinaryRel a b ↔ S.relativeRel (S.cycleProject a) (S.cycleProject b) := by
  unfold ordinaryRel relativeRel
  rw [S.ordinary_exact_iff _ (S.ordinarySub_closed a.closed b.closed),S.toRelative_sub]
  rfl

def ordinarySetoid : Setoid (OrdinaryCycle s d i S R) where
  r := S.ordinaryRel
  iseqv := by
    constructor
    · intro a
      exact (S.ordinaryRel_iff a a).mpr (S.relativeSetoid.iseqv.refl _)
    · intro a b h
      exact (S.ordinaryRel_iff b a).mpr (S.relativeSetoid.iseqv.symm ((S.ordinaryRel_iff a b).mp h))
    · intro a b c h h'
      exact (S.ordinaryRel_iff a c).mpr (S.relativeSetoid.iseqv.trans
        ((S.ordinaryRel_iff a b).mp h) ((S.ordinaryRel_iff b c).mp h'))

abbrev OrdinaryH (s d i : Nat) (S : Generators e) (R : Type) [IntModule R] :=
  Quotient (S.ordinarySetoid (s:=s) (d:=d) (i:=i) (R:=R))

noncomputable def includeH : RelativeH s d i S R → OrdinaryH s d i S R :=
  Quotient.lift (fun a => Quotient.mk _ (S.cycleInclude a)) (by
    intro a b h
    apply Quotient.sound
    apply (S.ordinaryRel_iff _ _).mpr
    rw [S.project_include,S.project_include]
    exact h)

noncomputable def projectH : OrdinaryH s d i S R → RelativeH s d i S R :=
  Quotient.lift (fun a => Quotient.mk _ (S.cycleProject a)) (fun a b h => Quotient.sound ((S.ordinaryRel_iff a b).mp h))

/-- Actual mutually inverse maps of the degree-i cohomology quotients. -/
theorem cohomology_inverse :
    (∀ a : RelativeH s d i S R,S.projectH (S.includeH a)=a) ∧
    (∀ b : OrdinaryH s d i S R,S.includeH (S.projectH b)=b) := by
  constructor
  · intro a
    induction a using Quotient.ind with
    | _ a =>
      change Quotient.mk _ (S.cycleProject (S.cycleInclude a))=Quotient.mk _ a
      rw [S.project_include]
  · intro b
    induction b using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      apply (S.ordinaryRel_iff _ _).mpr
      rw [S.project_include]
      exact S.relativeSetoid.iseqv.refl _

#print axioms exact_homogeneous
#print axioms cohomology_inverse
end Generators
end TangentCone
