import Mitchell.FamilyQuotient

/-! # Nontransitive rank-map membership patterns

If h and h⋆g both belong (as graphs) to a target that contains V_λ,
then the braid identity recovers g there. In particular h=g⋆g
gives a two-edge chain whose shortcut would force self-readability of g.
-/
namespace Mitchell
open V
universe u

namespace Ladder
variable (A : Ladder.{u}) {f g h : A.Carrier → A.Carrier}

noncomputable def graphCode (f : A.Carrier → A.Carrier) : V.{u} :=
  pack A.founded (Graph f)

theorem graphCode_pair (hf : Good f) {x y : V.{u}} (hx : x ∈ᵥ A.D) (hy : y ∈ᵥ A.D) :
    op x y ∈ᵥ A.graphCode f ↔ J hf x = y := by
  obtain ⟨a,rfl⟩ := A.exists_inc hx
  obtain ⟨b,rfl⟩ := A.exists_inc hy
  rw [graphCode,← A.pair_inc]
  change A.inc ⟪a,b⟫ ∈ᵥ pack A.founded (Graph f) ↔ _
  rw [← A.base_eq,pair_pack,A.base_eq,A.J_inc]
  change f a = b ↔ A.inc (f a) = A.inc b
  exact ⟨fun e => congrArg A.inc e,fun e => A.inc_inj e⟩

theorem graphCode_mem (hf : Good f) {p : V.{u}} :
    p ∈ᵥ A.graphCode f ↔ ∃ x, x ∈ᵥ A.D ∧ ∃ y, y ∈ᵥ A.D ∧
      J hf x = y ∧ op x y = p := by
  rw [graphCode,mem_pack]
  constructor
  · rintro ⟨a,b,h,e⟩
    exact ⟨A.inc a,A.inside a,A.inc b,A.inside b,(A.J_inc hf a).trans (congrArg A.inc h),
      (A.pair_inc a b).symm.trans (by rwa [A.base_eq] at e)⟩
  · rintro ⟨x,hx,y,hy,h,rfl⟩
    obtain ⟨a,rfl⟩ := A.exists_inc hx
    obtain ⟨b,rfl⟩ := A.exists_inc hy
    rw [A.J_inc hf] at h
    exact ⟨a,b,A.inc_inj h,by
      rw [A.base_eq]
      exact A.pair_inc a b⟩

end Ladder

def GraphRead (D E p : V.{u}) : Prop :=
  ∃ x, x ∈ᵥ D ∧ ∃ y, y ∈ᵥ D ∧ op x y = p ∧
    ∀ z, z ∈ᵥ D → (z ∈ᵥ y ↔ op z x ∈ᵥ E)

theorem bd_graphRead : Ternary.{u} GraphRead := by
  intro _ _ _ _ hD hE hp
  unfold GraphRead
  apply BD.some hD
  apply BD.some hD.old
  apply BD.and (bd_op Var.new.old .new hp.old.old)
  apply BD.all hD.old.old
  exact (BD.mem .new Var.new.old).iff (bd_edge .new Var.new.old.old hE.old.old.old)

namespace Ladder
variable (A : Ladder.{u}) {f g h : A.Carrier → A.Carrier}

theorem graphRead_iff (hf : Good f) {p : V.{u}} :
    GraphRead A.D (derived A.height (J hf)) p ↔ p ∈ᵥ A.graphCode f := by
  constructor
  · rintro ⟨x,hx,y,hy,rfl,he⟩
    have hJ := A.J_mem_D hf hx
    have e : J hf x = y := by
      apply V.ext
      intro z
      exact ⟨fun hz =>
        let hzD := A.trans _ hJ _ hz
        (he _ hzD).mpr ((A.test_mem hf hzD hx).mpr hz),
        fun hz =>
        let hzD := A.trans _ hy _ hz
        (A.test_mem hf hzD hx).mp ((he _ hzD).mp hz)⟩
    exact (A.graphCode_pair hf hx hy).mpr e
  · intro hp
    obtain ⟨x,hx,y,hy,rfl,rfl⟩ := (A.graphCode_mem hf).mp hp
    exact ⟨x,hx,J hf x,hy,rfl,fun z hz => (A.test_mem hf hz hx).symm⟩

theorem graphCode_in_target (hf : Good f) (hg : Good g)
    (he : Ult hg (derived A.height (J hf))) : Ult hg (A.graphCode f) := by
  have hD : Ult hg A.D := by rw [← A.J_height hg]; exact (elementary_J hg).1 _
  let w : Env 3 := push (pairSquare A.D) (push A.D (push (derived A.height (J hf)) Fin.elim0))
  have hw : ∀ i, Ult hg (w i) := by
    intro i
    cases i using Fin.cases
    · exact pairSquare_target (elementary_J hg) (transitive hg) hD
    rename_i i
    cases i using Fin.cases
    · exact hD
    rename_i i
    cases i using Fin.cases
    · exact he
    rename_i i
    exact Fin.elim0 i
  obtain ⟨T,hT,hs,ht⟩ := BD.target_separate (elementary_J hg) (transitive hg)
    (P := fun v p => GraphRead (v 1) (v 2) p)
    (bd_graphRead Var.new.old.old Var.new.old.old.old .new) w hw
  have e : T = A.graphCode f := V.ext fun p =>
    ⟨fun hp => (A.graphRead_iff hf).mp ((ht _ (hs _ hp)).mp hp),
      fun hp => let ⟨x,hx,y,hy,_,e⟩ := (A.graphCode_mem hf).mp hp
                (ht _ (pairSquare_mem.mpr ⟨x,hx,y,hy,e⟩)).mpr ((A.graphRead_iff hf).mpr hp)⟩
  exact e ▸ hT

end Ladder

def GraphRecover (D H E p : V.{u}) : Prop :=
  ∃ x, x ∈ᵥ D ∧ ∃ y, y ∈ᵥ D ∧ ∃ a, a ∈ᵥ D ∧ ∃ b, b ∈ᵥ D ∧
    op x a ∈ᵥ H ∧ op y b ∈ᵥ H ∧ op a b ∈ᵥ E ∧ op x y = p

theorem bd_graphRecover : Quaternary.{u} GraphRecover := by
  intro _ _ _ _ _ hD hH hE hp
  unfold GraphRecover
  apply BD.some hD
  apply BD.some hD.old
  apply BD.some hD.old.old
  apply BD.some hD.old.old.old
  apply BD.and (bd_edge Var.new.old.old.old Var.new.old hH.old.old.old.old)
  apply BD.and (bd_edge Var.new.old.old .new hH.old.old.old.old)
  exact (bd_edge Var.new.old .new hE.old.old.old.old).and
    (bd_op Var.new.old.old.old Var.new.old.old hp.old.old.old.old)

namespace Ladder
variable (A : Ladder.{u}) {f h g k : A.Carrier → A.Carrier}

theorem graphRecover_iff (hf : Good f) (hh : Good h) {p : V.{u}} :
    GraphRecover A.D (A.graphCode h) (A.graphCode (h ⋆ f)) p ↔ p ∈ᵥ A.graphCode f := by
  have hhf := hh.application hf
  constructor
  · rintro ⟨x,hx,y,hy,a,ha,b,hb,he1,he2,he3,rfl⟩
    obtain ⟨x,rfl⟩ := A.exists_inc hx
    obtain ⟨y,rfl⟩ := A.exists_inc hy
    obtain ⟨a,rfl⟩ := A.exists_inc ha
    obtain ⟨b,rfl⟩ := A.exists_inc hb
    have e1 := (A.graphCode_pair hh (A.inside x) (A.inside a)).mp he1
    have e2 := (A.graphCode_pair hh (A.inside y) (A.inside b)).mp he2
    have e3 := (A.graphCode_pair hhf (A.inside a) (A.inside b)).mp he3
    rw [A.J_inc hh] at e1 e2
    rw [A.J_inc hhf] at e3
    have ea := A.inc_inj e1
    have eb := A.inc_inj e2
    rw [← ea,← eb,braid hh.toMap hf.toElementary] at e3
    exact (A.graphCode_pair hf (A.inside x) (A.inside y)).mpr
      ((A.J_inc hf x).trans (congrArg A.inc (hh.inj (A.inc_inj e3))))
  · intro hp
    obtain ⟨x,hx,y,hy,he,rfl⟩ := (A.graphCode_mem hf).mp hp
    obtain ⟨x,rfl⟩ := A.exists_inc hx
    obtain ⟨y,rfl⟩ := A.exists_inc hy
    rw [A.J_inc hf] at he
    have e := A.inc_inj he
    refine ⟨_,A.inside x,_,A.inside y,_,A.inside (h x),_,A.inside (h y),?_ ,?_ ,?_ ,rfl⟩
    · exact (A.graphCode_pair hh (A.inside x) (A.inside (h x))).mpr (A.J_inc hh x)
    · exact (A.graphCode_pair hh (A.inside y) (A.inside (h y))).mpr (A.J_inc hh y)
    · apply (A.graphCode_pair hhf (A.inside (h x)) (A.inside (h y))).mpr
      rw [A.J_inc hhf,braid hh.toMap hf.toElementary,e]

theorem graphRecover_target (hf : Good f) (hh : Good h) (hk : Good k)
    (hH : Ult hk (A.graphCode h)) (hE : Ult hk (A.graphCode (h ⋆ f))) :
    Ult hk (A.graphCode f) := by
  have hD : Ult hk A.D := by rw [← A.J_height hk]; exact (elementary_J hk).1 _
  let w : Env 4 := push (pairSquare A.D) (push A.D (push (A.graphCode h) (push (A.graphCode (h ⋆ f)) Fin.elim0)))
  have hw : ∀ i, Ult hk (w i) := by
    intro i
    cases i using Fin.cases
    · exact pairSquare_target (elementary_J hk) (transitive hk) hD
    rename_i i
    cases i using Fin.cases
    · exact hD
    rename_i i
    cases i using Fin.cases
    · exact hH
    rename_i i
    cases i using Fin.cases
    · exact hE
    rename_i i
    exact Fin.elim0 i
  obtain ⟨T,hT,hs,ht⟩ := BD.target_separate (elementary_J hk) (transitive hk)
    (P := fun v p => GraphRecover (v 1) (v 2) (v 3) p)
    (bd_graphRecover Var.new.old.old Var.new.old.old.old Var.new.old.old.old.old .new) w hw
  have e : T = A.graphCode f := V.ext fun p =>
    ⟨fun hp => (A.graphRecover_iff hf hh).mp ((ht _ (hs _ hp)).mp hp),
      fun hp => let ⟨x,hx,y,hy,_,e⟩ := (A.graphCode_mem hf).mp hp
                (ht _ (pairSquare_mem.mpr ⟨x,hx,y,hy,e⟩)).mpr ((A.graphRecover_iff hf hh).mpr hp)⟩
  exact e ▸ hT

end Ladder
theorem application_iter {X : Type u} [Rank X] {f g : X → X}
    (hf : Map f) (hg : Elementary g) (a : X) (n : Nat) :
    iter (f ⋆ g) (f a) n = f (iter g a n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter,iter,ih,braid hf hg]

theorem application_orbit {X : Type u} [Rank X] {f g : X → X}
    (hf : Map f) (hg : Elementary g) {a : X} (h : CofinalOrbit g a) :
    CofinalOrbit (f ⋆ g) (f a) := by
  intro n
  obtain ⟨m,hm⟩ := hf.cover L[n]
  obtain ⟨k,hk⟩ := h m
  refine ⟨k,fun x hx => ?_⟩
  rw [application_iter hf hg]
  exact hf.incl hk _ (elementary_level hf.toElementary m _ hm _ hx)

theorem application_atLevel {X : Type u} [Rank X] {f g : X → X}
    (hf : Map f) (hg : Elementary g) {m n : Nat} (hm : AtLevel g m)
    (he : f L[m] = L[n]) : AtLevel (f ⋆ g) n := by
  refine ⟨?_ ,?_⟩
  · intro x hx
    rw [← he] at hx
    exact image_fixed hf hg L[m] hm.1 _ hx
  · rw [← he,braid hf hg]
    exact hf.mem.mpr hm.2

namespace Ladder
variable (A : Ladder.{u}) {f : A.Carrier → A.Carrier}

noncomputable def orbitExt (hf : Good f) (ho : Ordinal A.height) {m : Nat}
    (ha : AtLevel f m) (h : CofinalOrbit f L[m]) : RankExtender A.height :=
  ⟨A,rfl,f,hf,A.κ m,A.J_i2_cofinal hf ho ha h⟩

theorem grouped_application {j g : A.Carrier → A.Carrier}
    (hj : Start j) (hf : Good f) (hg : Good g) :
    Ult hf (A.groupedCode (hf.application hg)) := by
  apply (A.groupedCode_derived_iff hj (hf.application hg) hf).mpr
  rw [A.derived_eq (hf.application hg)]
  exact (membership_iff A.founded hf _).mpr (image_below hf.toMap hg.toElementary).1

end Ladder

/-- A genuine nontransitive two-edge pattern on same-height rank-to-rank
extenders, witnessed in the original grouped measure presentation.
The endpoints have the same critical point and distinct codes. -/
theorem same_height_nontransitive {j : V.{u} → V.{u}} {M} {κ lam : V.{u}}
    (H : I2 j M κ lam) :
    ∃ (E₀ E₁ E₂ : RankExtender lam),
      E₂.crit = E₀.crit ∧ E₁.crit ≠ E₀.crit ∧
      E₂.A.groupedCode E₂.good ≠ E₀.A.groupedCode E₀.good ∧
      groupedMitchell E₁ E₀ ∧ groupedMitchell E₂ E₁ ∧ ¬ groupedMitchell E₂ E₀ := by
  let A := H.ladder
  let S : Mask := fun i => 2 ≤ i
  let g := anchor H.embedding.restrict S 0
  let h := g ⋆ g
  let e := h ⋆ g
  have hg : Good g := H.start.anchorGood S 0
  have hh : Good h := hg.application hg
  have he : Good e := hh.application hg
  have hS : ¬ S 0 := by unfold S; omega
  have gAt : AtLevel g 0 := by
    have h' := H.start.critical hS
    change AtLevel g (mark 0) at h'
    exact h'
  have gCof : CofinalOrbit g L[0] := by
    intro n
    exact ⟨n,H.start.anchorOrbit hS n⟩
  have prodFix (n : Nat) (hn : n ≤ 2) : prod H.embedding.restrict S L[n] = L[n] := by
    unfold prod
    rw [H.start.stop S S 0 L[n] (by intro i _ hi; have := index_low S i; unfold S at hi; exact below (by omega))]
    rfl
  have gMove (n : Nat) (hn : n ≤ 1) : g L[n] = L[n+1] := by
    unfold g anchor
    have hi : index S 0 = 0 := rfl
    rw [hi,← prodFix n (by omega),braid (H.start.prodGood S).toMap
      (H.start.power 0).toElementary,H.start.powerShift (Nat.zero_le _),prodFix (n+1) (by omega)]
  have hg0 := gMove 0 (by omega)
  have hg1 := gMove 1 (by omega)
  have hAt : AtLevel h 1 := application_atLevel hg.toMap hg.toElementary gAt hg0
  have hCof : CofinalOrbit h L[1] := by
    rw [← hg0]
    exact application_orbit hg.toMap hg.toElementary gCof
  have hh0 : h L[0] = L[0] := hAt.1 _ (by exact below (by omega))
  have eAt : AtLevel e 0 := application_atLevel hh.toMap hg.toElementary gAt hh0
  have eCof : CofinalOrbit e L[0] := by
    rw [← hh0]
    exact application_orbit hh.toMap hg.toElementary gCof
  let E₀ := A.orbitExt hg H.ordinal gAt gCof
  let E₁ := A.orbitExt hh H.ordinal hAt hCof
  let E₂ := A.orbitExt he H.ordinal eAt eCof
  have h01 : groupedMitchell E₁ E₀ := A.grouped_application H.start hg hg
  have h12 : groupedMitchell E₂ E₁ := A.grouped_application H.start hh hg
  have hn : ¬ groupedMitchell E₂ E₀ := by
    intro hm
    have hde := (A.groupedCode_derived_iff H.start he hg).mp hm
    have hge := A.graphCode_in_target he hg hde
    have hgh : Ult hg (A.graphCode h) :=
      (membership_iff A.founded hg _).mpr (image_below hg.toMap hg.toElementary).2
    have hgg := A.graphRecover_target hg hh hg hgh hge
    have hread := read_graph hg.toElementary ((membership_iff A.founded hg _).mp hgg)
    exact H.start.diagonal 0 (T := S) (fun n => ⟨n+2,by omega,by unfold S; omega⟩) hread
  have hcrit : E₁.crit ≠ E₀.crit := by
    change A.κ 1 ≠ A.κ 0
    intro e
    exact V.irr _ (e ▸ A.next 0)
  have hdiff : E₂.A.groupedCode E₂.good ≠ E₀.A.groupedCode E₀.good := by
    intro hcode
    have eg := (A.groupedCode_eq_iff H.start he hg).mp hcode
    have eh0 : e L[0] = L[2] := by
      unfold e
      rw [← hh0,braid hh.toMap hg.toElementary,hg0]
      unfold h
      rw [← hg0,braid hg.toMap hg.toElementary,hg0,hg1]
    have hlev := congrFun eg L[0]
    change e L[0] = g L[0] at hlev
    rw [eh0,hg0] at hlev
    have e' := level_eq.mp hlev
    omega
  exact ⟨E₀,E₁,E₂,rfl,hcrit,hdiff,h01,h12,hn⟩

end Mitchell
