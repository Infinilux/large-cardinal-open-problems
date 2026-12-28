import FinPowerKatetov

/-! Every positive subset of a nonzero countable Fubini Fin power
contains an injective preimage-preserving copy of a (possibly higher)
countable power. The actual limit indices are handled cofinally. -/
open Set Ordinal
namespace ShelahFilters

def PositiveEmbed (E D : Data) (A : Set D.X) (f : E.X → D.X) : Prop :=
  Function.Injective f ∧ Set.range f ⊆ A ∧ KatMap D E f

theorem finite_tail {A : Set ℕ} (h : A.Finite) : ∃ N, ∀ n≥N, n∉A := by
  obtain ⟨b,hb⟩ := h.bddAbove
  exact ⟨b+1,fun n hn h => (not_le_of_gt (lt_of_lt_of_le (Nat.lt_succ_self _) hn)) (hb h)⟩

theorem infinite_nat_cofinal {A : Set ℕ} (h : A.Infinite) :
    ∀ n, ∃ m∈A, n<m := by
  intro n
  by_contra hn
  push Not at hn
  exact h ((Set.finite_Iic n).subset hn)

/-- A strictly increasing cofinal sequence selected from any cofinal
subset of a countable linear order. -/
theorem cofinal_seq {X : Type} [LinearOrder X] [Countable X] [Nonempty X]
    (P : Set X) (h : ∀ x, ∃ y∈P, x<y) :
    ∃ r : ℕ → X, StrictMono r ∧ (∀ n, r n∈P) ∧ ∀ x, ∃ n, x<r n := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat X
  let enum n : X := if h : ∃ x, e x=n then h.choose else Classical.choice inferInstance
  have onto : Function.Surjective enum := by
    intro x
    refine ⟨e x,?_⟩
    have hp : ∃ y, e y=e x := ⟨x,rfl⟩
    unfold enum
    rw [dite_eq_left hp]
    exact he hp.choose_spec
  choose next hP hlt using h
  let r : ℕ → X := Nat.rec (next (enum 0)) (fun n x => next (max x (enum (n+1))))
  have step n : r n < r (n+1) :=
    (le_max_left _ _).trans_lt (hlt _)
  refine ⟨r,strictMono_nat_of_lt_succ step,?_,?_⟩
  · intro n; cases n <;> exact hP _
  · intro x
    obtain ⟨n,rfl⟩ := onto x
    cases n with
    | zero => exact ⟨0,hlt _⟩
    | succ n => exact ⟨n+1,(le_max_right _ _).trans_lt (hlt _)⟩

/-- A uniform row bound is built using the supremum of the countably
many witness ranks, then the already proved bijective Katětov
monotonicity. -/
theorem amalgamate_positive_rows {D : Data} {σ : D.X → Ordinal.{0}}
    {A : Set (Sum D (fun i => pow (σ i))).X}
    (r : ℕ → D.X) (ri : Function.Injective r)
    (tail : ∀ C : Set (Sum D (fun i => pow (σ i))).X,
      (Sum D (fun i => pow (σ i))).small C → ∃ N, ∀ n≥N, (pow (σ (r n))).small (sec C (r n)))
    (child : ∀ n, ∃ γ, 0<γ ∧ γ<ω₁ ∧
      ∃ f : (pow γ).X → (pow (σ (r n))).X, PositiveEmbed (pow γ) (pow (σ (r n))) (sec A (r n)) f) :
    ∃ γ, 0<γ ∧ γ<ω₁ ∧ ∃ f : (pow γ).X → (Sum D (fun i => pow (σ i))).X,
      PositiveEmbed (pow γ) (Sum D (fun i => pow (σ i))) A f := by
  classical
  choose γ hpos hcount f hf using child
  let θ := ⨆ n, γ n
  have hθ : θ<ω₁ := Ordinal.iSup_lt_omega_one hcount
  have hθpos : 0<θ := (hpos 0).trans_le (Ordinal.le_iSup γ 0)
  choose e he using fun n => pow_katetov_bijective (hpos n) (Ordinal.le_iSup γ n) hθ
  refine ⟨θ+1,(hθpos.trans_le (by simp)),(Cardinal.isSuccLimit_omega 1).add_one_lt hθ,?_⟩
  rw [pow_succ]
  let g (x : (Sum finNat (fun _ => pow θ)).X) : (Sum D (fun i => pow (σ i))).X :=
    ⟨r x.1,f x.1 (e x.1 x.2)⟩
  refine ⟨g,?_,?_,?_⟩
  · rintro ⟨n,x⟩ ⟨m,y⟩ h
    have hnm : n=m := ri (congrArg Sigma.fst h)
    subst m
    have eq : f n (e n x)=f n (e n y) := eq_of_heq (Sigma.mk.inj h).2
    have hxy := (e n).injective ((hf n).1 eq)
    subst y; rfl
  · rintro _ ⟨⟨n,x⟩,rfl⟩
    exact (hf n).2.1 ⟨e n x,rfl⟩
  · intro C hc
    obtain ⟨N,hN⟩ := tail C hc
    change {n : ℕ | ¬(pow θ).small ((e n) ⁻¹' ((f n) ⁻¹' sec C (r n)))}.Finite
    refine (Set.finite_Iio N).subset ?_
    intro n hn
    by_contra hn'
    exact hn (he n _ ((hf n).2.2 _ (hN n (le_of_not_gt hn'))))

/-- The positive-set embedding lemma of the paper proof. -/
theorem positive_embed {α : Ordinal.{0}} (hpos : 0<α) (hcount : α<ω₁)
    {A : Set (pow α).X} (hA : ¬(pow α).small A) :
    ∃ γ, 0<γ ∧ γ<ω₁ ∧ ∃ f : (pow γ).X → (pow α).X, PositiveEmbed (pow γ) (pow α) A f := by
  induction α using Ordinal.limitRecOn with
  | zero => exact (lt_irrefl _ hpos).elim
  | add_one α ih =>
    by_cases hzero : α=0
    · subst α
      have law : ∀ B : Set (pow 1).X, ¬(pow 1).small B → ∃ γ, 0<γ ∧ γ<ω₁ ∧
          ∃ f : (pow γ).X → (pow 1).X, PositiveEmbed (pow γ) (pow 1) B f := by
        intro B hB
        have h1pos : (0:Ordinal.{0})<1 := by simp
        have h1count : (1:Ordinal.{0})<ω₁ := by simpa only [zero_add] using hcount
        have hinf : B.Infinite := fun h => hB ((pow_one_finite B).mpr h)
        have _ : Countable (pow 1).X := pow_countable h1count
        have _ : Infinite (pow 1).X := pow_infinite h1pos
        have _ : Infinite B := Set.infinite_coe_iff.mpr hinf
        obtain ⟨e⟩ : Nonempty ((pow 1).X ≃ B) := nonempty_equiv_of_countable
        let f : (pow 1).X ↪ (pow 1).X := ⟨fun x => (e x).val,fun x y h => e.injective (Subtype.ext h)⟩
        refine ⟨1,h1pos,h1count,f,f.injective,?_ ,?_⟩
        · rintro _ ⟨x,rfl⟩
          exact (e x).prop
        · intro C hc
          exact (pow_one_finite _).mpr (((pow_one_finite _).mp hc).preimage_embedding f)
      rw [←show (0:Ordinal.{0})+1=1 by simp] at law
      simpa only [zero_add] using law A hA
    · have ha : 0<α := lt_of_le_of_ne zero_le (Ne.symm hzero)
      have hca : α<ω₁ := (show α<α+1 by simp).trans hcount
      -- Generalize the dependent carrier together with its subset.
      have law : ∀ A : Set (Sum finNat (fun _ => pow α)).X,
          ¬(Sum finNat (fun _ => pow α)).small A →
          ∃ γ, 0<γ ∧ γ<ω₁ ∧ ∃ f : (pow γ).X → (Sum finNat (fun _ => pow α)).X,
            PositiveEmbed (pow γ) (Sum finNat (fun _ => pow α)) A f := by
        intro B hB
        let P : Set ℕ := {n | ¬(pow α).small (sec B n)}
        have hP : P.Infinite := hB
        obtain ⟨r,hr,hgood,_⟩ := cofinal_seq P (infinite_nat_cofinal hP)
        refine amalgamate_positive_rows (D:=finNat) (σ:=fun _ => α) r hr.injective ?_ ?_
        · intro C hc
          obtain ⟨N,hN⟩ := finite_tail (hc.preimage (fun _ _ _ _ e => hr.injective e))
          exact ⟨N,fun n hn => by by_contra hb; exact hN n hn hb⟩
        · intro n
          exact ih ha hca (hgood n)
      rw [←pow_succ] at law
      exact law A hA
  | limit α hl ih =>
    have law : ∀ A : Set (Sum (boundedOrd α) (fun i => pow i.toOrd.val)).X,
        ¬(Sum (boundedOrd α) (fun i => pow i.toOrd.val)).small A →
        ∃ γ, 0<γ ∧ γ<ω₁ ∧ ∃ f : (pow γ).X → (Sum (boundedOrd α) (fun i => pow i.toOrd.val)).X,
          PositiveEmbed (pow γ) (Sum (boundedOrd α) (fun i => pow i.toOrd.val)) A f := by
      intro B hB
      let P : Set α.ToType := {i | 0 < i.toOrd.val ∧ ¬(pow i.toOrd.val).small (sec B i)}
      have hcof : ∀ x : α.ToType, ∃ y∈P, x<y := by
        intro x
        obtain ⟨b,hb⟩ := ord_index_later hl x
        have h' : ∃ i, ¬(pow i.toOrd.val).small (sec B i) ∧ b ≤ i := by
          by_contra hn
          push Not at hn
          apply hB
          exact ⟨b,fun i hi => hn i hi⟩
        obtain ⟨i,hi,hbi⟩ := h'
        have hxi := hb.trans_le hbi
        have hpos : 0 < i.toOrd.val := by
          have hlt : x.toOrd.val < i.toOrd.val := (Ordinal.ToType.mk.symm.lt_iff_lt).mpr hxi
          exact zero_le.trans_lt hlt
        exact ⟨i,⟨hpos,hi⟩,hxi⟩
      have _ : Countable α.ToType := Cardinal.countable_toType_of_lt_omega_one hcount
      have _ : Nonempty α.ToType := ord_index_nonempty hl
      obtain ⟨r,hr,hgood,hcofr⟩ := cofinal_seq P hcof
      refine amalgamate_positive_rows (D:=boundedOrd α) (σ:=fun i => i.toOrd.val) r hr.injective ?_ ?_
      · rintro C ⟨b,hb⟩
        obtain ⟨N,hN⟩ := hcofr b
        exact ⟨N,fun n hn => by
          by_contra hbad
          exact (not_lt_of_ge (hN.trans_le (hr.monotone hn)).le) (hb (r n) hbad)⟩
      · intro n
        exact ih (r n).toOrd.val (r n).toOrd.prop (hgood n).1 ((r n).toOrd.prop.trans hcount) (hgood n).2
    rw [←pow_limit hl] at law
    exact law A hA

#print axioms positive_embed
end ShelahFilters
