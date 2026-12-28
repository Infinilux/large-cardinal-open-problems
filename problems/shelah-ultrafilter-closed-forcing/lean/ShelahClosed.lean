import FinPowerPositive
import Mathlib.Order.Filter.Basic

/-! Balderas–Chodounský–Guzmán Question 73.
Closure is proved for literal isomorphic copies of Fin^α on ω, with
an actual bijection onto the entire base. The final theorem is about
Mathlib filters with the order of increasing strength. -/
open Set Ordinal Filter
namespace ShelahFilters

abbrev NatData (I : Set ℕ → Prop) : Data := ⟨ℕ,I⟩

/-- Literal power isomorphism, not equivalence in the Katětov order. -/
def PowerCopy (I : Set ℕ → Prop) : Prop :=
  ∃ α : Ordinal.{0}, α<ω₁ ∧
    ∃ e : (pow α).X ≃ ℕ, ∀ A, I A ↔ (pow α).small (e ⁻¹' A)

theorem powerCopy_positive {I : Set ℕ → Prop} (h : PowerCopy I) :
    ∃ α : Ordinal.{0}, 0<α ∧ α<ω₁ ∧
    ∃ e : (pow α).X ≃ ℕ, ∀ A, I A ↔ (pow α).small (e ⁻¹' A) := by
  obtain ⟨α,hα,e,he⟩ := h
  refine ⟨α,?_ ,hα,e,he⟩
  by_contra hn
  have eq : α=0 := le_antisymm (le_of_not_gt hn) zero_le
  have hfin : Finite (pow α).X := by rw [eq,pow_zero]; exact inferInstanceAs (Finite Unit)
  have _ : Finite (pow α).X := hfin
  have _ : Finite ℕ := Finite.of_surjective e e.surjective
  exact not_finite ℕ

theorem copy_ideal {I : Set ℕ → Prop} (h : PowerCopy I) : IsIdeal (NatData I) := by
  obtain ⟨α,_,e,he⟩ := h
  have hP := pow_ideal α
  refine ⟨?_,?_,?_,?_⟩
  · exact (he _).mpr (by simpa using hP.1)
  · intro A B hab hb
    exact (he _).mpr (hP.2.1 _ _ (preimage_mono hab) ((he _).mp hb))
  · intro A B ha hb
    exact (he _).mpr (by rw [Set.preimage_union]; exact hP.2.2.1 _ _ ((he _).mp ha) ((he _).mp hb))
  · intro h
    exact hP.2.2.2 (by simpa using (he _).mp h)

theorem copy_fin {I : Set ℕ → Prop} (h : PowerCopy I) : FinSmall (NatData I) := by
  obtain ⟨α,hpos,_,e,he⟩ := powerCopy_positive h
  exact fun A ha => (he A).mpr (pow_fin hpos _ (ha.preimage_embedding e.toEmbedding))

theorem copy_positive_embed {I : Set ℕ → Prop} (h : PowerCopy I)
    {A : Set ℕ} (hA : ¬I A) :
    ∃ γ, 0<γ ∧ γ<ω₁ ∧ ∃ f : (pow γ).X → ℕ, PositiveEmbed (pow γ) (NatData I) A f := by
  obtain ⟨α,hpos,hcount,e,he⟩ := powerCopy_positive h
  obtain ⟨γ,hg,hc,f,hf⟩ := positive_embed hpos hcount ((he A).not.mp hA)
  refine ⟨γ,hg,hc,e ∘ f,e.injective.comp hf.1,?_ ,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact hf.2.1 ⟨x,rfl⟩
  · intro C hc
    exact hf.2.2 _ ((he C).mp hc)

/-- A strict chain yields pairwise disjoint positive sets. -/
theorem disjoint_positive {I : ℕ → Set ℕ → Prop} (hI : ∀ n, PowerCopy (I n))
    (inc : ∀ n m, n≤m → ∀ A, I n A → I m A)
    (strict : ∀ n, ∃ C, I (n+1) C ∧ ¬I n C) :
    ∃ A : ℕ → Set ℕ, (∀ n, ¬I n (A n)) ∧ Pairwise (fun n m => Disjoint (A n) (A m)) := by
  classical
  choose C hC hnC using strict
  let A n := C n \ ⋃ i ∈ Finset.range n, C i
  have prev n : I n (⋃ i ∈ Finset.range n, C i) := by
    have hi (i : ℕ) (hi : i ∈ Finset.range n) : I n (C i) :=
      inc (i+1) n (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) _ (hC i)
    have gen : ∀ S : Finset ℕ, (∀ i∈S, I n (C i)) → I n (⋃ i∈S, C i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simpa using (copy_ideal (hI n)).1
      | insert a S ha ih =>
        intro hs
        rw [Finset.set_biUnion_insert]
        exact (copy_ideal (hI n)).2.2.1 _ _ (hs a (Finset.mem_insert_self _ _))
          (ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)))
    exact gen _ hi
  refine ⟨A,?_,?_⟩
  · intro n ha
    have hU := (copy_ideal (hI n)).2.2.1 _ _ ha (prev n)
    apply hnC n
    exact (copy_ideal (hI n)).2.1 _ _ (fun x hx => by
      by_cases h : x∈⋃ i ∈ Finset.range n, C i
      · exact Or.inr h
      · exact Or.inl ⟨hx,h⟩) hU
  · intro n m e
    have hless {n m : ℕ} (hnm : n<m) : Disjoint (A n) (A m) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact hy.2 (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hnm,hx.1⟩⟩)
    exact (lt_or_gt_of_ne e).elim hless (fun h => (hless h).symm)

theorem copy_transport {D E : Data} (h : D=E) (b : E.X ≃ ℕ) :
    ∃ e : D.X ≃ ℕ, ∀ A, E.small (b ⁻¹' A) ↔ D.small (e ⁻¹' A) := by
  subst D
  exact ⟨b,fun _ => Iff.rfl⟩

/-- Countably many disjoint positive carriers can be amalgamated in a
literal successor-power copy on all of ℕ. The unused row is filled
by an actual bijection, using the infinite reserve provided by row 0. -/
theorem strict_copies_upper {I : ℕ → Set ℕ → Prop}
    (hI : ∀ n, PowerCopy (I n))
    (inc : ∀ n m, n≤m → ∀ A, I n A → I m A)
    (strict : ∀ n, ∃ C, I (n+1) C ∧ ¬I n C) :
    ∃ J, PowerCopy J ∧ ∀ n A, I n A → J A := by
  classical
  obtain ⟨A,hA,hd⟩ := disjoint_positive hI inc strict
  choose γ hγpos hγcount f hf using fun n => copy_positive_embed (hI n) (hA n)
  let θ := ⨆ n, γ n
  have hθpos : 0<θ := (hγpos 0).trans_le (Ordinal.le_iSup γ 0)
  have hθcount : θ<ω₁ := Ordinal.iSup_lt_omega_one hγcount
  choose e he using fun n => pow_katetov_bijective (hγpos n) (Ordinal.le_iSup γ n) hθcount
  let g (n : ℕ) : (pow θ).X ↪ ℕ :=
    ⟨f n ∘ e n,(hf n).1.comp (e n).injective⟩
  have gsub n : Set.range (g n) ⊆ A n := by
    rintro x ⟨y,rfl⟩
    exact (hf n).2.1 ⟨e n y,rfl⟩
  have gwitness (n : ℕ) (C : Set ℕ) (hc : I n C) :
      (pow θ).small ((g n) ⁻¹' C) := he n _ ((hf n).2.2 _ hc)
  let D := Sum finNat (fun _ => pow θ)
  let K : Set D.X := {x | 0<x.1}
  let kmap : K ↪ ℕ := ⟨fun x => g x.val.1 x.val.2,by
    rintro ⟨⟨i,x⟩,hi⟩ ⟨⟨j,y⟩,hj⟩ h
    change g i x = g j y at h
    have hi' : g i x ∈ A i := gsub i ⟨x,rfl⟩
    have hj' : g j y ∈ A j := gsub j ⟨y,rfl⟩
    have eq : i=j := by
      by_contra hne
      exact Set.disjoint_left.mp (hd hne) hi' (h.symm ▸ hj')
    subst j
    have ex := (g i).injective h
    subst y; rfl⟩
  have _ : Countable (pow θ).X := pow_countable hθcount
  have _ : Infinite (pow θ).X := pow_infinite hθpos
  have _ : Countable D.X := by
    change Countable (Σ _ : ℕ, (pow θ).X)
    infer_instance
  have leftInf : Kᶜ.Infinite := by
    have h : (Set.range fun x : (pow θ).X => (⟨0,x⟩ : D.X)).Infinite :=
      Set.infinite_range_of_injective (fun x y he => eq_of_heq (Sigma.mk.inj he).2)
    exact h.mono (by rintro _ ⟨x,rfl⟩; simp [K])
  have rightInf : (Set.range kmap)ᶜ.Infinite := by
    have h : (Set.range (g 0)).Infinite := Set.infinite_range_of_injective (g 0).injective
    refine h.mono ?_
    rintro z ⟨x,rfl⟩ ⟨⟨⟨j,y⟩,hj⟩,h⟩
    change 0<j at hj
    have e : g j y = g 0 x := h
    exact Set.disjoint_left.mp (hd (ne_of_lt hj)) (gsub 0 ⟨x,rfl⟩) (gsub j ⟨y,e⟩)
  obtain ⟨b,hb⟩ := patch_bijection K kmap leftInf rightInf
  let J : Set ℕ → Prop := fun C => D.small (b ⁻¹' C)
  refine ⟨J,⟨θ+1,(Cardinal.isSuccLimit_omega 1).add_one_lt hθcount,?_⟩,?_⟩
  · exact copy_transport (pow_succ θ) b
  · intro m C hc
    change D.small (b ⁻¹' C)
    change {n : ℕ | ¬(pow θ).small {x | b ⟨n,x⟩∈C}}.Finite
    refine (Set.finite_Iio (max 1 m)).subset ?_
    intro n hn
    by_contra hmem
    have hle : max 1 m ≤ n := le_of_not_gt hmem
    have hnpos : 0<n := (show 0<1 by decide).trans_le ((le_max_left 1 m).trans hle)
    have hs : (pow θ).small (g n ⁻¹' C) := gwitness n C (inc m n ((le_max_right 1 m).trans hle) _ hc)
    apply hn
    have er : {x | b (⟨n,x⟩ : D.X)∈C} = g n ⁻¹' C := by
      ext x
      change b ⟨n,x⟩∈C ↔ g n x∈C
      have ee : b (⟨n,x⟩ : D.X) = g n x := hb ⟨⟨n,x⟩,hnpos⟩
      rw [ee]
    rwa [er]

/-- A non-eventually-constant increasing chain has a cofinal strict
subsequence. Only countable recursion is needed. -/
theorem strict_subsequence (I : ℕ → Set ℕ → Prop)
    (inc : ∀ n m, n≤m → ∀ A, I n A → I m A)
    (h : ¬∃ N, ∀ m≥N, I m=I N) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ n, ∃ C, I (r (n+1)) C ∧ ¬I (r n) C := by
  classical
  have nextExists n : ∃ m, n<m ∧ ∃ C, I m C ∧ ¬I n C := by
    have hn : ¬∀ m≥n, I m=I n := fun he => h ⟨n,he⟩
    push Not at hn
    obtain ⟨m,hm,hne⟩ := hn
    have hlt := lt_of_le_of_ne hm (fun e => hne (e ▸ rfl))
    refine ⟨m,hlt,?_⟩
    by_contra hn
    push Not at hn
    apply hne
    funext C
    exact propext ⟨hn C, inc n m hm C⟩
  choose next hlt hnext using nextExists
  let r : ℕ → ℕ := Nat.rec 0 (fun _ x => next x)
  exact ⟨r,strictMono_nat_of_lt_succ (fun n => hlt (r n)),fun n => hnext (r n)⟩

theorem copies_upper {I : ℕ → Set ℕ → Prop}
    (hI : ∀ n, PowerCopy (I n))
    (inc : ∀ n m, n≤m → ∀ A, I n A → I m A) :
    ∃ J, PowerCopy J ∧ ∀ n A, I n A → J A := by
  classical
  by_cases h : ∃ N, ∀ m≥N, I m=I N
  · obtain ⟨N,hN⟩ := h
    refine ⟨I N,hI N,?_⟩
    intro n A ha
    rcases le_total n N with hl|hl
    · exact inc n N hl A ha
    · rwa [←hN n hl]
  · obtain ⟨r,hr,hstrict⟩ := strict_subsequence I inc h
    obtain ⟨J,hJ,hinc⟩ := strict_copies_upper (fun n => hI (r n))
      (fun n m hnm => inc (r n) (r m) (hr.monotone hnm)) hstrict
    exact ⟨J,hJ,fun n A ha => hinc n A (inc n (r n) (hr.id_le n) A ha)⟩

/-- A source forcing condition is an actual filter on ω whose dual
ideal is isomorphic to a nonzero countable Fubini power. -/
def Q (F : Filter ℕ) : Prop := PowerCopy (fun A => Aᶜ∈F)

def dualFilter (I : Set ℕ → Prop) (hI : IsIdeal (NatData I)) : Filter ℕ where
  sets := {A | I Aᶜ}
  univ_sets := by simpa using hI.1
  sets_of_superset := fun hA hAB => hI.2.1 _ _ (Set.compl_subset_compl.mpr hAB) hA
  inter_sets := fun {x y} hA hB => by
    change I (x∩y)ᶜ
    rw [Set.compl_inter]
    exact hI.2.2.1 _ _ hA hB

theorem dualFilter_read {I : Set ℕ → Prop} (hI : IsIdeal (NatData I)) (A : Set ℕ) :
    Aᶜ ∈ dualFilter I hI ↔ I A := by
  change I Aᶜᶜ ↔ I A
  rw [compl_compl]

/-- **Question 73:** the source forcing of iterated-Fin filters is
σ-closed in the strengthening order (larger filter families are
stronger; Mathlib's order on filters is the reverse-inclusion order).
The bound is a genuine condition of Q. -/
theorem question73 (F : ℕ → Filter ℕ) (h : ∀ n, Q (F n)) (dec : Antitone F) :
    ∃ G : Filter ℕ, Q G ∧ ∀ n, G≤F n := by
  obtain ⟨J,hJ,hcover⟩ := copies_upper (I:=fun n A => Aᶜ ∈ F n) h
    (fun n m hnm A ha => Filter.le_def.mp (dec hnm) _ ha)
  let G := dualFilter J (copy_ideal hJ)
  have eq : (fun A => Aᶜ ∈ G) = J :=
    funext fun A => propext (dualFilter_read (copy_ideal hJ) A)
  refine ⟨G,?_ ,?_⟩
  · change PowerCopy (fun A => Aᶜ ∈ G)
    rw [eq]
    exact hJ
  · intro n
    apply Filter.le_def.mpr
    intro A ha
    change J Aᶜ
    exact hcover n _ (by simpa using ha)

#print axioms question73
end ShelahFilters
