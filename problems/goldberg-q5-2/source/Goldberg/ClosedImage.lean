import Goldberg.SegmentBounded
import YesMetaZFC.SetTheory.CumulativeClosure

/- The choice-free graph arguments used to convert a reflected parameter
   set with a small injection into pointwise coverage of the quotient. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}
variable (I : 𝒞.Interpretation M)

set_predicate_rule image_entry := Formula.satisfies_orderedPairMem_iff

/-- A single default in nonempty A suffices to obtain a set surjection
B → A from an internal injection A → B. -/
theorem surjection_of_injection (z : M.Models ZF) (em : ∀ P : Prop, P ∨ ¬ P)
    {A B g : M.Domain} (inj : M.IsSetInjectionFromTo I g A B)
    (nonempty : ∃ a, M.mem a A) :
    ∃ f, M.IsSetFunctionFromTo I f B A ∧ M.IsSetSurjectiveOnto I f B A := by
  obtain ⟨a₀,ha₀⟩ := nonempty
  obtainₛ f, rel, spec := ⟪b ∈ B ↦ a ∈ A |
    image_entry(a,b,g) ∨ (a = a₀ ∧ ¬ ∃ a' ∈ A, image_entry(a',b,g))⟫ using I
  · intro b _
    rcases em (∃ a, M.mem a A ∧ M.PairMember I a b g) with h | h
    · obtain ⟨a,_,e⟩ := h
      exact ⟨a,.inl e⟩
    · exact ⟨a₀,.inr ⟨rfl,h⟩⟩
  · intro b _ a a' e e'
    rcases e with e | ⟨rfl,no⟩ <;> rcases e' with e' | ⟨rfl,no'⟩
    · exact inj.2 a a' b e e'
    · exact (no' ⟨a,inj.1.input_mem_of_pairMember e,e⟩).elim
    · exact (no ⟨a',inj.1.input_mem_of_pairMember e',e'⟩).elim
    · rfl
  · intro b a _ e
    rcases e with h | ⟨rfl,_⟩
    · exact inj.1.input_mem_of_pairMember h
    · exact ha₀
  · refine ⟨f,rel,?_⟩
    intro a ha
    obtain ⟨b,hb,e⟩ := inj.1.2.2 a ha
    exact ⟨b,hb,(spec b a).mpr ⟨hb,.inl e⟩⟩

/-- Restrict an actual internal injection to a smaller source and codomain.
No external function is converted to a model set. -/
theorem injection_restrict (z : M.Models ZF) {S T g A B : M.Domain}
    (inj : M.IsSetInjectionFromTo I g S T) (small : M.MemberSubset A S)
    (range : ∀ a b, M.mem a A → M.PairMember I a b g → M.mem b B) :
    ∃ f, M.IsSetInjectionFromTo I f A B := by
  obtainₛ f, gfun, spec := ⟪a ∈ A ↦ b ∈ B | image_entry(a,b,g)⟫ using I
  · intro a ha
    obtain ⟨b,_,e⟩ := inj.1.2.2 a (small a ha)
    exact ⟨b,e⟩
  · exact ⟨f,gfun,fun a a' b e e' =>
      inj.2 a a' b ((spec a b).mp e).2 ((spec a' b).mp e').2⟩

open YesMetaZFC.SetTheory.InnerModel in
/-- The graph that reverses a small injection belongs to the given limit
rank segment, even though its existence was proved in the ambient ZF model. -/
theorem surjection_mem_limit_rank (z : M.Models ZF) (em : ∀ P : Prop, P ∨ ¬ P)
    {α V A B g : M.Domain} (hv : V_d (kp_pair_l (ZF.modelsKP z)) α V)
    (hα : M.IsLimitOrdinal α) (ha : M.mem A V) (hb : M.mem B V)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) g A B)
    (nonempty : ∃ a, M.mem a A) :
    ∃ f, M.mem f V ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) f B A ∧
      M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP z)) f B A := by
  let J := kp_pair_l (ZF.modelsKP z)
  obtain ⟨f,ff,onto⟩ := surjection_of_injection J z em inj nonempty
  obtain ⟨R,hR,aR,bR⟩ := v_joint_bound_l J hv ha hb
  refine ⟨f,v_relation_mem_l J hv hα hR ?_,ff,onto⟩
  intro p hp
  obtain ⟨b,a,pair⟩ := ff.1.1 p hp
  have e : M.PairMember J b a f := ⟨p,pair,hp⟩
  exact ⟨b,bR b (ff.input_mem_of_pairMember e),a,aR a (ff.output_mem_of_pairMember e),pair⟩

/-- j[A] exhausts j(A), as an assertion about actual members. -/
def FullImage (j : M.Domain → M.Domain) (A : M.Domain) : Prop :=
  ∀ y, M.mem y (j A) → ∃ x, M.mem x A ∧ j x = y

open YesMetaZFC.SetTheory.InnerModel in
/-- The closure assertion reflected in the downward-embedding step. Its
indexing surjections are required to be actual elements of the source. -/
def ClosedOnSurjectiveImages (z : M.Models ZF) (j : M.Domain → M.Domain)
    (V B : M.Domain) : Prop :=
  ∀ A f, M.mem A V → M.mem f V →
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) f B A →
    M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP z)) f B A →
    FullImage j A

open YesMetaZFC.SetTheory.InnerModel in
/-- Once that closure assertion has been obtained, the low-rank inverse
graph makes the reflected small parameter itself pointwise covered. -/
theorem fullImage_of_low_injection (z : M.Models ZF) (em : ∀ P : Prop, P ∨ ¬ P)
    {j : M.Domain → M.Domain} {α V A B g : M.Domain}
    (hv : V_d (kp_pair_l (ZF.modelsKP z)) α V)
    (hα : M.IsLimitOrdinal α) (ha : M.mem A V) (hb : M.mem B V)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) g A B)
    (nonempty : ∃ a, M.mem a A)
    (closed : ClosedOnSurjectiveImages z j V B) : FullImage j A := by
  obtain ⟨f,hf,surj,onto⟩ := surjection_mem_limit_rank z em hv hα ha hb inj nonempty
  exact closed A f ha hf surj onto

/-- Pointwise coverage travels along a surjection when the original
function graph and its image are both available as internal sets. -/
theorem fullImage_of_surjection {j : M.Domain → M.Domain} {A B f : M.Domain}
    (source : M.IsSetFunctionFromTo I f A B)
    (target : M.IsSetFunctionFromTo I (j f) (j A) (j B))
    (onto : M.IsSetSurjectiveOnto I (j f) (j A) (j B))
    (map : ∀ a b, M.PairMember I a b f → M.PairMember I (j a) (j b) (j f))
    (full : FullImage j A) : FullImage j B := by
  intro y hy
  obtain ⟨v,hv,e⟩ := onto y hy
  obtain ⟨a,ha,rfl⟩ := full v hv
  obtain ⟨b,hb,ab⟩ := source.2.2 a ha
  exact ⟨b,hb,target.1.2 (j a) (j b) y (map a b ab) e⟩

section GraphTransfer
open YesMetaZFC.SetTheory.InnerModel
variable {j : M.Domain → M.Domain}

set_predicate Onto0 / onto0_m (A B f) in M satisfies onto0_sat :=
  ⟪∀ b ∈ B, ∃ a ∈ A, rd_entry0_sat_l(a,b,f)⟫

theorem onto0_bdd {n : Nat} (A B f : Term n) :
    Formula.IsDelta0 (onto0_m A B f) :=
  .forallMem _ (.existsMem _ (rd_entry0_delta_l ..))

/-- The functions here are actual model sets: transfer of their function
and onto certificates is bounded, as is transfer of an individual edge. -/
theorem fullImage_of_transferred_surjection (z : M.Models ZF) {A B f : M.Domain}
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) f A B)
    (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP z)) f A B)
    (bounded : ∀ a b c, (a = A ∨ a = B ∨ a = f ∨ M.mem a A ∨ M.mem a B) →
      (b = A ∨ b = B ∨ b = f ∨ M.mem b A ∨ M.mem b B) →
      (c = A ∨ c = B ∨ c = f ∨ M.mem c A ∨ M.mem c B) →
      ∀ φ : Formula 1 3, Formula.IsDelta0 φ →
      (Formula.satisfies (triple M a b c) φ ↔
        Formula.satisfies (triple M (j a) (j b) (j c)) φ))
    (full : FullImage j A) : FullImage j B := by
  let K := ZF.modelsKP z
  have ff := bounded A B f (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inl rfl)))
    _ (fn0_delta_l (.bound 0) (.bound 1) (.bound 2))
  rw [fn0_sat_l z.1,fn0_sat_l z.1] at ff
  have ft : M.IsSetFunctionFromTo (kp_pair_l K) (j f) (j A) (j B) :=
    fn0_function_l K (ff.mp (fn0_of_function_l K fn))
  have oo := bounded A B f (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inl rfl)))
    _ (onto0_bdd (.bound 0) (.bound 1) (.bound 2))
  rw [onto0_sat z.1,onto0_sat z.1] at oo
  apply fullImage_of_surjection (kp_pair_l K) fn ft (oo.mp onto) _ full
  intro a b e
  have ha := fn.input_mem_of_pairMember e
  have hb := fn.output_mem_of_pairMember e
  have ee := bounded a b f (.inr (.inr (.inr (.inl ha))))
    (.inr (.inr (.inr (.inr hb)))) (.inr (.inr (.inl rfl))) _
    (rd_entry0_delta_l (.bound 0) (.bound 1) (.bound 2))
  rw [rd_entry0_sat_l z.1,rd_entry0_sat_l z.1] at ee
  exact ee.mp e

variable {S T : M.Domain}
variable {sn : Nonempty {a : M.Domain // M.mem a S}}
variable {tn : Nonempty {a : M.Domain // M.mem a T}}

/-- A surjection in the source segment carries pointwise closure to its
codomain. Its bounded graph certificates transfer automatically. -/
theorem fullImage_of_segment_surjection (z : M.Models ZF)
    (trS : M.TransitiveSet S) (trT : M.TransitiveSet T)
    (maps : ∀ a, M.mem a S → M.mem (j a) T)
    (elem : SegmentElementary (s := sn) (t := tn) j maps)
    {A B f : M.Domain} (aS : M.mem A S) (bS : M.mem B S) (fS : M.mem f S)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) f A B)
    (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP z)) f A B)
    (full : FullImage j A) : FullImage j B := by
  apply fullImage_of_transferred_surjection z fn onto _ full
  have loc (a : M.Domain) (h : a = A ∨ a = B ∨ a = f ∨ M.mem a A ∨ M.mem a B) :
      Local M A B f a := by
    rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
  exact fun a b c ha hb hc =>
    frame_bounded_of_segments trS trT j maps elem aS bS fS a b c
      (loc a ha) (loc b hb) (loc c hc)

/-- This is the double-image step in downward reflection: once the graph
of j restricted to A belongs to the source, closure on A implies closure
on j(A). In particular the next image requires no new choice of preimages. -/
theorem fullImage_image_of_restriction (z : M.Models ZF)
    (trS : M.TransitiveSet S) (trT : M.TransitiveSet T)
    (maps : ∀ a, M.mem a S → M.mem (j a) T)
    (elem : SegmentElementary (s := sn) (t := tn) j maps)
    {A f : M.Domain} (aS : M.mem A S) (jaS : M.mem (j A) S) (fS : M.mem f S)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) f A (j A))
    (graph : ∀ a, M.mem a A → M.PairMember (kp_pair_l (ZF.modelsKP z)) a (j a) f)
    (full : FullImage j A) : FullImage j (j A) := by
  apply fullImage_of_segment_surjection z trS trT maps elem aS jaS fS fn _ full
  intro y hy
  obtain ⟨a,ha,rfl⟩ := full y hy
  exact ⟨a,ha,graph a ha⟩

end GraphTransfer

/-- Apply pointwise coverage to a quotient indexed by a small parameter
without treating an external indexing function as a set of the model. -/
theorem quotient_cover_of_internal_surjection (z : M.Models ZF)
    {j : M.Domain → M.Domain} {A Q f Y E X F P : M.Domain}
    (source : M.IsSetFunctionFromTo I f A Q)
    (target : M.IsSetFunctionFromTo I (j f) (j A) (j Q))
    (onto : M.IsSetSurjectiveOnto I (j f) (j A) (j Q))
    (map : ∀ a q, M.PairMember I a q f → M.PairMember I (j a) (j q) (j f))
    (full : FullImage j A)
    (hp₀ : M.IsPowerSetOf P Y) (hp₁ : M.IsPowerSetOf (j P) X)
    (hf₀ : FilterZF.IsFilter_d (ℳ := M) Y E)
    (hf₁ : FilterZF.IsFilter_d (ℳ := M) X F)
    (hq₀ : FilterQuotient (M := M) P E Q)
    (hq₁ : FilterQuotient (M := M) (j P) F (j Q))
    (preserve : ∀ B q, M.mem B P → M.mem q Q → M.mem B q → M.mem (j B) (j q)) :
    ∀ B, M.MemberSubset B X → ∃ D, M.MemberSubset D Y ∧ Same M F B (j D) :=
  cover_of_quotient_image z j hp₀ hp₁ hf₀ hf₁ hq₀ hq₁
    (fullImage_of_surjection I source target onto map full) preserve

open YesMetaZFC.SetTheory.InnerModel in
theorem quotient_fullImage_from_low_injection (z : M.Models ZF)
    (em : ∀ P : Prop, P ∨ ¬ P) {j : M.Domain → M.Domain}
    {α V W A B Q f g : M.Domain}
    {vn : Nonempty {a : M.Domain // M.mem a V}}
    {wn : Nonempty {a : M.Domain // M.mem a W}}
    (hv : V_d (kp_pair_l (ZF.modelsKP z)) α V) (halim : M.IsLimitOrdinal α)
    (trV : M.TransitiveSet V) (trW : M.TransitiveSet W)
    (maps : ∀ a, M.mem a V → M.mem (j a) W)
    (elem : SegmentElementary (s := vn) (t := wn) j maps)
    (aV : M.mem A V) (bV : M.mem B V) (qV : M.mem Q V) (fV : M.mem f V)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) g A B)
    (nonempty : ∃ a, M.mem a A) (closed : ClosedOnSurjectiveImages z j V B)
    (qfn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) f A Q)
    (qonto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP z)) f A Q) :
    FullImage j Q :=
  fullImage_of_segment_surjection z trV trW maps elem aV qV fV qfn qonto
    (fullImage_of_low_injection z em hv halim aV bV inj nonempty closed)

end Goldberg.Internal
