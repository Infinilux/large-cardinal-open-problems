import AmorphousDynamics

/-! The actual OD-type transfer of finite output representatives for
Hu–Mao–Shen Q6.1. No model-theoretic compactness or external finite recursion. -/
namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate MaskRange_d / maskrange_m (J f S) in M using I :=
  ⟪∀ x, x∈S ↔ ∃ i∈J, Formula.satisfies_orderedPairMem_iff(i,x,f)⟫

set_predicate InputRepresented_d / inputrepresented_m (A flag S U) in M using Z.1 :=
  ⟪(Formula.satisfies_isEmpty_iff(flag) ∧ Formula.satisfies_extensionalEq_iff_eq(U,S)) ∨
    ((∃ v∈flag, v∈flag) ∧ Complement_d(A,S,U))⟫

set_predicate OrbitAssertion_d / orbitassertion_m (ω A X f n J K flag s) in M using Z,I :=
  ⟪∃ S U V W g, MaskRange_d(J,s,S) ∧ InputRepresented_d(A,flag,S,U) ∧ U∈X ∧
    Orbit_d(ω,X,f,U,g) ∧ Formula.satisfies_orderedPairMem_iff(n,V,g) ∧
    MaskRange_d(K,s,W) ∧ FinitePart_d(ω,A,V,W)⟫

theorem mask_exists {n T s S : M.Domain} (hs : M.IsSetBijectionFromTo I s n T)
    (hS : M.MemberSubset S T) : ∃ J, M.MemberSubset J n ∧ MaskRange_d Z J s S := by
  obtainₛ J,hJ := ⟪i∈n | ∃ x∈S, ⟨i,x⟩[_]∈s⟫ using I
  refine ⟨J,fun i hi => ((hJ i).mp hi).1,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨i,hi,hix⟩ := hs.2 x (hS x hx)
    exact ⟨i,(hJ i).mpr ⟨hi,x,hx,hix⟩,hix⟩
  · rintro ⟨i,hi,hix⟩
    obtain ⟨_,y,hy,hiy⟩ := (hJ i).mp hi
    exact hs.1.1.1.2 i y x hiy hix ▸ hy

theorem mask_exists_range {n T s J : M.Domain} (hs : M.IsSetFunctionFromTo I s n T)
    (_hJ : M.MemberSubset J n) : ∃ S, M.MemberSubset S T ∧ MaskRange_d Z J s S := by
  obtainₛ S,hS := ⟪x∈T | ∃ i∈J, ⟨i,x⟩[_]∈s⟫ using I
  refine ⟨S,fun x hx => ((hS x).mp hx).1,fun x => (hS x).trans ⟨And.right,?_⟩⟩
  rintro ⟨i,hi,hix⟩
  exact ⟨hs.output_mem_of_pairMember hix,i,hi,hix⟩

theorem mask_unique {J s S T : M.Domain} (hs : MaskRange_d Z J s S)
    (ht : MaskRange_d Z J s T) : S=T :=
  Z.1.eq_of_same_members S T (fun x => (hs x).trans (ht x).symm)

theorem mask_transport {n T s t e J S S' : M.Domain}
    (hs : M.IsSetFunctionFromTo I s n T) (ht : M.IsSetFunctionFromTo I t n T)
    (he : M.IsSetBijectionFromTo I e T T)
    (align : ∀ i x y, M.PairMember I i x s → M.PairMember I i y t → M.PairMember I x y e)
    (hJ : M.MemberSubset J n) (hS : MaskRange_d Z J s S)
    (hS' : MaskRange_d Z J t S') :
    ∀ x y, M.PairMember I x y e → (M.mem x S ↔ M.mem y S') := by
  intro x y hxy
  constructor
  · intro hx
    obtain ⟨i,hi,hix⟩ := (hS x).mp hx
    obtain ⟨v,_,hiv⟩ := ht.2.2 i (hJ i hi)
    have eq := he.1.1.1.2 x v y (align i x v hix hiv) hxy
    exact (hS' y).mpr ⟨i,hi,eq ▸ hiv⟩
  · intro hy
    obtain ⟨i,hi,hiy⟩ := (hS' y).mp hy
    obtain ⟨v,_,hiv⟩ := hs.2.2 i (hJ i hi)
    have eq := he.1.2 v x y (align i v y hiv hiy) hxy
    exact (hS x).mpr ⟨i,hi,eq ▸ hiv⟩

theorem mask_transport_invariant {n T s t e J S : M.Domain}
    (hs : M.IsSetFunctionFromTo I s n T) (ht : M.IsSetFunctionFromTo I t n T)
    (he : M.IsSetBijectionFromTo I e T T)
    (align : ∀ i x y, M.PairMember I i x s → M.PairMember I i y t → M.PairMember I x y e)
    (hJ : M.MemberSubset J n) (hS : MaskRange_d Z J s S)
    (hST : M.MemberSubset S T)
    (inv : ∀ x y, M.PairMember I x y e → (M.mem x S ↔ M.mem y S)) :
    MaskRange_d Z J t S := by
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,hxy⟩ := he.2 y (hST y hy)
    obtain ⟨i,hi,hix⟩ := (hS x).mp ((inv x y hxy).mpr hy)
    obtain ⟨v,_,hiv⟩ := ht.2.2 i (hJ i hi)
    have eq := he.1.1.1.2 x v y (align i x v hix hiv) hxy
    exact ⟨i,hi,eq ▸ hiv⟩
  · rintro ⟨i,hi,hiy⟩
    obtain ⟨x,_,hix⟩ := hs.2.2 i (hJ i hi)
    exact (inv x y (align i x y hix hiy)).mp ((hS x).mpr ⟨i,hi,hix⟩)

theorem mask_ob {ω P n J : M.Domain} (hw : M.IsOmega ω) (hn : M.mem n ω)
    (hJ : M.MemberSubset J n) : Ob_d P J := by
  apply ob_finite_set Z hw (ZF.finite_subset_l I Z ⟨n,hn,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ hJ)
  intro i hi
  exact ob_ordinal_l Z P (((hw.isOrdinal (ZF.modelsKP Z)).mem hn).mem (hJ i hi))

theorem input_rep_exists {ω A U S P : M.Domain} (hw : M.IsOmega ω)
    (hU : M.MemberSubset U A) (hS : FinitePart_d Z ω A U S) :
    ∃ flag, Ob_d P flag ∧ InputRepresented_d A flag S U := by
  rcases hS.2.2 with eq | comp
  · obtain ⟨zero,hzero,_⟩ := hw.1.1
    exact ⟨zero,ob_ordinal_l Z P (Structure.IsOrdinal.of_no_members hzero),Or.inl ⟨hzero,eq.symm⟩⟩
  · obtain ⟨one,hone,honeω⟩ := hw.exists_ordinalOne_mem
    obtain ⟨zero,hzero,hsucc⟩ := hone
    refine ⟨one,ob_ordinal_l Z P ((hw.isOrdinal (ZF.modelsKP Z)).mem honeω),
      Or.inr ⟨⟨zero,hsucc.predecessor_mem,hsucc.predecessor_mem⟩,?_⟩⟩
    intro x
    constructor
    · intro hx
      exact ⟨hU x hx,fun hxS => ((comp x).mp hxS).2 hx⟩
    · rintro ⟨hx,hxS⟩
      exact Classical.byContradiction (fun hxU => hxS ((comp x).mpr ⟨hx,hxU⟩))

theorem input_rep_unique {A flag S U V : M.Domain}
    (hU : InputRepresented_d A flag S U) (hV : InputRepresented_d A flag S V) : U=V := by
  rcases hU with ⟨he,eq⟩ | ⟨hn,hU⟩ <;> rcases hV with ⟨he',eq'⟩ | ⟨hn',hV⟩
  · exact eq.trans eq'.symm
  · obtain ⟨v,hv,_⟩ := hn'
    exact (he v hv).elim
  · obtain ⟨v,hv,_⟩ := hn
    exact (he' v hv).elim
  · exact Z.1.eq_of_same_members U V (fun x => (hU x).trans (hV x).symm)

/-- An actual finite partial elementary permutation fixing the input finite
part setwise fixes every iterate's finite part setwise. The defining OD
predicate reads the input and output masks on a finite tuple and the same
internal iterate index. -/
theorem pe_preserves_finite_part {ω A P X f U S R T e V W : M.Domain}
    (hw : M.IsOmega ω) (ha : Amorphous_d Z ω A) (hAo : Ob_d P A) (hfo : Ob_d P f)
    (hX : M.IsPowerSetOf X A) (hf : M.IsSetFunctionFromTo I f X X)
    (hU : M.mem U X) (hS : FinitePart_d Z ω A U S)
    (hR : OrbitRange_d Z ω X f U R) (hV : M.mem V R) (hW : FinitePart_d Z ω A V W)
    (hT : Finite_d I ω T) (hTA : M.MemberSubset T A)
    (hST : M.MemberSubset S T) (hWT : M.MemberSubset W T)
    (he : PE_d Z ω P e T T)
    (invS : ∀ x y, M.PairMember I x y e → (M.mem x S ↔ M.mem y S)) :
    ∀ x y, M.PairMember I x y e → (M.mem x W ↔ M.mem y W) := by
  obtain ⟨n,s,hn,hs⟩ := finite_enum Z hw hT
  obtain ⟨t,ht,htread⟩ := ZF.exists_compositionFunction Z I hs.1.1 he.1.1.1
  have align : ∀ i x y, M.PairMember I i x s → M.PairMember I i y t → M.PairMember I x y e := by
    intro i x y hix hiy
    obtain ⟨_,x',hix',hxy⟩ := (htread i y).mp hiy
    exact hs.1.1.1.2 i x' x hix' hix ▸ hxy
  have stype := he.2 n hn s t hs.1.1 ht align
  obtain ⟨J,hJ,hJS⟩ := mask_exists Z hs hST
  obtain ⟨K,hK,hKW⟩ := mask_exists Z hs hWT
  obtain ⟨flag,hflago,hflag⟩ := input_rep_exists Z (P := P) hw ((hX U).mp hU) hS
  obtain ⟨g,hg,hr⟩ := hR
  obtain ⟨m,hmV⟩ := (hr V).mp hV
  have hmo := ob_ordinal_l Z P ((hw.isOrdinal (ZF.modelsKP Z)).mem (hg.1.input_mem_of_pairMember hmV))
  have hωo := ob_ordinal_l Z P (hw.isOrdinal (ZF.modelsKP Z))
  have hXo := powerset_ob Z hAo hX
  have hJo : Ob_d P J := mask_ob Z hw hn hJ
  have hKo : Ob_d P K := mask_ob Z hw hn hK
  obtain ⟨Y,hY⟩ := ZF.exists_functionSpace Z I n A
  have hYo := ob_function_space Z (ob_ordinal_l Z P ((hw.isOrdinal (ZF.modelsKP Z)).mem hn)) hAo hY
  have hsA : M.IsSetFunctionFromTo I s n A :=
    ⟨hs.1.1.1,hs.1.1.2.1,fun i hi => (hs.1.1.2.2 i hi).imp fun x hx => ⟨hTA x hx.1,hx.2⟩⟩
  have htA : M.IsSetFunctionFromTo I t n A :=
    ⟨ht.1,ht.2.1,fun i hi => (ht.2.2 i hi).imp fun x hx => ⟨hTA x hx.1,hx.2⟩⟩
  let φ : UnarySchema 8 := {code := closedₛ orbitassertion_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ := (((((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A).push X).push f).push m).push J).push K).push flag
  have sat r : φ.denote ρ r ↔ OrbitAssertion_d Z ω A X f m J K flag r := readₛ orbitassertion_sat_l Z Z.1 ..
  have tr := type_transfer Z stype hYo ((hY s).mpr hsA) ((hY t).mpr htA) φ ρ
    (Fin.cases hflago (Fin.cases hKo (Fin.cases hJo (Fin.cases hmo (Fin.cases hfo (Fin.cases hXo (Fin.cases hAo (fun _ => hωo))))))))
  have hassert : OrbitAssertion_d Z ω A X f m J K flag s := ⟨S,U,V,W,g,hJS,hflag,hU,hg,hmV,hKW,hW⟩
  obtain ⟨S',U',V',W',g',hJS',hflag',hU',hg',hmV',hKW',hW'⟩ :=
    (sat t).mp (tr.mp ((sat s).mpr hassert))
  have sEq := mask_unique Z (mask_transport_invariant Z hs.1.1 ht he.1 align hJ hJS hST invS) hJS'
  subst S'
  have uEq := input_rep_unique Z hflag hflag'
  subst U'
  have gEq := orbit_unique Z hw hf hg hg'
  subst g'
  have vEq := hg.1.1.2 m V V' hmV hmV'
  subst V'
  have wEq := finitePart_unique Z hw ha ((hX V).mp (hg.1.output_mem_of_pairMember hmV)) hW hW' 
  subst W'
  exact mask_transport Z hs.1.1 ht he.1 align hK hKW hKW'

/-- A label assignment on the enlarged closed set T may be restricted to
the actual closure of the input S. The fixed finite label carrier is
unchanged. -/
theorem restrict_orbit_labels {ω A R C T B q : M.Domain}
    (hCT : M.MemberSubset C T) (hq : M.IsSetFunctionFromTo I q T B)
    (inv : ∀ V, M.mem V R → ∀ W, FinitePart_d Z ω A V W →
      ∀ x y b, M.PairMember I x b q → M.PairMember I y b q → (M.mem x W ↔ M.mem y W)) :
    ∃ r, M.IsSetFunctionFromTo I r C B ∧
      ∀ V, M.mem V R → ∀ W, FinitePart_d Z ω A V W →
        ∀ x y b, M.PairMember I x b r → M.PairMember I y b r → (M.mem x W ↔ M.mem y W) := by
  obtainₛ r,hr,reads := ⟪x ∈ C ↦ b ∈ B | ⟨x,b⟩[_]∈q⟫ using I
  case total => exact fun x hx => (hq.2.2 x (hCT x hx)).imp fun b hb => hb.2
  exact ⟨r,hr,fun V hV W hW x y b hx hy => inv V hV W hW x y b
    ((reads x b).mp hx).2 ((reads y b).mp hy).2⟩

/-- This is the endpoint consumed by the component-type proof.
Its witness carrier T can include a fixed maximal base D as in the paper. -/
theorem surjective_injective_from_enlarged_orbit_labels {ω A P X f B : M.Domain}
    (hw : M.IsOmega ω) (ha : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hfo : Ob_d P f) (hX : M.IsPowerSetOf X A)
    (hf : M.IsSetFunctionFromTo I f X X) (onto : M.IsSetSurjectiveOnto I f X X)
    (hB : Finite_d I ω B)
    (labels : ∀ U R S C, M.mem U X → OrbitRange_d Z ω X f U R →
      FinitePart_d Z ω A U S → Closure_d Z ω A P S C →
      ∃ T q, M.MemberSubset C T ∧ M.IsSetFunctionFromTo I q T B ∧
        ∀ V, M.mem V R → ∀ W, FinitePart_d Z ω A V W →
          ∀ x y b, M.PairMember I x b q → M.PairMember I y b q → (M.mem x W ↔ M.mem y W)) :
    M.IsSetInjective I f := by
  apply surjective_injective_from_orbit_labels Z hw ha hAo hfo hX hf onto hB
  intro U R S C hU hR hS hC
  obtain ⟨T,q,hCT,hq,inv⟩ := labels U R S C hU hR hS hC
  exact restrict_orbit_labels Z hCT hq inv

end HuMaoShen

#print axioms HuMaoShen.pe_preserves_finite_part

#print axioms HuMaoShen.surjective_injective_from_enlarged_orbit_labels
