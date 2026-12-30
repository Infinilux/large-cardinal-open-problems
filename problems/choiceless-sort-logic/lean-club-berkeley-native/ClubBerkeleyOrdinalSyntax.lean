import ClubBerkeleyOrdinalDiagram
import SortLogicActualSatisfaction
import SortLogicSmallSyntax

/-! Translate the ordinal-defining abbreviations of the reverse
club-Berkeley argument to actual normalized ordinary infinitary source
syntax. No new-sort quantifier or WF quantifier is required. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

section Codes
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate SL_two_tuple_d / sl_two_tuple_m (zero one f x y) in M using J :=
  ⟪Formula.satisfies_isRelation_iff(f) ∧ ∀ i z,
    Formula.satisfies_orderedPairMem_iff(i,z,f) ↔
      (Formula.satisfies_extensionalEq_iff_eq(i,zero) ∧ Formula.satisfies_extensionalEq_iff_eq(z,x)) ∨
      (Formula.satisfies_extensionalEq_iff_eq(i,one) ∧ Formula.satisfies_extensionalEq_iff_eq(z,y))⟫
set_predicate SL_neg_eq_d / sl_neg_eq_m (te tn v α q) in M using J :=
  ⟪∃ e, RankedRelationalTruth.BinTag_d(te,e,v,α) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(q,tn,e)⟫
set_predicate SL_ord_chi_d / sl_ord_chi_m (zero one te tr tn tc tx v d β root) in M using J :=
  ⟪∃ args rel A big B both ex,
    SL_two_tuple_d(zero,one,args,v,β) ∧ RankedRelationalTruth.BinTag_d(tr,rel,d,args) ∧
    (∀ q, q∈A ↔ ∃ α∈β, SL_neg_eq_d(te,tn,v,α,q)) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(big,tc,A) ∧
    (∀ q, q∈B ↔ Formula.satisfies_extensionalEq_iff_eq(q,rel) ∨ Formula.satisfies_extensionalEq_iff_eq(q,big)) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(both,tc,B) ∧
    RankedRelationalTruth.BinTag_d(tx,ex,v,both) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(root,tn,ex)⟫
end Codes

theoremₛ sl_two_tuple_exists_l (zero one x y : M.Domain) : ∃ f, SL_two_tuple_d I zero one f x y := by
  obtain_dep ⟨a,ha⟩ := I.total zero x
  obtain_dep ⟨b,hb⟩ := I.total one y
  obtainₛ f,hf := ⟪{a,b}⟫
  refine ⟨f,?_,?_⟩
  · intro p hp
    rcases (hf p).mp hp with he|he
    · exact ⟨zero,x,he.symm ▸ ha⟩
    · exact ⟨one,y,he.symm ▸ hb⟩
  · intro i z
    constructor
    · rintro ⟨p,hp,hpf⟩
      rcases (hf p).mp hpf with he|he
      · exact Or.inl (I.injective hp (he.symm ▸ ha))
      · exact Or.inr (I.injective hp (he.symm ▸ hb))
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨a,ha,(hf a).mpr (Or.inl rfl)⟩
      · exact ⟨b,hb,(hf b).mpr (Or.inr rfl)⟩

theoremₛ sl_two_tuple_unique_l {zero one f f' x y}
    (h : SL_two_tuple_d I zero one f x y) (h' : SL_two_tuple_d I zero one f' x y) : f=f' :=
  h.1.eq_of_pairMember_iff Z.1 h'.1 fun i z => (h.2 i z).trans (h'.2 i z).symm

theoremₛ sl_two_tuple_function_l {zero one x y f two A}
    (ne : zero≠one) (hMem : ∀ i, M.mem i two ↔ i=zero ∨ i=one)
    (h : SL_two_tuple_d I zero one f x y) (hx : M.mem x A) (hy : M.mem y A) :
    M.IsSetFunctionFromTo I f two A := by
  refine ⟨⟨h.1,?_⟩,?_,?_⟩
  · intro i z w hz hw
    rcases (h.2 i z).mp hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases (h.2 _ w).mp hw with ⟨e,e'⟩|⟨e,e'⟩
    · exact e'.symm
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · exact e'.symm
  · intro i
    exact (hMem i).trans ⟨fun hmem => hmem.elim (fun e => ⟨x,(h.2 i x).mpr (Or.inl ⟨e,rfl⟩)⟩)
      (fun e => ⟨y,(h.2 i y).mpr (Or.inr ⟨e,rfl⟩)⟩),fun ⟨z,hz⟩ => ((h.2 i z).mp hz).elim
      (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
  · intro i hi
    rcases (hMem i).mp hi with rfl|rfl
    · exact ⟨x,hx,(h.2 _ x).mpr (Or.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨y,hy,(h.2 _ y).mpr (Or.inr ⟨rfl,rfl⟩)⟩

/-- Normalized negated equality codes have exactly one named ordinal.
In particular α ↦ ¬(v=c_α) is injective without choice. -/
theoremₛ sl_neg_eq_injective_l {te tn v α β q}
    (h : SL_neg_eq_d I te tn v α q) (h' : SL_neg_eq_d I te tn v β q) : α=β := by
  obtain ⟨e,he,hq⟩ := h
  obtain ⟨e',he',hq'⟩ := h'
  have eq := (I.injective hq hq').2
  subst e'
  exact (RankedRelationalTruth.tagged_injective I he he').2.2

theoremₛ sl_neg_eq_unique_l {te tn v α q q'}
    (h : SL_neg_eq_d I te tn v α q) (h' : SL_neg_eq_d I te tn v α q') : q=q' := by
  obtain ⟨e,⟨p,hp,he⟩,hq⟩ := h
  obtain ⟨e',⟨p',hp',he'⟩,hq'⟩ := h'
  have eq := I.unique hp hp'
  subst p'
  have eq' := I.unique he he'
  subst e'
  exact I.unique hq hq'

theoremₛ sl_neg_eq_exists_l {δ W te tn v α}
    (lim : M.IsLimitOrdinal δ) (hW : V_d I δ W)
    (hte : M.mem te W) (htn : M.mem tn W) (hv : M.mem v W) (hα : M.mem α W) :
    ∃ q, M.mem q W ∧ SL_neg_eq_d I te tn v α q := by
  obtain_dep ⟨p,hp⟩ := I.total v α
  obtain_dep ⟨e,he⟩ := I.total te p
  obtain_dep ⟨q,hq⟩ := I.total tn e
  have pW := ZF.v_kpair_mem_l Z lim hW hv hα hp
  have eW := ZF.v_kpair_mem_l Z lim hW hte pW he
  exact ⟨q,ZF.v_kpair_mem_l Z lim hW htn eW hq,e,⟨p,hp,he⟩,hq⟩

/-- All infinitarily many negated equality constituents comprise one
actual set; the explicit injection into β certifies its size is <μ. -/
theoremₛ sl_neg_eq_family_l {δ W te tn v β}
    (lim : M.IsLimitOrdinal δ) (hW : V_d I δ W)
    (hte : M.mem te W) (htn : M.mem tn W) (hv : M.mem v W) (hβ : M.mem β W) :
    ∃ A h, (∀ q, M.mem q A ↔ ∃ α, M.mem α β ∧ SL_neg_eq_d I te tn v α q) ∧
      M.IsSetInjectionFromTo I h A β := by
  obtainₛ A,hA := ⟪q∈W | ∃ α∈β, SL_neg_eq_d(te,tn,v,α,q)⟫ using I
  have read q : M.mem q A ↔ ∃ α, M.mem α β ∧ SL_neg_eq_d I te tn v α q := by
    constructor
    · intro h; exact ((hA q).mp h).2
    · rintro ⟨α,hα,he⟩
      obtain_dep ⟨q',hq',he'⟩ := sl_neg_eq_exists_l Z lim hW hte htn hv (v_transitive_l I hW β hβ α hα)
      exact (hA q).mpr ⟨(sl_neg_eq_unique_l Z he he').symm ▸ hq',α,hα,he⟩
  obtainₛ (point) h,hf,he := ⟪q∈A ↦ α∈β | SL_neg_eq_d(te,tn,v,α,q)⟫ using I
  case value =>
    intro q hq
    obtain_dep ⟨α,hα,hcode⟩ := (read q).mp hq
    exact ⟨α,hα,hcode,fun α' h' => sl_neg_eq_injective_l Z hcode h'⟩
  exact ⟨A,h,read,⟨hf,fun q q' α hq hq' => sl_neg_eq_unique_l Z ((he q α).mp hq).2 ((he q' α).mp hq').2⟩⟩

/-- The complete sentence is literally a negated existential of a
conjunction of membership and the large conjunction of negated
equalities. The only large conjunction has an explicit β-injection. -/
theoremₛ sl_ord_chi_exists_l {δ W zero one te tr tn tc tx v d β}
    (lim : M.IsLimitOrdinal δ) (hW : V_d I δ W)
    (hte : M.mem te W) (htn : M.mem tn W) (hv : M.mem v W) (hβ : M.mem β W) :
    ∃ root A h, SL_ord_chi_d I zero one te tr tn tc tx v d β root ∧
      (∀ q, M.mem q A ↔ ∃ α, M.mem α β ∧ SL_neg_eq_d I te tn v α q) ∧
      M.IsSetInjectionFromTo I h A β := by
  obtain_dep ⟨args,hargs⟩ := sl_two_tuple_exists_l Z zero one v β
  obtain_dep ⟨p,hp⟩ := I.total d args
  obtain_dep ⟨rel,hrel⟩ := I.total tr p
  obtain_dep ⟨A,h,read,hinj⟩ := sl_neg_eq_family_l Z lim hW hte htn hv hβ
  obtain_dep ⟨big,hbig⟩ := I.total tc A
  obtainₛ B,hB := ⟪{rel,big}⟫
  obtain_dep ⟨both,hboth⟩ := I.total tc B
  obtain_dep ⟨p',hp'⟩ := I.total v both
  obtain_dep ⟨ex,hex⟩ := I.total tx p'
  obtain_dep ⟨root,hr⟩ := I.total tn ex
  exact ⟨root,A,h,⟨args,rel,A,big,B,both,ex,hargs,⟨p,hp,hrel⟩,read,hbig,hB,hboth,⟨p',hp',hex⟩,hr⟩,read,hinj⟩

/-- The source translation is unique, including the entire set of
constituents. This permits actual Replacement of a theory's codes. -/
theoremₛ sl_ord_chi_unique_l {zero one te tr tn tc tx v d β root root'}
    (h : SL_ord_chi_d I zero one te tr tn tc tx v d β root)
    (h' : SL_ord_chi_d I zero one te tr tn tc tx v d β root') : root=root' := by
  obtain ⟨args,rel,A,big,B,both,ex,ha,⟨p,hp,hr⟩,hA,hbig,hB,hboth,⟨q,hq,hx⟩,hroot⟩ := h
  obtain ⟨args',rel',A',big',B',both',ex',ha',⟨p',hp',hr'⟩,hA',hbig',hB',hboth',⟨q',hq',hx'⟩,hroot'⟩ := h'
  obtain rfl := sl_two_tuple_unique_l Z ha ha'
  obtain rfl := I.unique hp hp'
  obtain rfl := I.unique hr hr'
  obtain rfl := Z.1.eq_of_same_members A A' (fun x => (hA x).trans (hA' x).symm)
  obtain rfl := I.unique hbig hbig'
  obtain rfl := Z.1.eq_of_same_members B B' (fun x => (hB x).trans (hB' x).symm)
  obtain rfl := I.unique hboth hboth'
  obtain rfl := I.unique hq hq'
  obtain rfl := I.unique hx hx'
  exact I.unique hroot hroot'

#print axioms sl_ord_chi_exists_l
#print axioms sl_ord_chi_unique_l

/-- Any actual source atom carries one of its three atom tags; this
excludes accidentally interpreting a Boolean node as an atom. -/
theoremₛ sl_atom_outer_tag_l {te tr tv J R p a tag w}
    (code : KPair_d M p tag w) (h : SL_atom_d I te tr tv J R p a) :
    tag=te ∨ tag=tr ∨ tag=tv := by
  rcases h with ⟨x,y,z,⟨u,_,hp⟩,_,_⟩|⟨s,f,t,⟨u,_,hp⟩,_,_⟩|⟨s,f,t,A,⟨u,_,hp⟩,_,_,_⟩
  · exact Or.inl (kpair_injective_l M code hp).1
  · exact Or.inr (Or.inl (kpair_injective_l M code hp).1)
  · exact Or.inr (Or.inr (kpair_injective_l M code hp).1)

/-- Exact truth recursion restricted to an ordinary outer tag, derived
from the actual parsed tables. The sort semantic leaf clause is absent
on these ordinary nodes, at every finite sort level. -/
theoremₛ sl_outer_ordinary_eval_l {te tr tv tn tc tx tw ts J R N As Q
    At T Neg Con Ex WF VMap WMap SortVar SortChild SortNodes p a tag w}
    (parse : SL_parse_tables_d tn tc tx tw ts N Neg Con Ex WF VMap WMap SortVar SortChild SortNodes)
    (hAt : ∀ p a, M.mem p N → M.mem a As → ¬M.mem p SortNodes →
      (Rd_entry_d p a At ↔ SL_atom_d I te tr tv J R p a))
    (truth : RankedWFTruth.Truth_d I N At As T Neg Con Ex WF Q)
    (hp : M.mem p N) (ha : M.mem a As) (code : KPair_d M p tag w)
    (noSort : tag≠ts) (noWF : tag≠tw) :
    Rd_entry_d p a T ↔ SL_atom_d I te tr tv J R p a ∨
      (tag=tn ∧ ¬ Rd_entry_d w a T) ∨
      (tag=tc ∧ ∀ q, M.mem q w → Rd_entry_d q a T) ∨
      (tag=tx ∧ ∃ v q, KPair_d M w v q ∧ ∃ b, M.mem b As ∧
        RankedWFTruth.Access_d I Q p a b ∧ Rd_entry_d q b T) := by
  obtain ⟨rN,rC,rE,rW,rV,rWM,rSV,rSC,rSort⟩ := parse
  have noS : ¬M.mem p SortNodes := by
    intro hs
    obtain ⟨_,v,q,u,hu,_⟩ := (rSort p).mp hs
    exact noSort (kpair_injective_l M code hu).1
  change M.PairMember I p a T ↔ _
  rw [truth p hp a ha]
  constructor
  · rintro (h|⟨q,hq,hs⟩|⟨A,hA,hs⟩|⟨q,hq,hs⟩|⟨q,hq,hs⟩)
    · exact Or.inl ((hAt p a hp ha noS).mp h)
    · obtain ⟨e₁,e₂⟩ := kpair_injective_l M code ((rN p q).mp hq).2
      exact Or.inr (Or.inl ⟨e₁,e₂.symm ▸ hs⟩)
    · obtain ⟨e₁,e₂⟩ := kpair_injective_l M code ((rC p A).mp hA).2
      exact Or.inr (Or.inr (Or.inl ⟨e₁,e₂.symm ▸ hs⟩))
    · obtain ⟨_,v,u,hu,hv⟩ := (rE p q).mp hq
      obtain ⟨e₁,e₂⟩ := kpair_injective_l M code hu
      exact Or.inr (Or.inr (Or.inr ⟨e₁,v,q,e₂.symm ▸ hv,hs⟩))
    · obtain ⟨_,v,u,hu,hv⟩ := (rW p q).mp hq
      exact (noWF (kpair_injective_l M code hu).1).elim
  · rintro (h|⟨e,hs⟩|⟨e,hs⟩|⟨e,v,q,hq,hs⟩)
    · exact Or.inl ((hAt p a hp ha noS).mpr h)
    · exact Or.inr (Or.inl ⟨w,(rN p w).mpr ⟨hp,e ▸ code⟩,hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨w,(rC p w).mpr ⟨hp,e ▸ code⟩,hs⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q,(rE p q).mpr ⟨hp,v,w,e ▸ code,hq⟩,hs⟩)))

/-- The four ordinary constructors needed for the ordinal sentence have
exact Tarski truth, not merely one-way soundness. -/
theoremₛ sl_ordinal_constructor_read_l {te tr tv tn tc tx tw ts J R N As Q
    At T Neg Con Ex WF VMap WMap SortVar SortChild SortNodes}
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts])
    (parse : SL_parse_tables_d tn tc tx tw ts N Neg Con Ex WF VMap WMap SortVar SortChild SortNodes)
    (hAt : ∀ p a, M.mem p N → M.mem a As → ¬M.mem p SortNodes →
      (Rd_entry_d p a At ↔ SL_atom_d I te tr tv J R p a))
    (truth : RankedWFTruth.Truth_d I N At As T Neg Con Ex WF Q) :
    (∀ p a w t, M.mem p N → M.mem a As → KPair_d M p t w → (t=te ∨ t=tr ∨ t=tv) →
      (Rd_entry_d p a T ↔ SL_atom_d I te tr tv J R p a)) ∧
    (∀ p a q, M.mem p N → M.mem a As → KPair_d M p tn q →
      (Rd_entry_d p a T ↔ ¬ Rd_entry_d q a T)) ∧
    (∀ p a A, M.mem p N → M.mem a As → KPair_d M p tc A →
      (Rd_entry_d p a T ↔ ∀ q, M.mem q A → Rd_entry_d q a T)) ∧
    (∀ p a v q, M.mem p N → M.mem a As → RankedRelationalTruth.BinTag_d I tx p v q →
      (Rd_entry_d p a T ↔ ∃ b, M.mem b As ∧ RankedWFTruth.Access_d I Q p a b ∧ Rd_entry_d q b T)) := by
  have ntetr : te≠tr := fun h => (by decide : (0:Nat)≠1) (tags.eq_of_getElem_eq (i:=0) (j:=1) (by simp) (by simp) h)
  have ntetv : te≠tv := fun h => (by decide : (0:Nat)≠2) (tags.eq_of_getElem_eq (i:=0) (j:=2) (by simp) (by simp) h)
  have ntetn : te≠tn := fun h => (by decide : (0:Nat)≠3) (tags.eq_of_getElem_eq (i:=0) (j:=3) (by simp) (by simp) h)
  have ntetc : te≠tc := fun h => (by decide : (0:Nat)≠4) (tags.eq_of_getElem_eq (i:=0) (j:=4) (by simp) (by simp) h)
  have ntetx : te≠tx := fun h => (by decide : (0:Nat)≠5) (tags.eq_of_getElem_eq (i:=0) (j:=5) (by simp) (by simp) h)
  have ntetw : te≠tw := fun h => (by decide : (0:Nat)≠6) (tags.eq_of_getElem_eq (i:=0) (j:=6) (by simp) (by simp) h)
  have ntets : te≠ts := fun h => (by decide : (0:Nat)≠7) (tags.eq_of_getElem_eq (i:=0) (j:=7) (by simp) (by simp) h)
  have ntrte : tr≠te := fun h => (by decide : (1:Nat)≠0) (tags.eq_of_getElem_eq (i:=1) (j:=0) (by simp) (by simp) h)
  have ntrtv : tr≠tv := fun h => (by decide : (1:Nat)≠2) (tags.eq_of_getElem_eq (i:=1) (j:=2) (by simp) (by simp) h)
  have ntrtn : tr≠tn := fun h => (by decide : (1:Nat)≠3) (tags.eq_of_getElem_eq (i:=1) (j:=3) (by simp) (by simp) h)
  have ntrtc : tr≠tc := fun h => (by decide : (1:Nat)≠4) (tags.eq_of_getElem_eq (i:=1) (j:=4) (by simp) (by simp) h)
  have ntrtx : tr≠tx := fun h => (by decide : (1:Nat)≠5) (tags.eq_of_getElem_eq (i:=1) (j:=5) (by simp) (by simp) h)
  have ntrtw : tr≠tw := fun h => (by decide : (1:Nat)≠6) (tags.eq_of_getElem_eq (i:=1) (j:=6) (by simp) (by simp) h)
  have ntrts : tr≠ts := fun h => (by decide : (1:Nat)≠7) (tags.eq_of_getElem_eq (i:=1) (j:=7) (by simp) (by simp) h)
  have ntvte : tv≠te := fun h => (by decide : (2:Nat)≠0) (tags.eq_of_getElem_eq (i:=2) (j:=0) (by simp) (by simp) h)
  have ntvtr : tv≠tr := fun h => (by decide : (2:Nat)≠1) (tags.eq_of_getElem_eq (i:=2) (j:=1) (by simp) (by simp) h)
  have ntvtn : tv≠tn := fun h => (by decide : (2:Nat)≠3) (tags.eq_of_getElem_eq (i:=2) (j:=3) (by simp) (by simp) h)
  have ntvtc : tv≠tc := fun h => (by decide : (2:Nat)≠4) (tags.eq_of_getElem_eq (i:=2) (j:=4) (by simp) (by simp) h)
  have ntvtx : tv≠tx := fun h => (by decide : (2:Nat)≠5) (tags.eq_of_getElem_eq (i:=2) (j:=5) (by simp) (by simp) h)
  have ntvtw : tv≠tw := fun h => (by decide : (2:Nat)≠6) (tags.eq_of_getElem_eq (i:=2) (j:=6) (by simp) (by simp) h)
  have ntvts : tv≠ts := fun h => (by decide : (2:Nat)≠7) (tags.eq_of_getElem_eq (i:=2) (j:=7) (by simp) (by simp) h)
  have ntnte : tn≠te := fun h => (by decide : (3:Nat)≠0) (tags.eq_of_getElem_eq (i:=3) (j:=0) (by simp) (by simp) h)
  have ntntr : tn≠tr := fun h => (by decide : (3:Nat)≠1) (tags.eq_of_getElem_eq (i:=3) (j:=1) (by simp) (by simp) h)
  have ntntv : tn≠tv := fun h => (by decide : (3:Nat)≠2) (tags.eq_of_getElem_eq (i:=3) (j:=2) (by simp) (by simp) h)
  have ntntc : tn≠tc := fun h => (by decide : (3:Nat)≠4) (tags.eq_of_getElem_eq (i:=3) (j:=4) (by simp) (by simp) h)
  have ntntx : tn≠tx := fun h => (by decide : (3:Nat)≠5) (tags.eq_of_getElem_eq (i:=3) (j:=5) (by simp) (by simp) h)
  have ntntw : tn≠tw := fun h => (by decide : (3:Nat)≠6) (tags.eq_of_getElem_eq (i:=3) (j:=6) (by simp) (by simp) h)
  have ntnts : tn≠ts := fun h => (by decide : (3:Nat)≠7) (tags.eq_of_getElem_eq (i:=3) (j:=7) (by simp) (by simp) h)
  have ntcte : tc≠te := fun h => (by decide : (4:Nat)≠0) (tags.eq_of_getElem_eq (i:=4) (j:=0) (by simp) (by simp) h)
  have ntctr : tc≠tr := fun h => (by decide : (4:Nat)≠1) (tags.eq_of_getElem_eq (i:=4) (j:=1) (by simp) (by simp) h)
  have ntctv : tc≠tv := fun h => (by decide : (4:Nat)≠2) (tags.eq_of_getElem_eq (i:=4) (j:=2) (by simp) (by simp) h)
  have ntctn : tc≠tn := fun h => (by decide : (4:Nat)≠3) (tags.eq_of_getElem_eq (i:=4) (j:=3) (by simp) (by simp) h)
  have ntctx : tc≠tx := fun h => (by decide : (4:Nat)≠5) (tags.eq_of_getElem_eq (i:=4) (j:=5) (by simp) (by simp) h)
  have ntctw : tc≠tw := fun h => (by decide : (4:Nat)≠6) (tags.eq_of_getElem_eq (i:=4) (j:=6) (by simp) (by simp) h)
  have ntcts : tc≠ts := fun h => (by decide : (4:Nat)≠7) (tags.eq_of_getElem_eq (i:=4) (j:=7) (by simp) (by simp) h)
  have ntxte : tx≠te := fun h => (by decide : (5:Nat)≠0) (tags.eq_of_getElem_eq (i:=5) (j:=0) (by simp) (by simp) h)
  have ntxtr : tx≠tr := fun h => (by decide : (5:Nat)≠1) (tags.eq_of_getElem_eq (i:=5) (j:=1) (by simp) (by simp) h)
  have ntxtv : tx≠tv := fun h => (by decide : (5:Nat)≠2) (tags.eq_of_getElem_eq (i:=5) (j:=2) (by simp) (by simp) h)
  have ntxtn : tx≠tn := fun h => (by decide : (5:Nat)≠3) (tags.eq_of_getElem_eq (i:=5) (j:=3) (by simp) (by simp) h)
  have ntxtc : tx≠tc := fun h => (by decide : (5:Nat)≠4) (tags.eq_of_getElem_eq (i:=5) (j:=4) (by simp) (by simp) h)
  have ntxtw : tx≠tw := fun h => (by decide : (5:Nat)≠6) (tags.eq_of_getElem_eq (i:=5) (j:=6) (by simp) (by simp) h)
  have ntxts : tx≠ts := fun h => (by decide : (5:Nat)≠7) (tags.eq_of_getElem_eq (i:=5) (j:=7) (by simp) (by simp) h)
  refine ⟨?_,?_,?_,?_⟩
  · intro p a w t hp ha code tag
    rcases tag with rfl|rfl|rfl
    · rw [sl_outer_ordinary_eval_l Z parse hAt truth hp ha code ntets ntetw]
      simp only [ntetn,ntetc,ntetx,false_and,or_false]
    · rw [sl_outer_ordinary_eval_l Z parse hAt truth hp ha code ntrts ntrtw]
      simp only [ntrtn,ntrtc,ntrtx,false_and,or_false]
    · rw [sl_outer_ordinary_eval_l Z parse hAt truth hp ha code ntvts ntvtw]
      simp only [ntvtn,ntvtc,ntvtx,false_and,or_false]
  · intro p a q hp ha code
    rw [sl_outer_ordinary_eval_l Z parse hAt truth hp ha code ntnts ntntw]
    have na : ¬SL_atom_d I te tr tv J R p a := fun h =>
      (sl_atom_outer_tag_l Z code h).elim ntnte (fun h => h.elim ntntr ntntv)
    simp only [na,true_and,ntntc,ntntx,false_and,or_false,false_or]
  · intro p a A hp ha code
    rw [sl_outer_ordinary_eval_l Z parse hAt truth hp ha code ntcts ntctw]
    have na : ¬SL_atom_d I te tr tv J R p a := fun h =>
      (sl_atom_outer_tag_l Z code h).elim ntcte (fun h => h.elim ntctr ntctv)
    simp only [na,ntctn,ntctx,false_and,or_false,false_or,true_and]
  · intro p a v q hp ha code
    obtain ⟨w,hw,outer⟩ := code
    rw [sl_outer_ordinary_eval_l Z parse hAt truth hp ha outer ntxts ntxtw]
    have na : ¬SL_atom_d I te tr tv J R p a := fun h =>
      (sl_atom_outer_tag_l Z outer h).elim ntxte (fun h => h.elim ntxtr ntxtv)
    simp only [na,ntxtn,ntxtc,false_and,true_and,false_or]
    constructor
    · rintro ⟨v',q',h,hs⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M h hw
      exact hs
    · intro hs
      exact ⟨v,q,hw,hs⟩


/-- Evaluate a two-argument source term list using genuine lookup. -/
theoremₛ sl_two_args_read_l {zero one v β z x args J a t}
    (hne : zero≠one) (hJ : M.IsSetFunction I J) (ha : M.IsSetFunction I a)
    (disj : ∀ v z w, M.PairMember I v z J → ¬M.PairMember I v w a)
    (hargs : SL_two_tuple_d I zero one args v β)
    (hz : SL_lookup_d I J a v z) (hx : SL_lookup_d I J a β x)
    (ht : SL_two_tuple_d I zero one t z x) : SL_read_args_d I J a args t := by
  refine ⟨⟨ht.1,?_⟩,?_⟩
  · intro i a b ha hb
    rcases (ht.2 i a).mp ha with ⟨e,rfl⟩|⟨e,rfl⟩ <;>
      rcases (ht.2 i b).mp hb with ⟨e',rfl⟩|⟨e',rfl⟩
    · rfl
    · exact (hne (e.symm.trans e')).elim
    · exact (hne (e'.symm.trans e)).elim
    · rfl
  · intro i y
    constructor
    · rintro h
      rcases (ht.2 i y).mp h with ⟨e,rfl⟩|⟨e,rfl⟩
      · exact ⟨v,(hargs.2 i v).mpr (Or.inl ⟨e,rfl⟩),hz⟩
      · exact ⟨β,(hargs.2 i β).mpr (Or.inr ⟨e,rfl⟩),hx⟩
    · rintro ⟨u,hu,hy⟩
      rcases (hargs.2 i u).mp hu with ⟨e,rfl⟩|⟨e,rfl⟩
      · exact (ht.2 i y).mpr (Or.inl ⟨e,sl_lookup_unique_l I hJ ha disj hy hz⟩)
      · exact (ht.2 i y).mpr (Or.inr ⟨e,sl_lookup_unique_l I hJ ha disj hy hx⟩)

/-- Actual parsed syntax for χβ satisfies exactly the ordinal clause
when the reduct is the transitive membership structure, the constant
interpretation is J, and the distinguished variable ranges over the
whole domain. Every bounded truth entry comes from the real table. -/
theoremₛ sl_ord_chi_table_read_l {zero one te tr tv tn tc tx tw ts v d β root D J R Vind Vrel
    Nodes As K rk Neg Con Ex WF Q Base SortNodes P VMap WMap SortVar SortChild At T a L X}
    (code : SL_ord_chi_d I zero one te tr tn tc tx v d β root)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (hX : M.TransitiveSet X) (hJ : M.IsSetFunctionFromTo I J L X) (hβL : M.mem β L)
    (predL : M.MemberSubset β L)
    (perm : ∀ z, SL_value_d I D Vind Vrel v z ↔ M.mem z X)
    (disj : ∀ u z w, Rd_entry_d u z J → ¬SL_value_d I D Vind Vrel u w)
    (relRead : ∀ t x y, M.mem x X → M.mem y X → SL_two_tuple_d I zero one t x y →
      (Rd_entry_d d t R ↔ M.mem x y))
    (syn : RankedWFTruth.Syntax_d I Nodes K rk Neg Con Ex WF)
    (parse : SL_parse_tables_d tn tc tx tw ts Nodes Neg Con Ex WF VMap WMap SortVar SortChild SortNodes)
    (tables : SL_compiled_tables_d Z te tr tv D J R Vind Vrel Nodes As P VMap WMap Q Base)
    (hAt : ∀ p a, M.mem p Nodes → M.mem a As → ¬M.mem p SortNodes →
      (Rd_entry_d p a At ↔ SL_atom_d I te tr tv J R p a))
    (truth : RankedWFTruth.Truth_d I Nodes At As T Neg Con Ex WF Q)
    (rootN : M.mem root Nodes) (ha : M.mem a As) :
    Rd_entry_d root a T ↔ CB_ord_clause_d I J β := by
  classical
  obtain ⟨args,rel,A,big,B,both,ex,hargs,hrel,hA,hbig,hB,hboth,hex,hroot⟩ := code
  obtain ⟨readAtom,readNeg,readCon,readEx⟩ := sl_ordinal_constructor_read_l Z tags parse hAt truth
  obtain ⟨rNeg,rCon,rEx,rWF,rV,rWM,rSV,rSC,rSort⟩ := parse
  have negChild p q (hp : M.mem p Nodes) (hc : KPair_d M p tn q) : M.mem q Nodes := by
    obtain_dep ⟨i,_,hpi⟩ := syn.1.2.2 p hp
    exact ((syn.2 p hp i hpi).1 q ((rNeg p q).mpr ⟨hp,hc⟩)).1
  have conChild p C q (hp : M.mem p Nodes) (hc : KPair_d M p tc C) (hq : M.mem q C) : M.mem q Nodes := by
    obtain_dep ⟨i,_,hpi⟩ := syn.1.2.2 p hp
    exact ((syn.2 p hp i hpi).2.1 C ((rCon p C).mpr ⟨hp,hc⟩) q hq).1
  have exN := negChild root ex rootN hroot
  have hex' : SL_b_code_d tx ex v both := by
    obtain ⟨w,h₁,h₂⟩ := hex
    exact ⟨w,h₂,h₁⟩
  have readBinary {tag p v q} (h : SL_b_code_d tag p v q) : RankedRelationalTruth.BinTag_d I tag p v q := by
    obtain ⟨w,h₁,h₂⟩ := h
    exact ⟨w,h₂,h₁⟩
  have bothN : M.mem both Nodes := by
    obtain_dep ⟨i,_,hpi⟩ := syn.1.2.2 ex exN
    exact ((syn.2 ex exN i hpi).2.2.1 both ((rEx ex both).mpr ⟨exN,v,hex'⟩)).1
  have relN := conChild both B rel bothN hboth ((hB rel).mpr (Or.inl rfl))
  have bigN := conChild both B big bothN hboth ((hB big).mpr (Or.inr rfl))
  have nte_tr : te≠tr := fun h => (by decide : (0:Nat)≠1) (tags.eq_of_getElem_eq (i:=0) (j:=1) (by simp) (by simp) h)
  have nte_tv : te≠tv := fun h => (by decide : (0:Nat)≠2) (tags.eq_of_getElem_eq (i:=0) (j:=2) (by simp) (by simp) h)
  have ntr_tv : tr≠tv := fun h => (by decide : (1:Nat)≠2) (tags.eq_of_getElem_eq (i:=1) (j:=2) (by simp) (by simp) h)
  have ntx_tw : tx≠tw := fun h => (by decide : (5:Nat)≠6) (tags.eq_of_getElem_eq (i:=5) (j:=6) (by simp) (by simp) h)
  have noWF : ∀ w, ¬Rd_entry_d ex w WMap := by
    intro w hw
    obtain ⟨_,q,hcode⟩ := (rWM ex w).mp hw
    exact ntx_tw (RankedRelationalTruth.tagged_injective I hex (readBinary hcode)).1
  have queries := tables.2.2.2.1
  have values := tables.2.1
  have valid := tables.2.2.1
  have Ventry : Rd_entry_d ex v VMap := (rV ex v).mpr ⟨exN,both,hex'⟩
  obtain_dep ⟨x,hx,gx⟩ := hJ.2.2 β hβL
  have access b (hb : M.mem b As) :
      RankedWFTruth.Access_d I Q ex a b ↔ SL_update_d I P a b v := by
    rw [sl_queries_ordinary_l Z queries noWF ha hb]
    constructor
    · rintro ⟨w,hw,cl⟩
      obtain ⟨_,q,hq⟩ := (rV ex w).mp hw
      have e := (RankedRelationalTruth.tagged_injective I hex (readBinary hq)).2.1
      exact e.symm ▸ cl
    · exact fun cl => ⟨v,Ventry,cl⟩
  have evalBoth b (hb : M.mem b As) z (hzX : M.mem z X) (hz : Rd_entry_d v z b) :
      Rd_entry_d both b T ↔ M.mem z x ∧ ∀ α, M.mem α β → ¬Rd_entry_d α z J := by
    have hbfn := ((valid b).mp hb).1
    have bd u y w (hJy : M.PairMember I u y J) (hbw : M.PairMember I u w b) : False := by
      have hp : Rd_entry_d u w P := by
        obtain_dep ⟨c,hc,hcb⟩ := hbw
        exact ⟨c,hc,((valid b).mp hb).2 c hcb⟩
      exact disj u y w hJy ((values u w).mp hp)
    obtain_dep ⟨t,ht⟩ := sl_two_tuple_exists_l Z zero one z x
    have rargs := sl_two_args_read_l Z hne hJ.1 hbfn bd hargs (Or.inr hz) (Or.inl gx) ht
    have hrel0 := hrel
    obtain ⟨w,_,outer⟩ := hrel0
    have relread := (readAtom rel b w tr relN hb outer (Or.inr (Or.inl rfl))).trans
      ((sl_relation_atom_l I Z ⟨nte_tr.symm,ntr_tv⟩ hrel rargs).trans (relRead t z x hzX hx ht))
    have eqRead α (hα : M.mem α β) e (hc : RankedRelationalTruth.BinTag_d I te e v α) (eN : M.mem e Nodes) :
        Rd_entry_d e b T ↔ Rd_entry_d α z J := by
      obtain_dep ⟨y,hy,gy⟩ := hJ.2.2 α (predL α hα)
      have hc0 := hc
      obtain ⟨w,_,outer⟩ := hc0
      have h := (readAtom e b w te eN hb outer (Or.inl rfl)).trans
        (sl_equality_atom_l I ⟨nte_tr,nte_tv⟩ hJ.1 hbfn bd hc (Or.inr hz) (Or.inl gy))
      exact h.trans ⟨fun e => e.symm ▸ gy,fun h => (hJ.1.2 α y z gy h).symm⟩
    have largeRead : Rd_entry_d big b T ↔ ∀ α, M.mem α β → ¬Rd_entry_d α z J := by
      rw [readCon big b A bigN hb hbig]
      constructor
      · intro all α hα hJα
        have exCode : ∃ q, SL_neg_eq_d I te tn v α q := by
          -- The actual negated equality code can be constructed without a rank bound.
          obtain_dep ⟨u,hu⟩ := I.total v α
          obtain_dep ⟨e,he⟩ := I.total te u
          obtain_dep ⟨q,hq⟩ := I.total tn e
          exact ⟨q,e,⟨u,hu,he⟩,hq⟩
        obtain_dep ⟨q,hcode⟩ := exCode
        have hq := (hA q).mpr ⟨α,hα,hcode⟩
        have qN := conChild big A q bigN hbig hq
        obtain ⟨e,he,hneg⟩ := hcode
        have eN := negChild q e qN hneg
        exact (readNeg q b e qN hb hneg).mp (all q hq) ((eqRead α hα e he eN).mpr hJα)
      · intro all q hq
        obtain ⟨α,hα,e,he,hneg⟩ := (hA q).mp hq
        have qN := conChild big A q bigN hbig hq
        have eN := negChild q e qN hneg
        exact (readNeg q b e qN hb hneg).mpr (fun hs => all α hα ((eqRead α hα e he eN).mp hs))
    rw [readCon both b B bothN hb hboth]
    exact ⟨fun all => ⟨relread.mp (all rel ((hB rel).mpr (Or.inl rfl))),
        largeRead.mp (all big ((hB big).mpr (Or.inr rfl)))⟩,
      fun ⟨hr,hlarge⟩ q hq => ((hB q).mp hq).elim (fun e => e.symm ▸ relread.mpr hr)
        (fun e => e.symm ▸ largeRead.mpr hlarge)⟩
  have exRead : Rd_entry_d ex a T ↔ ∃ z, M.mem z X ∧ M.mem z x ∧ ∀ α, M.mem α β → ¬Rd_entry_d α z J := by
    rw [readEx ex a v both exN ha hex]
    constructor
    · rintro ⟨b,hb,hacc,htrue⟩
      obtain ⟨_,_,z,hz,read⟩ := (access b hb).mp hacc
      have hbz := (read v z).mpr (Or.inl ⟨rfl,rfl⟩)
      have hzX := perm z |>.mp ((values v z).mp hz)
      exact ⟨z,hzX,(evalBoth b hb z hzX hbz).mp htrue⟩
    · rintro ⟨z,hzX,hz,hn⟩
      obtain_dep ⟨b,hb,upd,hbz⟩ := sl_quantifier_access I Z tables.1 valid ha ((values v z).mpr ((perm z).mpr hzX))
      exact ⟨b,hb,(access b hb).mpr upd,(evalBoth b hb z hzX hbz).mpr ⟨hz,hn⟩⟩
  rw [readNeg root a ex rootN ha hroot]
  constructor
  · intro no
    refine ⟨x,gx,?_⟩
    intro z hz
    apply Classical.byContradiction
    intro n
    exact no (exRead.mpr ⟨z,hX x hx z hz,hz,fun α hα h => n ⟨α,hα,h⟩⟩)
  · rintro ⟨x',gx',upper⟩ exTrue
    have eq := hJ.1.2 β x' x gx' gx
    obtain ⟨z,hzX,hz,hn⟩ := exRead.mp exTrue
    obtain ⟨α,hα,h⟩ := upper z (eq.symm ▸ hz)
    exact hn α hα h

#print axioms sl_ordinal_constructor_read_l
#print axioms sl_ord_chi_table_read_l

/-- The precise ordinal test is the actual source fixed-level
satisfaction predicate, in any compiled state for this sentence.
This uses the genuine level-truth existence and uniqueness theorems. -/
theoremₛ sl_ord_chi_state_read_l (k : Nat)
    {zero one te tr tv tn tc tx tw ts AllInd AllRel v d β root model D J R Vind Vrel
      s q a P As L X}
    (code : SL_ord_chi_d I zero one te tr tn tc tx v d β root)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (hX : M.TransitiveSet X) (hJ : M.IsSetFunctionFromTo I J L X) (hβL : M.mem β L)
    (predL : M.MemberSubset β L)
    (perm : ∀ z, SL_value_d I D Vind Vrel v z ↔ M.mem z X)
    (disj : ∀ u z w, Rd_entry_d u z J → ¬SL_value_d I D Vind Vrel u w)
    (relRead : ∀ t x y, M.mem x X → M.mem y X → SL_two_tuple_d I zero one t x y →
      (Rd_entry_d d t R ↔ M.mem x y))
    (mdl : SL_modelcode_d model D J R Vind Vrel)
    (comp : SL_compile_d Z te tr tv tn tc tx tw ts model root s)
    (view : SL_stateview_d s q model root root a P As) :
    (slSortSatSchema slActualExpandSchema k).denote
      (slExpandEnv te tr tv tn tc tx tw ts AllInd AllRel) s q ↔ CB_ord_clause_d I J β := by
  obtain ⟨payload,data,D0,J0,R0,Vi0,Vr0,U,Nodes,As0,K,rk,Neg,Con,Ex,WF,Q,Base,SortNodes,
    P0,VMap,WMap,SortVar,SortChild,hp,hpay,mdl0,state,trans,rootU,support,hK,syn,parse,tables⟩ := comp
  obtain ⟨eD,eJ,eR,eVi,eVr⟩ := sl_modelcode_unique_l mdl mdl0
  subst D0; subst J0; subst R0; subst Vi0; subst Vr0
  obtain ⟨p',d',Nodes',K',rk',Neg',Con',Ex',WF',Q',Base',Sort',VM',WM',SV',SC',hp',pay',state',query,rootN,ha⟩ := view
  obtain ⟨eN,eAs,eK,erk,eNeg,eCon,eEx,eWF,eQ,eB,eSort⟩ := sl_state_unique_l state state'
  subst Nodes'; subst As0; subst K'; subst rk'; subst Neg'; subst Con'; subst Ex'; subst WF'; subst Q'; subst Base'; subst Sort'
  let ρ := slExpandEnv te tr tv tn tc tx tw ts AllInd AllRel
  let lower : Option (BinarySchema 10) := match k with
    | 0 => none
    | k'+1 => some (slSortSatSchema slActualExpandSchema k')
  have semEq : slSortSatSchema slActualExpandSchema k = slLevelSchema slActualExpandSchema lower := by
    cases k <;> rfl
  rw [semEq]
  obtain_dep ⟨At,T,hAt,atom,truth⟩ := sl_level_truth_exists_l Z slActualExpandSchema lower ρ
    (s:=s) (Base:=Base) (SortNodes:=SortNodes) (As:=As) (Q:=Q) hK syn
  have hOrd p a (hp : M.mem p Nodes) (ha : M.mem a As) (no : ¬M.mem p SortNodes) :
      Rd_entry_d p a At ↔ SL_atom_d I te tr tv J R p a := by
    rw [atom p a]
    simp only [hp,ha,true_and]
    have leaf : SLAtomSem slActualExpandSchema lower ρ s Base SortNodes p a ↔ Rd_entry_d p a Base := by
      cases lower <;> simp [SLAtomSem,no]
    exact leaf.trans ((tables.2.2.2.2.2 p a).trans ⟨fun h => h.2.2,fun h => ⟨hp,ha,h⟩⟩)
  have read := sl_level_truth_read_l Z slActualExpandSchema lower ρ state query rootN ha hK syn hAt atom truth
  exact read.trans (sl_ord_chi_table_read_l Z code tags hne hX hJ hβL predL perm disj relRead syn parse tables hOrd truth rootN ha)

/-- For every fixed finite sort complexity n, the actual normalized
source sentence χβ is true iff the exact ordinal cut condition holds.
This is the translation bridge for the ordinal part of the reverse
compactness proof, not a postulated interpretation of a new tag. -/
theoremₛ sl_ord_chi_actual_sat_l (k : Nat)
    {ω zero one te tr tv tn tc tx tw ts AllInd AllRel v d β root model S D DomSets J R Vi Vr Vind Vrel Conf L X}
    (hω : M.IsOmega ω)
    (code : SL_ord_chi_d I zero one te tr tn tc tx v d β root)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (hX : M.TransitiveSet X) (hJ : M.IsSetFunctionFromTo I J L X) (hβL : M.mem β L)
    (predL : M.MemberSubset β L)
    (perm : ∀ z, SL_value_d I D Vind Vrel v z ↔ M.mem z X)
    (disj : ∀ u z w, Rd_entry_d u z J → ¬SL_value_d I D Vind Vrel u w)
    (relRead : ∀ t x y, M.mem x X → M.mem y X → SL_two_tuple_d I zero one t x y →
      (Rd_entry_d d t R ↔ M.mem x y))
    (mdl : SL_modelcode_d model D J R Vind Vrel)
    (hD : M.IsSetFunctionFromTo I D S DomSets) (hi : M.IsSetFunctionFromTo I Vind Vi S)
    (hr : M.IsSetFunctionFromTo I Vrel Vr Conf)
    (hConf : ∀ c, M.mem c Conf → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n S) :
    SLActualSat Z k te tr tv tn tc tx tw ts AllInd AllRel model root ↔ CB_ord_clause_d I J β := by
  constructor
  · rintro ⟨s,q,a,P,As,comp,view,empty,sat⟩
    exact (sl_ord_chi_state_read_l Z k code tags hne hX hJ hβL predL perm disj relRead mdl comp view).mp sat
  · intro h
    obtain_dep ⟨s,q,a,P,As,comp,view,empty⟩ := sl_actual_sentence_query_exists_l Z
      (te:=te) (tr:=tr) (tv:=tv) (tn:=tn) (tc:=tc) (tx:=tx) (tw:=tw) (ts:=ts) (root:=root) hω mdl hD hi hr hConf
    exact ⟨s,q,a,P,As,comp,view,empty,
      (sl_ord_chi_state_read_l Z k code tags hne hX hJ hβL predL perm disj relRead mdl comp view).mpr h⟩

#print axioms sl_ord_chi_actual_sat_l

omit Z in
/-- The actual full-child relation inspects only the outer syntax tag. -/
theoremₛ sl_full_child_outer_l {tn tc tx tw ts p tag w q}
    (code : KPair_d M p tag w) (h : SL_full_child_d tn tc tx tw ts p q) :
    (tag=tn ∧ q=w) ∨ (tag=tc ∧ M.mem q w) ∨
      ((tag=tx ∨ tag=tw ∨ tag=ts) ∧ ∃ v, KPair_d M w v q) := by
  rcases h with (h|⟨A,h,hq⟩|⟨v,u,hu,hvq⟩|⟨v,u,hu,hvq⟩)|⟨v,u,hu,hvq⟩
  · exact Or.inl ⟨(kpair_injective_l M code h).1, (kpair_injective_l M code h).2.symm⟩
  · obtain ⟨e,e'⟩ := kpair_injective_l M code h
    exact Or.inr (Or.inl ⟨e,e'.symm ▸ hq⟩)
  · obtain ⟨e,e'⟩ := kpair_injective_l M code hu
    exact Or.inr (Or.inr ⟨Or.inl e,v,e'.symm ▸ hvq⟩)
  · obtain ⟨e,e'⟩ := kpair_injective_l M code hu
    exact Or.inr (Or.inr ⟨Or.inr (Or.inl e),v,e'.symm ▸ hvq⟩)
  · obtain ⟨e,e'⟩ := kpair_injective_l M code hu
    exact Or.inr (Or.inr ⟨Or.inr (Or.inr e),v,e'.symm ▸ hvq⟩)

section SupportCode
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate SL_chi_support_d / sl_chi_support_m (tn root ex both rel big A p) in M using J :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(p,root) ∨ Formula.satisfies_extensionalEq_iff_eq(p,ex) ∨
    Formula.satisfies_extensionalEq_iff_eq(p,both) ∨ Formula.satisfies_extensionalEq_iff_eq(p,rel) ∨
    Formula.satisfies_extensionalEq_iff_eq(p,big) ∨ p∈A ∨
    ∃ q∈A, OrderedPairConvention.Interpretation.satisfies_code_iff(q,tn,p)⟫
end SupportCode

set_predicate SL_two_value_d / sl_two_value_m (r zero one p z) in M using Z.1 :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(p,r) ∧ Formula.satisfies_extensionalEq_iff_eq(z,zero)) ∨
    (¬Formula.satisfies_extensionalEq_iff_eq(p,r) ∧ Formula.satisfies_extensionalEq_iff_eq(z,one))⟫

theoremₛ sl_doubleton_injection_l {B r b zero one two}
    (hB : ∀ p, M.mem p B ↔ p=r ∨ p=b) (hne : zero≠one)
    (hz : M.mem zero two) (ho : M.mem one two) : ∃ g, M.IsSetInjectionFromTo I g B two := by
  classical
  obtainₛ (point) g,hg,read := ⟪p∈B ↦ z∈two | SL_two_value_d(r,zero,one,p,z)⟫ using I
  case value =>
    intro p hp
    by_cases eq : p=r
    · exact ⟨zero,hz,Or.inl ⟨eq,rfl⟩,fun z h => h.elim (fun h => h.2.symm) (fun h => (h.1 eq).elim)⟩
    · exact ⟨one,ho,Or.inr ⟨eq,rfl⟩,fun z h => h.elim (fun h => (eq h.1).elim) (fun h => h.2.symm)⟩
  refine ⟨g,hg,?_⟩
  intro p q z hp hq
  obtain ⟨hpB,hp'⟩ := (read p z).mp hp
  obtain ⟨hqB,hq'⟩ := (read q z).mp hq
  rcases hp' with ⟨ep,ez⟩|⟨ep,ez⟩ <;> rcases hq' with ⟨eq,ez'⟩|⟨eq,ez'⟩
  · exact ep.trans eq.symm
  · exact (hne (ez.symm.trans ez')).elim
  · exact (hne (ez'.symm.trans ez)).elim
  · exact (((hB p).mp hpB).resolve_left ep).trans (((hB q).mp hqB).resolve_left eq).symm

/-- Width of the translated formula is precisely the required bound:
its only conjunctions have at most β or two constituents. The witness
is an actual full child-closed support, even when β is externally
nonstandard or uncountable. -/
theoremₛ sl_ord_chi_small_width_l {μ zero one two te tr tv tn tc tx tw ts v d β root A0 g}
    (code : SL_ord_chi_d I zero one te tr tn tc tx v d β root)
    (tags : List.Nodup [te,tr,tv,tn,tc,tx,tw,ts]) (hne : zero≠one)
    (hz : M.mem zero two) (ho : M.mem one two) (htwo : M.mem two μ) (hβ : M.mem β μ)
    (readA : ∀ q, M.mem q A0 ↔ ∃ α, M.mem α β ∧ SL_neg_eq_d I te tn v α q)
    (inj : M.IsSetInjectionFromTo I g A0 β) : SL_small_width_d Z μ tn tc tx tw ts root := by
  obtain ⟨args,rel,A,big,B,both,ex,hargs,hrel,hA,hbig,hB,hboth,hex,hroot⟩ := code
  have eqA := Z.1.eq_of_same_members A0 A (fun q => (readA q).trans (hA q).symm)
  subst A0
  have ntetn : te≠tn := fun h => (by decide : (0:Nat)≠3) (tags.eq_of_getElem_eq (i:=0) (j:=3) (by simp) (by simp) h)
  have ntetc : te≠tc := fun h => (by decide : (0:Nat)≠4) (tags.eq_of_getElem_eq (i:=0) (j:=4) (by simp) (by simp) h)
  have ntetx : te≠tx := fun h => (by decide : (0:Nat)≠5) (tags.eq_of_getElem_eq (i:=0) (j:=5) (by simp) (by simp) h)
  have ntetw : te≠tw := fun h => (by decide : (0:Nat)≠6) (tags.eq_of_getElem_eq (i:=0) (j:=6) (by simp) (by simp) h)
  have ntets : te≠ts := fun h => (by decide : (0:Nat)≠7) (tags.eq_of_getElem_eq (i:=0) (j:=7) (by simp) (by simp) h)
  have ntrtn : tr≠tn := fun h => (by decide : (1:Nat)≠3) (tags.eq_of_getElem_eq (i:=1) (j:=3) (by simp) (by simp) h)
  have ntrtc : tr≠tc := fun h => (by decide : (1:Nat)≠4) (tags.eq_of_getElem_eq (i:=1) (j:=4) (by simp) (by simp) h)
  have ntrtx : tr≠tx := fun h => (by decide : (1:Nat)≠5) (tags.eq_of_getElem_eq (i:=1) (j:=5) (by simp) (by simp) h)
  have ntrtw : tr≠tw := fun h => (by decide : (1:Nat)≠6) (tags.eq_of_getElem_eq (i:=1) (j:=6) (by simp) (by simp) h)
  have ntrts : tr≠ts := fun h => (by decide : (1:Nat)≠7) (tags.eq_of_getElem_eq (i:=1) (j:=7) (by simp) (by simp) h)
  have ntntc : tn≠tc := fun h => (by decide : (3:Nat)≠4) (tags.eq_of_getElem_eq (i:=3) (j:=4) (by simp) (by simp) h)
  have ntntx : tn≠tx := fun h => (by decide : (3:Nat)≠5) (tags.eq_of_getElem_eq (i:=3) (j:=5) (by simp) (by simp) h)
  have ntntw : tn≠tw := fun h => (by decide : (3:Nat)≠6) (tags.eq_of_getElem_eq (i:=3) (j:=6) (by simp) (by simp) h)
  have ntnts : tn≠ts := fun h => (by decide : (3:Nat)≠7) (tags.eq_of_getElem_eq (i:=3) (j:=7) (by simp) (by simp) h)
  have ntctn : tc≠tn := fun h => (by decide : (4:Nat)≠3) (tags.eq_of_getElem_eq (i:=4) (j:=3) (by simp) (by simp) h)
  have ntctx : tc≠tx := fun h => (by decide : (4:Nat)≠5) (tags.eq_of_getElem_eq (i:=4) (j:=5) (by simp) (by simp) h)
  have ntctw : tc≠tw := fun h => (by decide : (4:Nat)≠6) (tags.eq_of_getElem_eq (i:=4) (j:=6) (by simp) (by simp) h)
  have ntcts : tc≠ts := fun h => (by decide : (4:Nat)≠7) (tags.eq_of_getElem_eq (i:=4) (j:=7) (by simp) (by simp) h)
  have ntxtn : tx≠tn := fun h => (by decide : (5:Nat)≠3) (tags.eq_of_getElem_eq (i:=5) (j:=3) (by simp) (by simp) h)
  have ntxtc : tx≠tc := fun h => (by decide : (5:Nat)≠4) (tags.eq_of_getElem_eq (i:=5) (j:=4) (by simp) (by simp) h)
  have ntxtw : tx≠tw := fun h => (by decide : (5:Nat)≠6) (tags.eq_of_getElem_eq (i:=5) (j:=6) (by simp) (by simp) h)
  have ntxts : tx≠ts := fun h => (by decide : (5:Nat)≠7) (tags.eq_of_getElem_eq (i:=5) (j:=7) (by simp) (by simp) h)
  obtain_dep ⟨hBsmall,injB⟩ := sl_doubleton_injection_l Z hB hne hz ho
  obtainₛ W0,hW0 := ⟪{root,root}⟫
  obtain_dep ⟨U,hU⟩ := ZF.tc_exists_l I Z W0
  have rootU := hU.1 W0 hU.2.1 root ((hW0 root).mpr (Or.inl rfl))
  have exU := (hroot.mem_l M hU.1 rootU).2
  have outerEx : ∃ w, KPair_d M ex tx w ∧ KPair_d M w v both := by
    obtain ⟨w,h₁,h₂⟩ := hex
    exact ⟨w,h₂,h₁⟩
  obtain ⟨w,outer,inner⟩ := outerEx
  have bothU := (inner.mem_l M hU.1 ((outer.mem_l M hU.1 exU).2)).2
  have BU := (hboth.mem_l M hU.1 bothU).2
  have relU := hU.1 B BU rel ((hB rel).mpr (Or.inl rfl))
  have bigU := hU.1 B BU big ((hB big).mpr (Or.inr rfl))
  have AU := (hbig.mem_l M hU.1 bigU).2
  obtainₛ N,hN := ⟪p∈U | SL_chi_support_d(tn,root,ex,both,rel,big,A,p)⟫ using I
  have read p : M.mem p N ↔ SL_chi_support_d I tn root ex both rel big A p := by
    constructor
    · intro h; exact ((hN p).mp h).2
    · intro h
      refine (hN p).mpr ⟨?_,h⟩
      rcases h with rfl|rfl|rfl|rfl|rfl|hp|⟨q,hq,hcode⟩
      · exact rootU
      · exact exU
      · exact bothU
      · exact relU
      · exact bigU
      · exact hU.1 A AU p hp
      · exact (hcode.mem_l M hU.1 (hU.1 A AU q hq)).2
  have rootN := (read root).mpr (Or.inl rfl)
  have closed : SL_full_closed_d tn tc tx tw ts N := by
    intro p hp q hq
    apply (read q).mpr
    rcases (read p).mp hp with rfl|rfl|rfl|rfl|rfl|hp|⟨r,hr,hp⟩
    · have e := sl_full_child_outer_l hroot hq
      simp only [ntntc,ntntx,ntntw,ntnts,false_and,or_false,true_and] at e
      exact Or.inr (Or.inl e)
    · have e := sl_full_child_outer_l outer hq
      simp only [ntxtn,ntxtc,ntxtw,ntxts,false_or,false_and,or_false,true_and] at e
      obtain ⟨u,he⟩ := e
      exact Or.inr (Or.inr (Or.inl (kpair_injective_l M he inner).2))
    · have e := sl_full_child_outer_l hboth hq
      simp only [ntctn,ntctx,ntctw,ntcts,false_and,false_or,or_false,true_and] at e
      exact ((hB q).mp e).elim (fun e => Or.inr (Or.inr (Or.inr (Or.inl e))))
        (fun e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
    · obtain ⟨w,_,houter⟩ := hrel
      have e := sl_full_child_outer_l houter hq
      simp only [ntrtn,ntrtc,ntrtx,ntrtw,ntrts,false_and,or_false] at e
    · have e := sl_full_child_outer_l hbig hq
      simp only [ntctn,ntctx,ntctw,ntcts,false_and,false_or,or_false,true_and] at e
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
    · obtain ⟨α,_,e,he,hneg⟩ := (hA p).mp hp
      have e' := sl_full_child_outer_l hneg hq
      simp only [ntntc,ntntx,ntntw,ntnts,false_and,or_false,true_and] at e'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p,hp,e'.symm ▸ hneg⟩)))))
    · obtain ⟨α,_,e,he,hneg⟩ := (hA r).mp hr
      have eq := (kpair_injective_l M hp hneg).2
      subst e
      obtain ⟨w,_,houter⟩ := he
      have e' := sl_full_child_outer_l houter hq
      simp only [ntetn,ntetc,ntetx,ntetw,ntets,false_and,or_false] at e'
  refine ⟨N,rootN,closed,?_⟩
  intro p hp C hc
  rcases (read p).mp hp with rfl|rfl|rfl|rfl|rfl|hp|⟨r,hr,hp⟩
  · exact (ntntc (kpair_injective_l M hroot hc).1).elim
  · exact (ntxtc (kpair_injective_l M outer hc).1).elim
  · have e := (kpair_injective_l M hboth hc).2
    exact ⟨two,htwo,hBsmall,e ▸ injB⟩
  · obtain ⟨w,_,hc'⟩ := hrel
    exact (ntrtc (kpair_injective_l M hc' hc).1).elim
  · have e := (kpair_injective_l M hbig hc).2
    exact ⟨β,hβ,g,e ▸ inj⟩
  · obtain ⟨α,_,e,he,hneg⟩ := (hA p).mp hp
    exact (ntntc (kpair_injective_l M hneg hc).1).elim
  · obtain ⟨α,_,e,he,hneg⟩ := (hA r).mp hr
    have eq := (kpair_injective_l M hp hneg).2
    subst e
    obtain ⟨w,_,houter⟩ := he
    exact (ntetc (kpair_injective_l M houter hc).1).elim

#print axioms sl_ord_chi_small_width_l
end YesMetaZFC.SetTheory.Internal
