import KYPriorMaxLex
import KYPriorOrdinalShift

/-! Internal cardinal squaring in a proper prior ground. A literal
max-then-lex order is collapsed by prior recursion. If a point's
collapse value were at least A, its predecessor window would contain
a prior-owned injection of A. The least-initial descent contradicts
this; ambient finiteness is used only below the actual ω. -/
namespace KYGroundModel.PriorOrdinalSquare

open GroundDischarge GroundHS GroundOrbit GroundRelationRecursion PriorOwnedOrderType
open PriorInternalInjection PriorOrdinalShift
open PriorEastonStages (Cardinal)
open KYFinalRank (ωSet natSet mem_ωSet natSet_inj)
open KaragilaYuan.InternalLos
open scoped Classical

set_option Elab.async false
set_option linter.style.haveILetI false
set_option maxHeartbeats 500000

universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
local notation "T" => GroundType C

def inverseAtPairF : Formula 2 := .ex (.ex ((pairAt 2 1 0).and (pairMemAt 3 0 1)))

include M in
theorem realize_inverseAtPairF (z x y F : T) (hz : z.val = ZFSet.pair x.val y.val) :
    realize GroundMem inverseAtPairF (vec2 z F) ↔ Edge C F y x := by
  simp only [inverseAtPairF,realize,ground_realize_pairAt C M,realize_pairMemAt C M,Edge]
  change (∃ a b : T, z.val = ZFSet.pair a.val b.val ∧ ZFSet.pair b.val a.val ∈ F.val) ↔ _
  constructor
  · rintro ⟨a,b,hp,hR⟩
    obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 (hp.symm.trans hz)
    rwa [ha,hb] at hR
  · exact fun h => ⟨x,y,hz,h⟩

include M in
/-- Reverse the literal collapse graph on a domain whose inverse values
are known to lie in a given prior-owned window. -/
theorem inverse_on_window {D R O F A B : T} (h : LiteralOrderType D R O F)
    (hA : A.val ⊆ O.val)
    (hit : ∀ x y : T, x.val ∈ A.val → y.val ∈ D.val → Edge C F y x → y.val ∈ B.val) :
    ∃ J : T, Injection C J A B := by
  have tot (x : T) (hx : x.val ∈ A.val) :
      ∃ y : T, y.val ∈ B.val ∧ Edge C F y x := by
    obtain ⟨y,hy,he⟩ := h.bij.onto x (hA hx)
    exact ⟨y,hit x y hx hy he,he⟩
  have dom (x y : T) (hyx : Edge C F y x) : y.val ∈ D.val := by
    obtain ⟨b,hb,z,_,he⟩ := h.bij.fn.entries _ hyx
    exact (ZFSet.pair_inj.1 he).1.symm ▸ hb
  obtain ⟨J,hJ,_⟩ := injection_of_bounded_formula C M A B inverseAtPairF (extend F emptyEnv)
    (fun x y => Edge C F y x) (fun z x y hz => realize_inverseAtPairF M z x y F hz)
    tot
    (fun x hx y z _ _ hy hz => h.bij.one y (dom x y hy) z (dom x z hz) x (hA hx) ⟨hy,hz⟩)
    (fun x y _ _ z _ hx hy => Subtype.ext (h.bij.fn.single z.val x.val y.val hx hy))
  exact ⟨J,hJ⟩

theorem predecessor_window {A R : T} (hA : A.val.IsOrdinal)
    (hR : ∀ a b c d : T, a.val ∈ A.val → b.val ∈ A.val → c.val ∈ A.val → d.val ∈ A.val →
      (ZFSet.pair (ZFSet.pair a.val b.val) (ZFSet.pair c.val d.val) ∈ R.val ↔ MaxLex a.val b.val c.val d.val))
    (x : LiteralCarrier (square M A)) :
    ∃ m : T, m.val ∈ A.val ∧ ∀ y : LiteralCarrier (square M A), LiteralRel R y x →
      y.val.val ∈ ZFSet.prod (insert m.val m.val) (insert m.val m.val) := by
  let a : T := ⟨first M A x,C.transitive (first_mem M A x) A.property⟩
  let b : T := ⟨second M A x,C.transitive (second_mem M A x) A.property⟩
  obtain ⟨m,hm,hmRank⟩ : ∃ m : T, m.val ∈ A.val ∧
      max (first M A x).rank (second M A x).rank = m.val.rank := by
    rcases le_total a.val.rank b.val.rank with h|h
    · exact ⟨b,second_mem M A x,max_eq_right h⟩
    · exact ⟨a,first_mem M A x,max_eq_left h⟩
  refine ⟨m,hm,?_⟩
  intro y hy
  have hKey := (squareMaxLex_iff M A R hA hR y x).1 hy
  have hMax := Prod.Lex.monotone_fst_ofLex (le_of_lt hKey)
  change max (first M A y).rank (second M A y).rank ≤
    max (first M A x).rank (second M A x).rank at hMax
  rw [hmRank] at hMax
  have reaches (z : ZFSet.{u}) (hz : z ∈ A.val) (h : z.rank ≤ m.val.rank) :
      z ∈ insert m.val m.val := ZFSet.mem_insert_iff.2
    ((hA.mem hz).eq_or_mem_of_subset (hA.mem hm) (((hA.mem hz).rank_le_iff_subset (hA.mem hm)).1 h))
  rw [pair_coords M A y]
  exact ZFSet.pair_mem_prod.2
    ⟨reaches _ (first_mem M A y) ((le_max_left _ _).trans hMax),
      reaches _ (second_mem M A y) ((le_max_right _ _).trans hMax)⟩

theorem finite_literal_below_omega {B : T} (hB : B.val ∈ ωSet) :
    Finite (LiteralCarrier B) := by
  obtain ⟨n,hn⟩ := (mem_ωSet B.val).1 hB
  have exists_idx (x : LiteralCarrier B) : ∃ m : Fin n, x.val.val = natSet m.val := by
    have h : x.val.val ∈ natSet n := hn ▸ x.property
    obtain ⟨m,hm,hx⟩ := (mem_natSet_iff x.val.val n).1 h
    exact ⟨⟨m,hm⟩,hx⟩
  let f (x : LiteralCarrier B) := (exists_idx x).choose
  refine Finite.of_injective f ?_
  intro x y eq
  apply Subtype.ext
  apply Subtype.ext
  exact (exists_idx x).choose_spec.trans ((congrArg (fun k : Fin n => natSet k.val) eq).trans (exists_idx y).choose_spec.symm)

theorem infinite_literal_above_omega {B : T} (hB : ωSet ⊆ B.val) :
    Infinite (LiteralCarrier B) := by
  let f (n : ℕ) : LiteralCarrier B :=
    let h := hB ((mem_ωSet (natSet n)).2 ⟨n,rfl⟩)
    ⟨⟨natSet n,C.transitive h B.property⟩,h⟩
  exact Infinite.of_injective f (fun _ _ h => natSet_inj (congrArg (fun x : LiteralCarrier B => x.val.val) h))

theorem finite_square_of_finite {B : T} [Finite (LiteralCarrier B)] :
    Finite (LiteralCarrier (square M B)) := by
  let f (x : LiteralCarrier (square M B)) : LiteralCarrier B × LiteralCarrier B :=
    (⟨⟨first M B x,C.transitive (first_mem M B x) B.property⟩,first_mem M B x⟩,
     ⟨⟨second M B x,C.transitive (second_mem M B x) B.property⟩,second_mem M B x⟩)
  refine Finite.of_injective f ?_
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  have ef : first M B x = first M B y :=
    congrArg (fun p : LiteralCarrier B × LiteralCarrier B => p.1.val.val) h
  have es : second M B x = second M B y :=
    congrArg (fun p : LiteralCarrier B × LiteralCarrier B => p.2.val.val) h
  rw [pair_coords M B x,pair_coords M B y,ef,es]

theorem ambient_embedding_of_literal_injection {A B F : T} (h : Injection C F A B) :
    ∃ f : LiteralCarrier A → LiteralCarrier B, Function.Injective f := by
  have row (a : LiteralCarrier A) : ∃ b : LiteralCarrier B, Edge C F a.val b.val := by
    obtain ⟨b,hb,he⟩ := h.1.total _ a.property
    exact ⟨⟨⟨b,C.transitive hb B.property⟩,hb⟩,he⟩
  let f (a : LiteralCarrier A) := (row a).choose
  refine ⟨f,?_⟩
  intro a b e
  have ha : Edge C F a.val (f a).val := (row a).choose_spec
  have hb : Edge C F b.val (f a).val := e.symm ▸ (row b).choose_spec
  exact Subtype.ext (h.2 a.val a.property b.val b.property (f a).val (f a).property ⟨ha,hb⟩)

theorem no_infinite_to_finite {A B F : T} (hA : ωSet ⊆ A.val)
    [Finite (LiteralCarrier B)] (h : Injection C F A B) : False := by
  letI := infinite_literal_above_omega hA
  obtain ⟨f,hi⟩ := ambient_embedding_of_literal_injection h
  exact (Finite.of_injective f hi).false

include M in
private theorem succ_below_of_limit_or_omega {Ω A m : T}
    (hΩ : Ω.val = ωSet) (hΩA : Ω.val ⊆ A.val) (hA : Cardinal C A) (hm : m.val ∈ A.val) :
    insert m.val m.val ∈ A.val := by
  have ωo : Ω.val.IsOrdinal := by rw [hΩ,ωSet]; exact ZFSet.isOrdinal_toZFSet _
  rcases ωo.eq_or_mem_of_subset hA.1 hΩA with eq|h
  · have hm' : m.val ∈ ωSet := (eq.symm.trans hΩ) ▸ hm
    obtain ⟨n,hn⟩ := (mem_ωSet _).1 hm'
    have e : insert m.val m.val = natSet (n+1) := by
      rw [hn,natSet,natSet,Nat.cast_succ,Ordinal.toZFSet_add_one]
    rw [←eq,hΩ]
    exact (mem_ωSet _).2 ⟨n+1,e⟩
  · exact internal_cardinal_succ_closed C M Ω A hΩ h hA m hm

/-- Actual prior-model cardinal multiplication: for any infinite
internal initial ordinal A, a native graph injects A×A into A. -/
theorem infinite_initial_square (Ω : T) (hΩ : Ω.val = ωSet)
    (A : T) (hA : Cardinal C A) (hΩA : Ω.val ⊆ A.val) :
    ∃ F : T, Injection C F (square M A) A := by
  have omegaOrd : Ω.val.IsOrdinal := by rw [hΩ,ωSet]; exact ZFSet.isOrdinal_toZFSet _
  have wf : WellFounded (InvImage (· ∈ ·) (fun z : T => z.val)) :=
    InvImage.wf _ ZFSet.mem_wf
  induction A using wf.induction with
  | h A ih =>
    obtain ⟨R,O,F,hR,hF⟩ := square_owned_order_type M A hA.1
    have rangeBound : O.val ⊆ A.val := by
      intro val hval
      let v : T := ⟨val,C.transitive hval O.property⟩
      obtain ⟨a,ha,haF⟩ := hF.bij.onto v hval
      let x : LiteralCarrier (square M A) := ⟨a,ha⟩
      obtain ⟨m,hm,hWindow⟩ := predecessor_window M hA.1 hR x
      let β : T := ⟨insert m.val m.val,insert_ground C M m.property m.property⟩
      have hβ : β.val ∈ A.val := succ_below_of_limit_or_omega M hΩ hΩA hA hm
      have hβOrd := hA.1.mem hβ
      by_contra hvA
      have hAv : A.val ⊆ v.val := ((hF.ordinal.mem hval).notMem_iff_subset hA.1).1 hvA
      have hit (z y : T) (hz : z.val ∈ A.val) (hy : y.val ∈ (square M A).val)
          (he : Edge C F y z) : y.val ∈ (square M β).val := by
        let y' : LiteralCarrier (square M A) := ⟨y,hy⟩
        exact hWindow y' ((hF.preserves y' x z v he haF).2 (hAv hz))
      obtain ⟨J,hJ⟩ := inverse_on_window M hF
        (fun _ hy => hF.ordinal.isTransitive.mem_trans (hAv hy) hval) hit
      by_cases hFin : β.val ∈ Ω.val
      · have hf : β.val ∈ ωSet := hΩ ▸ hFin
        letI := finite_literal_below_omega hf
        letI := finite_square_of_finite M (B:=β)
        exact no_infinite_to_finite (hΩ ▸ hΩA) hJ
      · have hΩβ := (hβOrd.notMem_iff_subset omegaOrd).1 hFin
        obtain ⟨gamma,I,hGamma,hGammaβ,hI⟩ := least_admitted_initial C M hβOrd (identity_injection C M β)
        by_cases hFinGamma : gamma.val ∈ Ω.val
        · have hf : gamma.val ∈ ωSet := hΩ ▸ hFinGamma
          letI := finite_literal_below_omega hf
          exact no_infinite_to_finite (hΩ ▸ hΩβ) hI
        · have hΩGamma := (hGamma.1.notMem_iff_subset omegaOrd).1 hFinGamma
          have hGammaA : gamma.val ∈ A.val := hGamma.1.mem_of_subset_of_mem hA.1 hGammaβ hβ
          obtain ⟨S,hS⟩ := ih gamma hGammaA hGamma hΩGamma
          obtain ⟨P',hP'⟩ := product_injection M hI
          obtain ⟨X,hX⟩ := injection_compose C M hJ hP'
          obtain ⟨Y,hY⟩ := injection_compose C M hX hS
          exact no_injection_to_member C M hA hGammaA hY
    have hI : Injection C F (square M A) O := ⟨hF.bij.fn,hF.bij.one⟩
    exact ⟨F,injection_enlarge_codomain C hI rangeBound⟩

#print axioms infinite_initial_square
end KYGroundModel.PriorOrdinalSquare

