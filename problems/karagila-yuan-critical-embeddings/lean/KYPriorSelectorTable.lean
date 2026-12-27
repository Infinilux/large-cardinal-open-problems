import KYPriorGlobalNames
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 950000
set_option Elab.async false

/-! One actual prior-ground Replacement collects the raw roots of all
zero-row selector names. This is a table of forcing *codes in the
prior model*, not a claim that their evaluated sequence is in W. -/
namespace KYGroundModel.PriorSelectorTable

open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open UltrapowerSentence
open PriorEastonForcingCodes PriorEastonFamilyAdmission PriorGlobalNames
open PriorEastonAssembly (zero one)
open CriticalSentenceParts (GraphFunction)
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def globalRootAt {k} (selector : Bool) (Y A Ω Q top L n i B : Fin k) : Formula k :=
  Axioms.all (Axioms.equiv (.mem 0 Y.succ)
    (boundedEx A.succ (relabel ![1,0,Ω.succ.succ,Q.succ.succ,top.succ.succ,L.succ.succ,
      n.succ.succ,i.succ.succ,B.succ.succ] (globalOutput selector))))

include M in
theorem realize_globalRootAt {k} (selector : Bool) (Y A Ω Q top L n i B : Fin k)
    (ρ : Fin k → T) :
    realize GroundMem (globalRootAt selector Y A Ω Q top L n i B) ρ ↔
      ∀ z : T, z.val∈(ρ Y).val ↔ GlobalEntry C selector z (ρ A) (ρ Ω) (ρ Q) (ρ top) (ρ L) (ρ n) (ρ i) (ρ B) := by
  simp only [globalRootAt,Axioms.realize_all,Axioms.realize_equiv,realize,realize_boundedEx C]
  apply forall_congr'
  intro z
  apply iff_congr Iff.rfl
  apply exists_congr
  intro a
  apply Iff.rfl.and
  rw [realize_relabel]
  have env : extend a (extend z ρ) ∘
      (![1,0,Ω.succ.succ,Q.succ.succ,top.succ.succ,L.succ.succ,n.succ.succ,i.succ.succ,B.succ.succ]
        : Fin 9 → Fin (k+1+1)) =
      extend z (extend a ![ρ Ω,ρ Q,ρ top,ρ L,ρ n,ρ i,ρ B]) := by
    funext j
    fin_cases j <;> rfl
  rw [env]
  exact realize_globalOutput C M selector z a (ρ Ω) (ρ Q) (ρ top) (ρ L) (ρ n) (ρ i) (ρ B)

def selectorTableOutput : Formula 9 :=
  .ex ((globalRootAt true 0 3 4 5 6 7 2 8 9).and (pairAt 1 2 0))

include M in
theorem realize_selectorTableOutput (z n A Ω Q top L Z B : T) :
    realize GroundMem selectorTableOutput (extend z (extend n ![A,Ω,Q,top,L,Z,B])) ↔
      ∃ r : T, (∀ x : T, x.val∈r.val ↔ GlobalEntry C true x A Ω Q top L n Z B) ∧
        z.val=ZFSet.pair n.val r.val := by
  simp only [selectorTableOutput,realize,realize_globalRootAt C M,ground_realize_pairAt C M]
  rfl

include M in
theorem actual_selector_root_table (A Ω Q top L K Z B : T)
    (hL : GraphFunction L.val A.val K.val) :
    ∃ E : T, ∀ z : T, z.val∈E.val ↔
      ∃ n : T, n.val∈Ω.val ∧ ∃ r : T,
        (∀ x : T, x.val∈r.val ↔ GlobalEntry C true x A Ω Q top L n Z B) ∧
          z.val=ZFSet.pair n.val r.val := by
  obtain ⟨Y,hY,h⟩ := replace_ground_range C M Ω selectorTableOutput ![A,Ω,Q,top,L,Z,B] (by
    intro n hn
    obtain ⟨r,hr⟩ := global_root C M true A Ω Q top L K n Z B hL
    let y : T := ⟨_,rawPair_ground C M n.property r.property⟩
    refine ⟨y,(realize_selectorTableOutput C M y n A Ω Q top L Z B).mpr ⟨r,hr,rfl⟩,?_⟩
    intro z hz
    obtain ⟨r',hr',he⟩ := (realize_selectorTableOutput C M z n A Ω Q top L Z B).mp hz
    have eq : r'=r := PriorEastonTransport.exact_set_unique C (fun x => (hr' x).trans (hr x).symm)
    subst r'
    exact Subtype.ext he)
  exact ⟨⟨Y,hY⟩,fun z => (h z).trans
    (exists_congr fun n => Iff.rfl.and (realize_selectorTableOutput C M z n A Ω Q top L Z B))⟩

variable {Q : GroundType C}

/-- Uniform actual admission: every code attached to a finite block in
one literal ground table decodes to that block's canonical selector;
every block has an entry. -/
theorem selector_table_exact {A K L : T} (hL : GraphFunction L.val A.val K.val)
    (top : Typed Q.val) (Ω : T) :
    ∃ E : T,
      (∀ n : T, n.val∈Ω.val → ∃ r : T, ZFSet.pair n.val r.val∈E.val) ∧
      (∀ n r : T, ZFSet.pair n.val r.val∈E.val → n.val∈Ω.val ∧
        (codeGround C Q).decode r.val=some (selectorName C M hL top Ω n)) := by
  let t := topObj C top
  obtain ⟨E,hE⟩ := actual_selector_root_table C M A Ω Q t L K (zero C M) (one C M) hL
  refine ⟨E,?_ ,?_⟩
  · intro n hn
    obtain ⟨r,hr⟩ := global_root C M true A Ω Q t L K n (zero C M) (one C M) hL
    let z : T := ⟨_,rawPair_ground C M n.property r.property⟩
    exact ⟨r,(hE z).mpr ⟨n,hn,r,hr,rfl⟩⟩
  · intro n r hr
    obtain ⟨n',hn',r',hroot,he⟩ := (hE ⟨_,C.transitive hr E.property⟩).mp hr
    have he' : ZFSet.pair n.val r.val=ZFSet.pair n'.val r'.val := he
    obtain ⟨hn,hr⟩ := ZFSet.pair_injective he'
    have en : n=n' := Subtype.ext hn
    have er : r=r' := Subtype.ext hr
    subst n'; subst r'
    exact ⟨hn',indexedRoot_decodes C M true hL top Ω n (zero C M) r hroot⟩

#print axioms actual_selector_root_table
#print axioms selector_table_exact

end
end KYGroundModel.PriorSelectorTable
