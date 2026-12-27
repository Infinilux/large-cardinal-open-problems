import KYTarskiCodebook
import KYTarskiCorrelation
import KYTargetBlock
import KYCriticalClosedBound

/-! Single pure-membership elementarity predicate for two set domains
and a literal graph. All syntax, assignment, Tarski and correlation
objects are internally quantified and exactly checked. -/

namespace KYGroundModel.TarskiElementarity

open GroundDischarge GroundHS GroundOrbit UltrapowerSentence CriticalSentenceParts
  TarskiSyntax TarskiAssignment TarskiCertificate TarskiCodebook TarskiCorrelation
  TargetBlock KaragilaYuan.InternalLos
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def markedAt {n} (T S E : Fin n) : Formula n :=
  boundedAll T (boundedEx S.succ (boundedEx E.succ.succ (pairAt 2 1 0)))

def MarkedIn (T S E : GroundType C) : Prop :=
  ∀ p : GroundType C, p.val∈T.val → ∃ f : GroundType C, f.val∈S.val ∧
    ∃ r : GroundType C, r.val∈E.val ∧ p.val=ZFSet.pair f.val r.val

include M in
theorem realize_markedAt {n} (T S E : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (markedAt T S E) ρ ↔ MarkedIn C (ρ T) (ρ S) (ρ E) := by
  simp only [markedAt,MarkedIn,realize_boundedAll C,realize_boundedEx C,ground_realize_pairAt C M]
  rfl

def paramsAt {n} (D E L P V : Fin n) (R : Fin 5 → Fin n) : Fin 10 → Fin n :=
  ![D,E,L,P,V,R 0,R 1,R 2,R 3,R 4]

include M in
theorem realize_tarskiParams {n} (D E L P V : Fin n) (R : Fin 5 → Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (relabel (paramsAt D E L P V R) tarski) ρ ↔
      Rules C (slotsFrom C (ρ D) (ρ E) (ρ L) (ρ P) (ρ V) (ρ ∘ R)) := by
  rw [realize_relabel,realize_tarski C M]
  have he : ρ ∘ paramsAt D E L P V R = slotsFrom C (ρ D) (ρ E) (ρ L) (ρ P) (ρ V) (ρ ∘ R) := by
    funext i
    fin_cases i <;> rfl
  rw [he]

theorem realize_compareParams {n} (V W p : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (relabel ![V,W,p] compare) ρ ↔
      realize GroundMem compare ![ρ V,ρ W,ρ p] := by
  rw [realize_relabel]
  have he : ρ ∘ (![V,W,p] : Fin 3 → Fin n) = ![ρ V,ρ W,ρ p] := by
    funext i
    fin_cases i <;> rfl
  rw [he]

/-- The two graph structures and all actual certificates. No finite
elementarity cutoff, no arbitrary formula subset, and no arbitrary
choice of testing environments. -/
def elementaryBodyAt {n} (Ω D N g H S : Fin n) (τ R : Fin 5 → Fin n)
    (E L P V F J Q W A : Fin n) : Formula n :=
  .and (arrowAt g D N) (.and (syntaxBookAt Ω H S τ)
    (.and (declarationBookAt Ω S τ R)
      (.and (assignmentBookAt Ω D (τ 0) E L P)
        (.and (assignmentBookAt Ω N (τ 0) F J Q)
          (.and (relabel (paramsAt D E L P V R) tarski)
            (.and (relabel (paramsAt N F J Q W R) tarski)
              (.and (markedAt V S E) (.and (markedAt W S F)
                (.and (correlationAt A Ω D N E F g)
                  (relabel ![V,W,A] compare))))))))))

structure ElementaryBody (Ω D N g H S : GroundType C)
    (τ R : Fin 5 → GroundType C) (E L P V F J Q W A : GroundType C) : Prop where
  graph : GraphFunction g.val D.val N.val
  omega : Ω=omegaObj C M
  tags : τ=canonicalTags C M
  hierarchy : InternalHierarchy.Stage C (omegaObj C M) H
  nodes : ∀ f : GroundType C, f.val∈S.val ↔ ∃ a : Expr, f=node C M a
  declarations : Declarations C Ω S τ R
  source : AssignmentBook C Ω D (τ 0) E L P
  target : AssignmentBook C Ω N (τ 0) F J Q
  sourceTruth : Rules C (slotsFrom C D E L P V R)
  targetTruth : Rules C (slotsFrom C N F J Q W R)
  markSource : MarkedIn C V S E
  markTarget : MarkedIn C W S F
  correlation : IsCorrelation C A Ω D N E F g
  agreement : realize GroundMem compare ![V,W,A]

theorem realize_elementaryBodyAt {n} (Ω D N g H S : Fin n) (τ R : Fin 5 → Fin n)
    (E L P V F J Q W A : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (elementaryBodyAt Ω D N g H S τ R E L P V F J Q W A) ρ ↔
      ElementaryBody C M (ρ Ω) (ρ D) (ρ N) (ρ g) (ρ H) (ρ S) (ρ ∘ τ) (ρ ∘ R)
        (ρ E) (ρ L) (ρ P) (ρ V) (ρ F) (ρ J) (ρ Q) (ρ W) (ρ A) := by
  simp only [elementaryBodyAt,realize,realize_arrowAt C M,realize_syntaxBookAt C M,
    realize_declarationBookAt C M,realize_assignmentBookAt C M,realize_tarskiParams C M,
    realize_markedAt C M,realize_correlationAt C M]
  constructor
  · rintro ⟨g,⟨o,t,h,s⟩,d,a,b,u,v,m,l,r,e⟩
    exact ⟨g,o,t,h,s,d,a,b,u,v,m,l,r,e⟩
  · intro h
    exact ⟨h.graph,⟨h.omega,h.tags,h.hierarchy,h.nodes⟩,h.declarations,h.source,h.target,
      h.sourceTruth,h.targetTruth,h.markSource,h.markTarget,h.correlation,h.agreement⟩

variable {Ω D N g H S E L P' V F J Q W A : GroundType C}
variable {τ R : Fin 5 → GroundType C}

def OnDomain {A : GroundType C} (x y : Value C A) : Prop := x.val.val∈y.val.val

def IsElementaryGraph (D N g : GroundType C) : Prop :=
  GraphFunction g.val D.val N.val ∧
    ∃ e : Value C D → Value C N,
      (∀ x, ZFSet.pair x.val.val (e x).val.val∈g.val) ∧
      ∀ {n} (φ : Formula n) (ν : Fin n → Value C D),
        realize (OnDomain C) φ ν ↔ realize (OnDomain C) φ (e ∘ ν)

def graphMap (h : GraphFunction g.val D.val N.val) (a : Value C D) : Value C N := by
  let hex := h.total a.val.val a.property
  exact ⟨⟨Classical.choose hex,C.transitive (Classical.choose_spec hex).1 N.property⟩,
    (Classical.choose_spec hex).1⟩

theorem graphMap_edge (h : GraphFunction g.val D.val N.val) (a : Value C D) :
    ZFSet.pair a.val.val (graphMap C h a).val.val∈g.val :=
  (Classical.choose_spec (h.total a.val.val a.property)).2

theorem graphMap_unique (h : GraphFunction g.val D.val N.val) (a : Value C D) (b : Value C N)
    (hb : ZFSet.pair a.val.val b.val.val∈g.val) : b=graphMap C h a :=
  Subtype.ext (Subtype.ext (h.single _ _ _ hb (graphMap_edge C h a)))

theorem elementary_of_body (B : ElementaryBody C M Ω D N g H S τ R E L P' V F J Q W A)
    (x₀ : Value C D) : IsElementaryGraph C D N g := by
  have ho := B.omega
  have ht := B.tags
  subst Ω
  subst τ
  let BS : CompleteBook C M D E L P' S R := ⟨B.nodes,B.declarations,B.source⟩
  let BT : CompleteBook C M N F J Q S R := ⟨B.nodes,B.declarations,B.target⟩
  let e := graphMap C B.graph
  have he := graphMap_edge C B.graph
  exact ⟨B.graph,e,he,elementary_of_checked_compare M (coding C M BS V) (coding C M BT W)
    B.sourceTruth B.targetTruth (fun _ => rfl) e A B.agreement
      (fun ν => covers_finite C M B.source.pool B.target.pool B.correlation e he x₀ ν)⟩


theorem exact_body_exists (h : IsElementaryGraph C D N g) :
    ∃ H S E L P' V F J Q W A : GroundType C, ∃ R : Fin 5 → GroundType C,
      ElementaryBody C M (omegaObj C M) D N g H S (canonicalTags C M) R
        E L P' V F J Q W A := by
  obtain ⟨hg,e,he,helm⟩ := h
  obtain ⟨H,S,R,hH,hS,hR⟩ := exists_syntax_declaration_book C M
  let Ω := omegaObj C M
  let z := atom C M 0
  obtain ⟨E,L,P',hBS⟩ := exists_assignment_book C M Ω D z
  obtain ⟨F,J,Q,hBT⟩ := exists_assignment_book C M Ω N z
  let BS : CompleteBook C M D E L P' S R := ⟨hS,hR,hBS⟩
  let BT : CompleteBook C M N F J Q S R := ⟨hS,hR,hBT⟩
  obtain ⟨V,hRS,hVS⟩ := exists_truth_for_book C M BS
  obtain ⟨W,hRT,hWT⟩ := exists_truth_for_book C M BT
  obtain ⟨A,hA⟩ := exists_correlation C M Ω D N E F g
  have markS : MarkedIn C V S E := by
    intro p hp
    obtain ⟨φ,r,eq⟩ := hVS _ hp
    exact ⟨node C M φ,(hS _).mpr ⟨φ,rfl⟩,r.val,r.property,eq⟩
  have markT : MarkedIn C W S F := by
    intro p hp
    obtain ⟨φ,r,eq⟩ := hWT _ hp
    exact ⟨node C M φ,(hS _).mpr ⟨φ,rfl⟩,r.val,r.property,eq⟩
  let S0 := slotsFrom C D E L P' V R
  let T0 := slotsFrom C N F J Q W R
  let AS := coding C M BS V
  let AT := coding C M BT W
  have mark_norm (T E : GroundType C) (hm : MarkedIn C T S E) (f r : GroundType C)
      (hp : Pair C T f r) : ∃ φ, node C M φ=f := by
    let p : GroundType C := ⟨_,rawPair_ground C M f.property r.property⟩
    obtain ⟨n,hn,t,_,eq⟩ := hm p hp
    have hfn : f=n := Subtype.ext (ZFSet.pair_injective eq).1
    obtain ⟨φ,hφ⟩ := (hS n).mp hn
    exact ⟨φ,hφ.symm.trans hfn.symm⟩
  have hmatch (r t : GroundType C) (hpair : Pair C A r t) :
      ∃ r' : Env C E, ∃ t' : Env C F, r'.val=r ∧ t'.val=t ∧
        ∀ i, TarskiAssignment.get C M hBT.pool t' i=e (TarskiAssignment.get C M hBS.pool r' i) := by
    let p : GroundType C := ⟨_,rawPair_ground C M r.property t.property⟩
    obtain ⟨r',hr,t',ht,hrp,_⟩ := (hA p).mp hpair
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_injective hrp
    have h₁' : r=r' := Subtype.ext h₁
    have h₂' : t=t' := Subtype.ext h₂
    let rr : Env C E := ⟨r',hr⟩
    let tt : Env C F := ⟨t',ht⟩
    have hh : Pair C A rr.val tt.val := by
      change Pair C A r' t'
      rw [← h₁',← h₂']
      exact hpair
    refine ⟨rr,tt,h₁'.symm,h₂'.symm,fun i => ?_⟩
    have hm := (correlated_iff_get C M hBS.pool hBT.pool hA rr tt).mp hh i
    exact Subtype.ext (Subtype.ext (hg.single _ _ _ hm (he _)))
  have hc : realize GroundMem compare ![V,W,A] :=
    checked_compare_of_elementary M AS AT hRS hRT (fun _ => rfl) e A
      (mark_norm V E markS) (mark_norm W F markT) hmatch helm
  exact ⟨H,S,E,L,P',V,F,J,Q,W,A,R,⟨hg,rfl,rfl,hH,hS,hR,hBS,hBT,hRS,hRT,markS,markT,hA,hc⟩⟩


def tagPositions (i : Fin 5) : Fin 21 := ⟨i.val+2,by omega⟩
def declarationPositions (i : Fin 5) : Fin 21 := ⟨i.val+7,by omega⟩

def elementarityBlock {n} (Ω D N g : Fin n) : Formula (n+21) :=
  elementaryBodyAt (oldSlot 21 Ω) (oldSlot 21 D) (oldSlot 21 N) (oldSlot 21 g)
    (newSlot 0) (newSlot 1) (fun i => newSlot (tagPositions i))
    (fun i => newSlot (declarationPositions i))
    (newSlot 12) (newSlot 13) (newSlot 14) (newSlot 15)
    (newSlot 16) (newSlot 17) (newSlot 18) (newSlot 19) (newSlot 20)

def elementaryAt {n} (Ω D N g : Fin n) : Formula n :=
  existBlock 21 (elementarityBlock Ω D N g)

theorem realize_elementarityBlock {n} (Ω D N g : Fin n) (ρ : Fin n → GroundType C)
    (ν : Fin 21 → GroundType C) :
    realize GroundMem (elementarityBlock Ω D N g) (appendEnv 21 ν ρ) ↔
      ElementaryBody C M (ρ Ω) (ρ D) (ρ N) (ρ g) (ν 0) (ν 1) (ν ∘ tagPositions)
        (ν ∘ declarationPositions) (ν 12) (ν 13) (ν 14) (ν 15) (ν 16) (ν 17)
        (ν 18) (ν 19) (ν 20) := by
  rw [elementarityBlock,realize_elementaryBodyAt C M]
  simp only [appendEnv_old,appendEnv_new]
  have ht : appendEnv 21 ν ρ ∘ (fun i => newSlot (tagPositions i)) = ν ∘ tagPositions := by
    funext i
    exact appendEnv_new ν ρ (tagPositions i)
  have hd : appendEnv 21 ν ρ ∘ (fun i => newSlot (declarationPositions i)) =
      ν ∘ declarationPositions := by
    funext i
    exact appendEnv_new ν ρ (declarationPositions i)
  rw [ht,hd]

include M in
theorem realize_elementaryAt {n} (Ω D N g : Fin n) (ρ : Fin n → GroundType C)
    (hΩ : (ρ Ω).val=Ordinal.omega0.{u}.toZFSet) (a₀ : Value C (ρ D)) :
    realize GroundMem (elementaryAt Ω D N g) ρ ↔ IsElementaryGraph C (ρ D) (ρ N) (ρ g) := by
  rw [elementaryAt,realize_existBlock C]
  constructor
  · rintro ⟨ν,h⟩
    exact elementary_of_body C M ((realize_elementarityBlock C M Ω D N g ρ ν).mp h) a₀
  · intro h
    obtain ⟨H,S,E,L,P',V,F,J,Q,W,A,R,hB⟩ := exact_body_exists C M h
    let tags := canonicalTags C M
    let ν : Fin 21 → GroundType C :=
      ![H,S,tags 0,tags 1,tags 2,tags 3,tags 4,R 0,R 1,R 2,R 3,R 4,
        E,L,P',V,F,J,Q,W,A]
    have ht : ν ∘ tagPositions=tags := by
      funext i
      fin_cases i <;> rfl
    have hr : ν ∘ declarationPositions=R := by
      funext i
      fin_cases i <;> rfl
    have hΩ' : ρ Ω=omegaObj C M := Subtype.ext hΩ
    refine ⟨ν,(realize_elementarityBlock C M Ω D N g ρ ν).mpr ?_⟩
    rw [ht,hr,hΩ']
    exact hB

#print axioms KYGroundModel.TarskiElementarity.realize_elementaryAt

end
end KYGroundModel.TarskiElementarity
