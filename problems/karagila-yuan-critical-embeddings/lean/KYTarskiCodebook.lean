import KYTarskiAssignmentBook

/-! Assemble the exact ordinary syntax and assignment books, then obtain
literal internal truth tables by the checked local certificate construction. -/

namespace KYGroundModel.TarskiCodebook

open GroundDischarge GroundHS GroundOrbit TarskiCertificate TarskiSyntax
  TarskiAssignment TarskiFormation KaragilaYuan.InternalLos
open scoped Classical
noncomputable section
universe u

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

include M in
theorem unaryTable_pair_iff {L S B tag : GroundType C} (h : UnaryTable C L S B tag)
    (f a : GroundType C) :
    Pair C L f a ↔ f.val∈S.val ∧ a.val∈B.val ∧ f.val=ZFSet.pair tag.val a.val := by
  let p : GroundType C := ⟨_,rawPair_ground C M f.property a.property⟩
  change p.val∈L.val ↔ _
  rw [h]
  constructor
  · rintro ⟨g,hg,b,hb,he,hgb⟩
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_injective he
    exact ⟨h₁.symm ▸ hg,h₂.symm ▸ hb,by rw [h₁,h₂]; exact hgb⟩
  · rintro ⟨hf,ha,he⟩
    exact ⟨f,hf,a,ha,rfl,he⟩

include M in
theorem binaryTable_triple_iff {L S B tag : GroundType C} (h : BinaryTable C L S B tag)
    (f a b : GroundType C) :
    Triple C L f a b ↔ f.val∈S.val ∧ a.val∈B.val ∧ b.val∈B.val ∧
      f.val=ZFSet.pair tag.val (ZFSet.pair a.val b.val) := by
  let p : GroundType C := ⟨_,rawPair_ground C M f.property
    (rawPair_ground C M a.property b.property)⟩
  change p.val∈L.val ↔ _
  rw [h]
  constructor
  · rintro ⟨g,hg,i,hi,j,hj,he,hgij⟩
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_injective he
    obtain ⟨h₃,h₄⟩ := ZFSet.pair_injective h₂
    exact ⟨h₁.symm ▸ hg,h₃.symm ▸ hi,h₄.symm ▸ hj,by rw [h₁,h₃,h₄]; exact hgij⟩
  · rintro ⟨hf,ha,hb,he⟩
    exact ⟨f,hf,a,ha,b,hb,rfl,he⟩

abbrev slotsFrom (D E L P V : GroundType C) (R : Fin 5 → GroundType C) :
    Fin 10 → GroundType C :=
  ![D,E,L,P,V,R 0,R 1,R 2,R 3,R 4]

variable {D E L P' V S : GroundType C} {R : Fin 5 → GroundType C}

structure CompleteBook (D E L P' S : GroundType C) (R : Fin 5 → GroundType C) : Prop where
  nodes : ∀ f : GroundType C, f.val∈S.val ↔ ∃ a : Expr, f=node C M a
  syntaxData : Declarations C (omegaObj C M) S (canonicalTags C M) R
  assgn : AssignmentBook C (omegaObj C M) D (atom C M 0) E L P'

def coding (B : CompleteBook C M D E L P' S R) (V : GroundType C) :
    Coding C (slotsFrom C D E L P' V R) := by
  have hn (a : Expr) : (node C M a).val∈S.val := (B.nodes _).mpr ⟨a,rfl⟩
  refine {
    node := node C M
    numeral := atom C M
    get := TarskiAssignment.get C M B.assgn.pool
    push := push C M B.assgn.pool
    get_zero := ?_
    get_succ := ?_
    lookup := ?_
    extend := ?_
    eqDecl := ?_
    memDecl := ?_
    notDecl := ?_
    andDecl := ?_
    exDecl := ?_ }
  · intro a r
    exact ((prepend_iff_get C M B.assgn.pool r _ a).mp
      ((push_spec C M B.assgn.pool a r _).mpr rfl)).1
  · intro a r n
    exact ((prepend_iff_get C M B.assgn.pool r _ a).mp
      ((push_spec C M B.assgn.pool a r _).mpr rfl)).2 n
  · exact lookup_identifies_get C M B.assgn
  · exact push_identifies_prepend C M B.assgn
  · intro i j
    exact (binaryTable_triple_iff C M B.syntaxData.eq _ _ _).mpr
      ⟨hn (.eq i j),naturalCode_mem_omega i,naturalCode_mem_omega j,rfl⟩
  · intro i j
    exact (binaryTable_triple_iff C M B.syntaxData.mem _ _ _).mpr
      ⟨hn (.mem i j),naturalCode_mem_omega i,naturalCode_mem_omega j,rfl⟩
  · intro a
    exact (unaryTable_pair_iff C M B.syntaxData.neg _ _).mpr ⟨hn (.neg a),hn a,rfl⟩
  · intro a b
    exact (binaryTable_triple_iff C M B.syntaxData.and _ _ _).mpr ⟨hn (.conj a b),hn a,hn b,rfl⟩
  · intro a
    exact (unaryTable_pair_iff C M B.syntaxData.ex _ _).mpr ⟨hn (.ex a),hn a,rfl⟩

def as_syntax_exact (B : CompleteBook C M D E L P' S R) (V : GroundType C) :
    SyntaxExact C (coding C M B V) := by
  refine {
    nodes := S
    node_mem := B.nodes
    injective := node_injective C M
    eq := ?_
    mem := ?_
    neg := ?_
    conj := ?_
    ex := ?_ }
  · intro f i j h
    obtain ⟨_,hi,hj,he⟩ := (binaryTable_triple_iff C M B.syntaxData.eq f i j).mp h
    obtain ⟨k,hk⟩ := exists_naturalCode hi
    obtain ⟨l,hl⟩ := exists_naturalCode hj
    refine ⟨k,l,Subtype.ext ?_,Subtype.ext hk,Subtype.ext hl⟩
    rw [he,hk,hl]
    rfl
  · intro f i j h
    obtain ⟨_,hi,hj,he⟩ := (binaryTable_triple_iff C M B.syntaxData.mem f i j).mp h
    obtain ⟨k,hk⟩ := exists_naturalCode hi
    obtain ⟨l,hl⟩ := exists_naturalCode hj
    refine ⟨k,l,Subtype.ext ?_,Subtype.ext hk,Subtype.ext hl⟩
    rw [he,hk,hl]
    rfl
  · intro f a h
    obtain ⟨_,ha,he⟩ := (unaryTable_pair_iff C M B.syntaxData.neg f a).mp h
    obtain ⟨b,rfl⟩ := (B.nodes a).mp ha
    exact ⟨b,Subtype.ext he,rfl⟩
  · intro f a b h
    obtain ⟨_,ha,hb,he⟩ := (binaryTable_triple_iff C M B.syntaxData.and f a b).mp h
    obtain ⟨x,rfl⟩ := (B.nodes a).mp ha
    obtain ⟨y,rfl⟩ := (B.nodes b).mp hb
    exact ⟨x,y,Subtype.ext he,rfl,rfl⟩
  · intro f a h
    obtain ⟨_,ha,he⟩ := (unaryTable_pair_iff C M B.syntaxData.ex f a).mp h
    obtain ⟨b,rfl⟩ := (B.nodes a).mp ha
    exact ⟨b,Subtype.ext he,rfl⟩

theorem exists_complete_book (D : GroundType C) :
    ∃ H S E L P' : GroundType C, ∃ R : Fin 5 → GroundType C,
      InternalHierarchy.Stage C (omegaObj C M) H ∧ CompleteBook C M D E L P' S R := by
  obtain ⟨H,S,R,hH,hS,hR⟩ := exists_syntax_declaration_book C M
  obtain ⟨E,L,P',hA⟩ := exists_assignment_book C M (omegaObj C M) D (atom C M 0)
  exact ⟨H,S,E,L,P',R,hH,⟨hS,hR,hA⟩⟩

/-- Every checked exact ordinary codebook has an actual internally
formed full truth table. Its rows contain only true node/environment pairs. -/
theorem exists_truth_for_book (B : CompleteBook C M D E L P' S R) :
    ∃ m : GroundType C, Rules C (slotsFrom C D E L P' m R) ∧
      (∀ p : ZFSet.{u}, p∈m.val →
        ∃ (φ : Expr) (r : Env C E), p=ZFSet.pair (node C M φ).val r.val.val) := by
  let V : GroundType C := ⟨∅,empty_ground C M⟩
  obtain ⟨m,hR,hm⟩ := exists_global_certificate C M (coding C M B V) (as_syntax_exact C M B V)
  refine ⟨m,?_⟩
  refine ⟨hR,fun p hp => ?_⟩
  obtain ⟨φ,r,he,_⟩ := (hm p).mp hp
  exact ⟨φ,r,he⟩

#print axioms KYGroundModel.TarskiCodebook.exists_complete_book
#print axioms KYGroundModel.TarskiCodebook.exists_truth_for_book

end
end KYGroundModel.TarskiCodebook
