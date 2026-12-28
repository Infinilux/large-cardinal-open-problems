import KYSyntacticCodedOrdinal
import KYSyntacticOwnedInjection

/-! The max-lex order on the actual internal ordinal square. Even
for an externally ill-founded model, each owned nonempty subset
has a minimum, by three owned projections and internal Foundation. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1300000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def MaxPair (a b m : A) : Prop :=
  (m=a ∧ (b=a ∨ R b a)) ∨ (m=b ∧ (a=b ∨ R a b))

def maxPairAt {n} (a b m : Fin n) : Formula n :=
  Axioms.disj ((Formula.eq m a).and (Axioms.disj (.eq b a) (.mem b a)))
    ((Formula.eq m b).and (Axioms.disj (.eq a b) (.mem a b)))

theorem realize_maxPairAt {n} (a b m : Fin n) (env : Fin n → A) :
    realize R (maxPairAt a b m) env ↔ MaxPair R (env a) (env b) (env m) := by
  simp only [maxPairAt,MaxPair,Axioms.realize_disj,realize]

def LexTriple (m a b n c d : A) : Prop :=
  R m n ∨ m=n ∧ (R a c ∨ a=c ∧ R b d)

def lexTripleAt {n} (m a b k c d : Fin n) : Formula n :=
  Axioms.disj (.mem m k) ((Formula.eq m k).and
    (Axioms.disj (.mem a c) ((Formula.eq a c).and (.mem b d))))

theorem realize_lexTripleAt {n} (m a b k c d : Fin n) (env : Fin n → A) :
    realize R (lexTripleAt m a b k c d) env ↔
      LexTriple R (env m) (env a) (env b) (env k) (env c) (env d) := by
  simp only [lexTripleAt,LexTriple,Axioms.realize_disj,realize]

def SquareLess (x y : A) : Prop :=
  ∃ a b c d m n, x=pair R M a b ∧ y=pair R M c d ∧
    MaxPair R a b m ∧ MaxPair R c d n ∧ LexTriple R m a b n c d

def squareLessAt {n} (x y : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (.ex (.ex
    ((pairAt x.succ.succ.succ.succ.succ.succ 5 4).and
    ((pairAt y.succ.succ.succ.succ.succ.succ 3 2).and
    ((maxPairAt 5 4 1).and ((maxPairAt 3 2 0).and (lexTripleAt 1 5 4 0 3 2))))))))))

theorem realize_squareLessAt {n} (x y : Fin n) (env : Fin n → A) :
    realize R (squareLessAt x y) env ↔ SquareLess R M (env x) (env y) := by
  simp only [squareLessAt,SquareLess,realize,realize_pairAt_any R M,
    realize_maxPairAt R,realize_lexTripleAt R]
  rfl

theorem max_pair_exists {k a b : A} (hk : CodedOrdinal R k)
    (ha : R a k) (hb : R b k) : ∃ m, R m k ∧ MaxPair R a b m := by
  rcases hk.2 a b ha hb with e|e|e
  · exact ⟨a,ha,Or.inl ⟨rfl,Or.inl e.symm⟩⟩
  · exact ⟨b,hb,Or.inr ⟨rfl,Or.inr e⟩⟩
  · exact ⟨a,ha,Or.inl ⟨rfl,Or.inr e⟩⟩

theorem max_pair_mem {k a b m : A} (h : MaxPair R a b m)
    (ha : R a k) (hb : R b k) : R m k := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ha
  · exact hb

include M in
theorem max_pair_unique {k a b m n : A}
    (ha : R a k) (hb : R b k) (hm : MaxPair R a b m) (hn : MaxPair R a b n) :
    m=n := by
  rcases hm with ⟨rfl,hm⟩|⟨rfl,hm⟩ <;>
    rcases hn with ⟨rfl,hn⟩|⟨rfl,hn⟩
  · rfl
  · rcases hm with e|hba
    · exact e.symm
    · rcases hn with e|hab
      · exact e
      · exact (setWF_noSwap R M (membership_setWF R M k) ha hb hab hba).elim
  · rcases hm with e|hab
    · exact e.symm
    · rcases hn with e|hba
      · exact e
      · exact (setWF_noSwap R M (membership_setWF R M k) ha hb hab hba).elim
  · rfl

theorem square_less_code (k : A) :
    ∃ rel, ∀ x y, ordEdge R M rel x y ↔
      R x (product R M k k) ∧ R y (product R M k k) ∧ SquareLess R M x y := by
  let φ : Formula 1 := .ex (.ex ((pairAt 2 1 0).and (squareLessAt 1 0)))
  have hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ SquareLess R M x y) :=
    ⟨0,φ,Fin.elim0,by
      intro p
      simp only [φ,realize,realize_pairAt_any R M,realize_squareLessAt R M]
      rfl⟩
  obtain ⟨rel,hrel,_⟩ := owned_graph_trace R M _ _ _ hφ
  exact ⟨rel,hrel⟩

theorem square_less_linear {k rel : A} (hk : CodedOrdinal R k)
    (hrel : ∀ x y, ordEdge R M rel x y ↔
      R x (product R M k k) ∧ R y (product R M k k) ∧ SquareLess R M x y) :
    OrderLinear R M (product R M k k) rel := by
  intro x y hx hy
  obtain ⟨a,b,ha,hb,eqx⟩ := (mem_product R M _ _ _).1 hx
  obtain ⟨c,d,hc,hd,eqy⟩ := (mem_product R M _ _ _).1 hy
  obtain ⟨m,hm,hMax⟩ := max_pair_exists R hk ha hb
  obtain ⟨n,hn,hMax'⟩ := max_pair_exists R hk hc hd
  have forward (h : LexTriple R m a b n c d) :
      x=y ∨ ordEdge R M rel x y ∨ ordEdge R M rel y x :=
    Or.inr (Or.inl ((hrel _ _).2 ⟨hx,hy,a,b,c,d,m,n,eqx,eqy,hMax,hMax',h⟩))
  have backward (h : LexTriple R n c d m a b) :
      x=y ∨ ordEdge R M rel x y ∨ ordEdge R M rel y x :=
    Or.inr (Or.inr ((hrel _ _).2 ⟨hy,hx,c,d,a,b,n,m,eqy,eqx,hMax',hMax,h⟩))
  rcases hk.2 m n hm hn with e|e|e
  · rcases hk.2 a c ha hc with e'|e'|e'
    · rcases hk.2 b d hb hd with e''|e''|e''
      · exact Or.inl (eqx.trans ((congrArg₂ (pair R M) e' e'').trans eqy.symm))
      · exact forward (Or.inr ⟨e,Or.inr ⟨e',e''⟩⟩)
      · exact backward (Or.inr ⟨e.symm,Or.inr ⟨e'.symm,e''⟩⟩)
    · exact forward (Or.inr ⟨e,Or.inl e'⟩)
    · exact backward (Or.inr ⟨e.symm,Or.inl e'⟩)
  · exact forward (Or.inl e)
  · exact backward (Or.inl e)

include M in
private theorem projection_min {k : A} (P : A → Prop) (hP : Def R P)
    (h : ∃ x, R x k ∧ P x) : ∃ x, R x k ∧ P x ∧ ∀ y, R y k → P y → ¬ R y x := by
  let C := sep R M k hP
  have hC (x : A) : R x C ↔ R x k ∧ P x := mem_sep R M _ _ _
  obtain ⟨x,hx,hxmin⟩ := membership_setWF R M k C (fun z hz => ((hC z).1 hz).1)
    (by obtain ⟨z,hz,hPz⟩ := h; exact ⟨z,(hC z).2 ⟨hz,hPz⟩⟩)
  exact ⟨x,((hC x).1 hx).1,((hC x).1 hx).2,fun y hy hp => hxmin y ((hC y).2 ⟨hy,hp⟩)⟩

theorem square_less_setWF {k rel : A} (hk : CodedOrdinal R k)
    (hrel : ∀ x y, ordEdge R M rel x y ↔
      R x (product R M k k) ∧ R y (product R M k k) ∧ SquareLess R M x y) :
    SetWF R (product R M k k) (ordEdge R M rel) := by
  intro S hS hNon
  obtain ⟨x,hx⟩ := hNon
  obtain ⟨a,b,ha,hb,rfl⟩ := (mem_product R M _ _ _).1 (hS _ hx)
  obtain ⟨m₀,hm₀,hmax₀⟩ := max_pair_exists R hk ha hb
  let P m := ∃ a b, R (pair R M a b) S ∧ MaxPair R a b m
  let φ : Formula 2 := .ex (.ex ((pairMemAt 3 1 0).and (maxPairAt 1 0 2)))
  have hφ : Def R P := ⟨1,φ,![S],by
    intro m
    simp only [φ,P,realize,realize_pairMemAt_any R M,realize_maxPairAt R]
    rfl⟩
  obtain ⟨m,hm,⟨a₀,b₀,hS₀,hmax₁⟩,hmmin⟩ :=
    projection_min R M P hφ ⟨m₀,hm₀,a,b,hx,hmax₀⟩
  let Q a := ∃ b, R (pair R M a b) S ∧ MaxPair R a b m
  let ψ : Formula 3 := .ex ((pairMemAt 2 1 0).and (maxPairAt 1 0 3))
  have hψ : Def R Q := ⟨2,ψ,![S,m],by
    intro a
    simp only [ψ,Q,realize,realize_pairMemAt_any R M,realize_maxPairAt R]
    rfl⟩
  have ha₀ := ((pair_mem_product R M _ _ _ _).1 (hS _ hS₀)).1
  obtain ⟨a₁,ha₁,⟨b₁,hS₁,hmax₂⟩,hamin⟩ :=
    projection_min R M Q hψ ⟨a₀,ha₀,b₀,hS₀,hmax₁⟩
  let T b := R (pair R M a₁ b) S ∧ MaxPair R a₁ b m
  let χ : Formula 4 := (pairMemAt 1 2 0).and (maxPairAt 2 0 3)
  have hχ : Def R T := ⟨3,χ,![S,a₁,m],by
    intro b
    simp only [χ,T,realize,realize_pairMemAt_any R M,realize_maxPairAt R]
    rfl⟩
  have hb₁ := ((pair_mem_product R M _ _ _ _).1 (hS _ hS₁)).2
  obtain ⟨b₂,hb₂,⟨hS₂,hmax₃⟩,hbmin⟩ :=
    projection_min R M T hχ ⟨b₁,hb₁,hS₁,hmax₂⟩
  refine ⟨pair R M a₁ b₂,hS₂,fun y hy e => ?_⟩
  obtain ⟨_,_,c,d,a₂,b₃,n,m',eqy,eqx,hcn,ham',hlt⟩ := (hrel _ _).1 e
  obtain ⟨rfl,rfl⟩ := pair_inj R M eqx
  have em := max_pair_unique R M ha₁ hb₂ ham' hmax₃
  subst m'
  have hy' : R (pair R M c d) S := eqy ▸ hy
  obtain ⟨hc,hd⟩ := (pair_mem_product R M _ _ _ _).1 (hS _ hy')
  rcases hlt with hnm|⟨em,hleft|⟨ea,hright⟩⟩
  · exact hmmin n (max_pair_mem R hcn hc hd) ⟨c,d,hy',hcn⟩ hnm
  · subst n
    exact hamin c hc ⟨d,hy',hcn⟩ hleft
  · subst n c
    exact hbmin d hd ⟨hy',hcn⟩ hright

theorem square_less_window {k rel x : A}
    (hk : CodedOrdinal R k) (hx : R x (product R M k k))
    (hrel : ∀ x y, ordEdge R M rel x y ↔
      R x (product R M k k) ∧ R y (product R M k k) ∧ SquareLess R M x y) :
    ∃ m, R m k ∧ ∀ y, ordEdge R M rel y x →
      R y (product R M (InternalOmega.succ R M m) (InternalOmega.succ R M m)) := by
  obtain ⟨a,b,ha,hb,eqx⟩ := (mem_product R M _ _ _).1 hx
  obtain ⟨m,hm,hmax⟩ := max_pair_exists R hk ha hb
  refine ⟨m,hm,fun y hy => ?_⟩
  obtain ⟨_,_,c,d,a',b',n,m',eqy,eqx',hcn,hab,hlt⟩ := (hrel _ _).1 hy
  obtain ⟨eq₁,eq₂⟩ := pair_inj R M (eqx.symm.trans eqx')
  subst a' b'
  have em := max_pair_unique R M ha hb hab hmax
  subst m'
  rw [eqy]
  have hnm : n=m ∨ R n m := hlt.elim Or.inr (fun h => Or.inl h.1)
  have hit (z : A) (hle : z=n ∨ R z n) : R z (InternalOmega.succ R M m) := by
    apply (InternalOmega.mem_succ R M _ _).2
    rcases hnm with rfl|h_nm
    · exact hle
    · rcases hle with rfl|h_zn
      · exact Or.inr h_nm
      · exact Or.inr ((CodedOrdinal.member R M hk hm).1 _ _ h_zn h_nm)
  refine (pair_mem_product R M _ _ _ _).2 ?_
  rcases hcn with ⟨rfl,hle⟩|⟨rfl,hle⟩
  · exact ⟨hit _ (Or.inl rfl),hit _ hle⟩
  · exact ⟨hit _ hle,hit _ (Or.inl rfl)⟩

#print axioms square_less_setWF
#print axioms square_less_window
end KaragilaYuan.SyntacticForcingModel.InternalZF
