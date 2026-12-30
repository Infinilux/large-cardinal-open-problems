import KYPortableCohenRows
import KYPortableCohenFreshPool
import KYFiniteOrbitReplacement

set_option Elab.async false
set_option maxHeartbeats 3750000

/-! Different internal natural blocks at one coordinate are actually
disjoint in W. The only condition-set input beyond local smallness is
the literal two-bit condition and genuine compatible union. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableCheck PortableMove
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def differentWrites (a n m ξ ζ δ one zero : A) : A :=
  upair R M (tuple R M a n ξ δ one) (tuple R M a m ζ δ zero)

theorem agrees_differentWrites {a n m ξ ζ δ one zero p : A}
    (fresh : FreshColumn R M p a δ) :
    Agrees R M p (differentWrites R M a n m ξ ζ δ one zero) := by
  intro s k i d b b' hb hb'
  rcases (mem_upair R M _ _ _).mp hb' with he|he <;>
    obtain ⟨es,ek,ei,ed,_⟩ := tuple_inj R M he <;> subst s <;> subst k <;> subst i <;> subst d <;>
    exact (fresh _ _ _ hb).elim

theorem opposite_blocks_atom_apart {Q L top a n m one zero ξ ζ x y p δ : A} (Z : Tags (A:=A))
    (ht : R top Q) (htop : ∀ q, R q Q → le R q top)
    (hP : ConditionsFunctional R M Q) (distinct : one≠zero)
    (hx : RowName R M Q L top a n ξ one x) (hy : RowName R M Q L top a m ζ one y)
    (hp : R p Q) (hδ : R δ L)
    (positive : R (tuple R M a n ξ δ one) p) (negative : R (tuple R M a m ζ δ zero) p) :
    ¬ Atom R M Q Z p x y Z.eq := by
  intro hEq
  obtain ⟨ck,hck⟩ := exists_check R M top δ
  have hEntry := (row_entry R M hx p ck).mpr ⟨hp,δ,hδ,positive,hck⟩
  obtain ⟨D,T,hD,hxD,hyD,hT,hE⟩ := hEq
  have hckD := hD x hxD ck ⟨p,hp,hEntry⟩
  have hEqRows := (equality_unfold R M Q D Z hT hxD hyD hp).mp hE
  have hm := hEqRows.1 p hp ck hEntry p hp (fun _ h => h) (fun _ h => h)
  obtain ⟨q,hq,hqp,r,hr,u,hu,hqr,hC⟩ :=
    (membership_unfold R M Q D Z hT hckD hyD hp).mp hm p hp (fun _ h => h)
  obtain ⟨_,δ',_,pos,hCheck⟩ := (row_entry R M hy r u).mp hu
  have huD := hD y hyD u ⟨r,hr,hu⟩
  have he : δ=δ' := atom_eq_check R M Z ht htop hck hCheck hq
    ((atom_read R M Q D Z hD hT hckD huD hq
      ((mem_tagSet R M Z Z.eq).mpr (.inl rfl))).mpr hC)
  exact distinct (hP q hq a m ζ δ one zero (he.symm ▸ hqr _ pos) (hqp _ negative))

variable (Q C D top G I Inc Act one zero Ω i₀ : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
variable (S : FamilyActions R M Q C D top G I Inc Act one Ω i₀)
local notation "ck" => literalCheck R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed
local notation "fam" => literalGlobalFamily R M Q C D top G I Inc Act one Ω i₀ S
local notation "localFam" => literalLocalFamily R M Q C D top G I Inc Act one Ω i₀ S
local notation "block" => blockAt R M Q C D top G I Inc Act one Ω i₀ S

structure DifferentBlockPool (a L : A) where
  cardinal : CodedInitial R M L
  size : ∀ p, R p Q → StageSize R M p a L
  merge : CompatibleMerge R M Q
  fn : ConditionsFunctional R M Q
  bitDiff : one≠zero
  writes : ∀ n m ξ ζ δ, R n Ω → R m Ω → n≠m → R ξ L → R ζ L → R δ L →
    R (differentWrites R M a n m ξ ζ δ one zero) Q

theorem literal_different_rows (a L : A) (hL : Edge R C a L)
    (pool : DifferentBlockPool R M Q one zero Ω a L)
    (n m : {v : A // R v Ω}) (hne : n.val≠m.val)
    (ξ ζ : {v : A // R v L})
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y) :
    classOf B₀ F hF (literalRow R M Q L top G I Inc Act a n.val one
      (S.rows a L hL n.val n.property).1 (S.rows a L hL n.val n.property).2 ξ) ≠
    classOf B₀ F hF (literalRow R M Q L top G I Inc Act a m.val one
      (S.rows a L hL m.val m.property).1 (S.rows a L hL m.val m.property).2 ζ) := by
  let sr := S.rows a L hL n.val n.property
  let tr := S.rows a L hL m.val m.property
  let x := literalRow R M Q L top G I Inc Act a n.val one sr.1 sr.2 ξ
  let y := literalRow R M Q L top G I Inc Act a m.val one tr.1 tr.2 ζ
  have hX := literalRow_exact R M Q L top G I Inc Act a n.val one sr.1 sr.2 ξ
  have hY := literalRow_exact R M Q L top G I Inc Act a m.val one tr.1 tr.2 ζ
  let Pred (p : A) := ∃ δ, R δ L ∧ R (tuple R M a n.val ξ.val δ one) p ∧
    R (tuple R M a m.val ζ.val δ zero) p
  let φ : Def R Pred :=
    ⟨9,.ex ((Formula.mem 0 2).and ((PriorEastonConditions.hasTupleAt 1 3 4 5 0 6).and
      (PriorEastonConditions.hasTupleAt 1 3 7 8 0 9))),
      ![L,a,n.val,ξ.val,one,m.val,ζ.val,zero,zero],
      fun p => by simp only [Pred,realize,realize_hasTupleAt R M]; rfl⟩
  let Y := InternalZF.sep R M Q φ
  have read (p : A) : R p Y ↔ R p Q ∧ Pred p := mem_sep R M Q φ p
  have dense (p : P₀) : ∃ q≤p, R q.val Y := by
    obtain ⟨δ,hδ,fδ⟩ := StageSize.fresh_column R M (pool.size p.val p.property) pool.cardinal
    let w := differentWrites R M a n.val m.val ξ.val ζ.val δ one zero
    have hw := pool.writes n.val m.val ξ.val ζ.val δ n.property m.property hne ξ.property ζ.property hδ
    let q := union R M p.val w
    have hq : R q Q := pool.merge p.val w p.property hw (agrees_differentWrites R M fδ)
    let qq : P₀ := ⟨q,hq⟩
    have leQ : qq≤p := (code_below R nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,z₀] qq p).mpr
      (fun v hv => (mem_union R M p.val w v).mpr (.inl hv))
    exact ⟨qq,leQ,(read q).mpr ⟨hq,δ,hδ,
      (mem_union R M p.val w _).mpr (.inr ((mem_upair R M _ _ _).mpr (.inl rfl))),
      (mem_union R M p.val w _).mpr (.inr ((mem_upair R M _ _ _).mpr (.inr rfl)))⟩⟩
  intro he
  obtain ⟨p,hp,hEq⟩ := (classOf_eq B₀ F hF x y).mp he
  obtain ⟨q,hq,hYq⟩ := meet Y dense
  obtain ⟨_,δ,hδ,pos,neg⟩ := (read q.val).mp hYq
  obtain ⟨r,_,hrp,hrq⟩ := hF.directed hp hq
  have hle := (code_below R nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,z₀] r q).mp hrq
  exact opposite_blocks_atom_apart R M (canonicalTags R M) S.topCondition S.topLargest pool.fn
    pool.bitDiff hX hY r.property hδ (hle _ pos) (hle _ neg)
    ((code_eq R M nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,z₀] r x y).mp ((B₀).eqMono hrp hEq))

theorem literalGlobalFamily_disjointBlocks
    (pool : ∀ a L, Edge R C a L → DifferentBlockPool R M Q one zero Ω a L)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B₀ F hF)) :
    DisjointBlocks (genericMem B₀ F hF) (classOf B₀ F hF (ck D)) (classOf B₀ F hF (fam)) := by
  let val := classOf B₀ F hF
  intro x _ loc hLoc i j b c hb hc hne y hy hy'
  obtain ⟨a,L,hL,_,eLoc⟩ := (literalGlobalFamily_eval_edge R M Q C D top G I Inc Act one Ω i₀ S F hF meet W x loc).mp hLoc
  have read := literalLocalFamily_eval_edge R M Q C D top G I Inc Act one Ω i₀ S a L hL F hF meet W
  obtain ⟨n,ei,eb⟩ := (read i b).mp (eLoc ▸ hb)
  obtain ⟨m,ej,ec⟩ := (read j c).mp (eLoc ▸ hc)
  have hnm : n.val≠m.val := by
    intro e
    exact hne (ei.trans ((congrArg (fun t => val (ck t)) e).trans ej.symm))
  let sr := S.rows a L hL n.val n.property
  let tr := S.rows a L hL m.val m.property
  have hbY : genericMem B₀ F hF y (val (block a L hL n)) := by
    change b=val (block a L hL n) at eb
    exact eb ▸ hy
  have hcY : genericMem B₀ F hF y (val (block a L hL m)) := by
    change c=val (block a L hL m) at ec
    exact ec ▸ hy'
  obtain ⟨ξ,hξ⟩ := (literalBlock_eval_members R M Q L top G I Inc Act a n.val one sr.1 sr.2 F hF meet y).mp hbY
  obtain ⟨ζ,hζ⟩ := (literalBlock_eval_members R M Q L top G I Inc Act a m.val one tr.1 tr.2 F hF meet y).mp hcY
  exact literal_different_rows R M Q C D top G I Inc Act one zero Ω i₀ S a L hL (pool a L hL)
    n m hnm ξ ζ F hF meet (hξ.symm.trans hζ)

#print axioms literalGlobalFamily_disjointBlocks
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
