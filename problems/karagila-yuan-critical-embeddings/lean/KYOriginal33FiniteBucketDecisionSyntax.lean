import KYOriginal33FiniteLabelRank
import KYOriginal33BucketCover

namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open UltrapowerSentence (boundedEx)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def BucketSet (a D G B : A) : Prop :=
  ∀ x, R x B ↔ R x a ∧ ∃ i, R i D ∧ ordEdge R M G i x

def BucketValue (a D G F n y : A) : Prop :=
  ∃ B x, BucketSet R M a D G B ∧ R x B ∧
    FiniteLabelRank R M D G B x n ∧ ordEdge R M F x y

def bucketSetAt {n} (a D G B : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 B.succ)
    ((Formula.mem 0 a.succ).and (boundedEx D.succ (pairMemAt G.succ.succ 0 1))))

theorem realize_bucketSetAt {n} (a D G B : Fin n) (env : Fin n → A) :
    realize R (bucketSetAt a D G B) env ↔ BucketSet R M (env a) (env D) (env G) (env B) := by
  simp only [bucketSetAt,BucketSet,Axioms.realize_all,Axioms.realize_equiv,
    realize,realize_model_boundedEx R,realize_pairMemAt_any R M]
  rfl

def bucketValueAt {n} (a D G F k y : Fin n) : Formula n :=
  .ex (.ex ((bucketSetAt a.succ.succ D.succ.succ G.succ.succ 1).and
    ((Formula.mem 0 1).and
      ((finiteLabelRankAt D.succ.succ G.succ.succ 1 0 k.succ.succ).and
        (pairMemAt F.succ.succ 0 y.succ.succ)))))

theorem realize_bucketValueAt {n} (a D G F k y : Fin n) (env : Fin n → A) :
    realize R (bucketValueAt a D G F k y) env ↔
      BucketValue R M (env a) (env D) (env G) (env F) (env k) (env y) := by
  simp only [bucketValueAt,BucketValue,realize,realize_bucketSetAt R M,
    realize_finiteLabelRankAt R M,realize_pairMemAt_any R M]
  rfl

theorem bucketSet_exists (a D G : A) : ∃ B, BucketSet R M a D G B := by
  exact sepExists R M a ⟨2,boundedEx 1 (pairMemAt 3 0 1),![D,G],fun x => by
    simp only [realize_model_boundedEx R,realize_pairMemAt_any R M]; rfl⟩

theorem BucketValue.unique {a D G F n y z : A}
    (hD : CodedOrdinal R D)
    (sG : ∀ i x y, ordEdge R M G i x → ordEdge R M G i y → x=y)
    (sF : ∀ i x y, ordEdge R M F i x → ordEdge R M F i y → x=y)
    (hy : BucketValue R M a D G F n y) (hz : BucketValue R M a D G F n z) : y=z := by
  obtain ⟨B,x,hB,hx,hrx,he⟩ := hy
  obtain ⟨B',x',hB',hx',hrx',he'⟩ := hz
  have eq := ext R M B' B (fun p => (hB' p).trans (hB p).symm)
  subst B'
  have ex := finite_label_rank_one R M hD sG hx hx' hrx hrx'
  exact sF x y z he (ex.symm ▸ he')

theorem exists_bucketValue {a D G F x y : A}
    (hD : CodedOrdinal R D)
    (sG : ∀ i x y, ordEdge R M G i x → ordEdge R M G i y → x=y)
    (noω : ¬∃ f, CodedInjection R M (InternalOmega.omega R M) a f)
    (hx : R x a) (read : ∃ i, R i D ∧ ordEdge R M G i x) (he : ordEdge R M F x y) :
    ∃ n, R n (InternalOmega.omega R M) ∧ BucketValue R M a D G F n y := by
  obtain ⟨B,hB⟩ := bucketSet_exists R M a D G
  have noB : ¬∃ f, CodedInjection R M (InternalOmega.omega R M) B f := by
    rintro ⟨f,hf⟩
    exact noω ⟨f,hf.sub_codomain R M (fun t ht => ((hB t).1 ht).1)⟩
  obtain ⟨n,hn,hr⟩ := exists_finite_label_rank R M hD sG
    (fun t ht => ((hB t).1 ht).2) noB ((hB x).2 ⟨hx,read⟩)
  exact ⟨n,hn,B,x,hB,(hB x).2 ⟨hx,read⟩,hr,he⟩

#print axioms exists_bucketValue
#print axioms BucketValue.unique
end KaragilaYuan.SyntacticForcingModel.InternalZF
