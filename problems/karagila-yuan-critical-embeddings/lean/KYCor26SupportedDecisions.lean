import KYCor26SupportDense
import KYCor26CheckedPartition
import KYPortableBucketSequenceValue

/-! An actual table of witnesses below a given condition, labelled by
the support of the witness. There is no need for a symmetric sequence
enumerating the supports themselves. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩
variable (ht : R top Q) (j₀ : A) (hj₀ : R j₀ I)
variable (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ fixedTop

def supportedForceAt {n} (q i m a t D : Fin n) (v : Fin 9 → Fin n) : Formula n :=
  .ex ((Formula.mem 0 D.succ).and
    ((PortableBucket.fixedAt (v 0).succ (v 4).succ (v 6).succ (v 7).succ (v 8).succ m.succ 0).and
      (.ex ((checkAt t.succ.succ i.succ.succ 0).and
        (compile nativeLanguage (pairMemAt (0 : Fin 3) 1 2) q.succ.succ
          ![a.succ.succ,0,1] (fun j => (v j).succ.succ))))))

theorem realize_supportedForceAt {n} (q i m a t D : Fin n) (v : Fin 9 → Fin n)
    (ρ : Fin n → A) (hv : ρ ∘ v=d) (p : P₀) (hp : ρ q=p.val)
    (b : A₀) (hb : ρ a=b.val) (hT : ρ t=top)
    (pool : PortableBucket.DescPool R M Q b.val (ρ D)) :
    realize R (supportedForceAt q i m a t D v) ρ ↔
      ∃ y : A₀, R y.val (ρ D) ∧ PortableBucket.Fixed R M Q G Inc Act z₀ (ρ m) y.val ∧
        Force B₀ (pairMemAt (0 : Fin 3) 1 2) p ![b,ck (ρ i),y] := by
  simp only [supportedForceAt,realize,PortableBucket.realize_fixedAt R M,realize_checkAt R]
  change (∃ y, R y (ρ D) ∧
    PortableBucket.Fixed R M (ρ (v 0)) (ρ (v 4)) (ρ (v 6)) (ρ (v 7)) (ρ (v 8)) (ρ m) y ∧
      ∃ c, Check R (ρ t) (ρ i) c ∧
        realize R (compile nativeLanguage (pairMemAt (0 : Fin 3) 1 2) q.succ.succ
          ![a.succ.succ,0,1] (fun j => (v j).succ.succ)) (extend c (extend y ρ))) ↔ _
  have ev (j : Fin 9) : ρ (v j)=d j := congrFun hv j
  rw [hT,ev 0,ev 4,ev 6,ev 7,ev 8]
  have check := literalCheck_exact R M Q G I Inc Act top ht j₀ hj₀ fixedTop (ρ i)
  have dc (y : A₀) := compile_correct R nativeLanguage d Laws
    (pairMemAt (0 : Fin 3) 1 2) q.succ.succ ![a.succ.succ,0,1]
    (fun j => (v j).succ.succ) (extend (ck (ρ i)).val (extend y.val ρ)) hv p hp
    (![b,ck (ρ i),y] : Fin 3 → A₀) (by intro j; fin_cases j; exact hb; rfl; rfl)
  constructor
  · rintro ⟨y,hy,hFix,c,hc,h⟩
    let Y : A₀ := ⟨y,(PortableSlice.native_iff_closedHS R M Q G I Inc Act y).2
      (PortableBucket.closedHS_of_descendant R M
        ((PortableSlice.native_iff_closedHS R M Q G I Inc Act b.val).1 b.property)
        ((pool y).1 hy))⟩
    rw [check_unique R M hc check] at h
    exact ⟨Y,hy,hFix,(dc Y).1 h⟩
  · rintro ⟨y,hy,hFix,h⟩
    exact ⟨y.val,hy,hFix,_,check,(dc y).2 h⟩

def incompatibleConditionAt {n} (Q p q : Fin n) : Formula n :=
  .not (.ex ((Formula.mem 0 Q.succ).and ((subAt p.succ 0).and (subAt q.succ 0))))

theorem realize_incompatibleConditionAt {n} (Q p q : Fin n) (ρ : Fin n → A) :
    realize R (incompatibleConditionAt Q p q) ρ ↔
      ¬ ∃ r, R r (ρ Q) ∧ sub R (ρ p) r ∧ sub R (ρ q) r := by
  simp only [incompatibleConditionAt,realize,realize_subAt R]
  rfl

theorem owned_supported_decisions (K D : A) (p₀ : P₀) (a : A₀)
    (pool : PortableBucket.DescPool R M Q a.val D) :
    ∃ T, ∀ (p : P₀) m i,
      ordEdge R M T (pair R M p.val m) i ↔ R m I ∧ R i K ∧
        ((¬ ∃ r : P₀, r≤p ∧ r≤p₀) ∨ ∃ y : A₀, R y.val D ∧
          PortableBucket.Fixed R M Q G Inc Act z₀ m y.val ∧
          Force B₀ (pairMemAt (0 : Fin 3) 1 2) p ![a,ck i,y]) := by
  let ν : Fin 13 → A := extend a.val (extend top (extend D (extend p₀.val d)))
  let v : Fin 9 → Fin 18 := fun j => ⟨j.val+9,by omega⟩
  let want (p : P₀) (m i : A) : Prop :=
    (¬ ∃ r : P₀, r≤p ∧ r≤p₀) ∨ ∃ y : A₀, R y.val D ∧
      PortableBucket.Fixed R M Q G Inc Act z₀ m y.val ∧
      Force B₀ (pairMemAt (0 : Fin 3) 1 2) p ![a,ck i,y]
  let holds (k i : A) : Prop := ∃ p : P₀, ∃ m, k=pair R M p.val m ∧ want p m i
  let pred : Formula 18 := (pairAt 3 1 0).and ((condAt nativeLanguage 1 v).and
    (Axioms.disj (incompatibleConditionAt (v 0) 1 8)
      (supportedForceAt 1 2 0 5 6 7 v)))
  let ψ : Def R (fun s => ∃ k i, s=pair R M k i ∧ holds k i) :=
    ⟨13,.ex (.ex ((pairAt 2 1 0).and (.ex (.ex pred)))),ν,fun s => by
      simp only [realize,realize_pairAt_any R M]
      refine exists_congr fun k => exists_congr fun i => and_congr_right fun _ => ?_
      let ρ (q m : A) : Fin 18 → A := extend m (extend q (extend i (extend k (extend s ν))))
      change (∃ q m, realize R pred (ρ q m)) ↔ holds k i
      have hv (q m : A) : ρ q m ∘ v=d := by funext j; fin_cases j <;> rfl
      have rr (q m : A) : realize R pred (ρ q m) ↔
          ∃ p : P₀, q=p.val ∧ k=pair R M q m ∧ want p m i := by
        simp only [pred,realize,realize_pairAt_any R M,Axioms.realize_disj,realize_condAt]
        change (k=pair R M q m ∧ realize R nativeLanguage.condition (extend q (ρ q m ∘ v)) ∧
          (realize R (incompatibleConditionAt (v 0) 1 8) (ρ q m) ∨
            realize R (supportedForceAt 1 2 0 5 6 7 v) (ρ q m))) ↔ _
        have read (p : P₀) (hp : q=p.val) :
            realize R (incompatibleConditionAt (v 0) 1 8) (ρ q m) ↔
              ¬ ∃ r : P₀, r≤p ∧ r≤p₀ := by
          refine (realize_incompatibleConditionAt R _ _ _ _).trans ?_
          change (¬ ∃ r, R r Q ∧ sub R q r ∧ sub R p₀.val r) ↔ _
          rw [hp]
          exact not_congr ⟨fun ⟨r,hr,h,h'⟩ => ⟨⟨r,hr⟩,
            (realize_subAt R 1 0 _).2 h,(realize_subAt R 1 0 _).2 h'⟩,
            fun ⟨r,h,h'⟩ => ⟨r.val,r.property,
              (realize_subAt R 1 0 _).1 h,(realize_subAt R 1 0 _).1 h'⟩⟩
        have good (p : P₀) (hp : q=p.val) :=
          realize_supportedForceAt R M Q G I Inc Act top ht j₀ hj₀ fixedTop
            1 2 0 5 6 7 v (ρ q m) (hv q m) p hp a rfl rfl pool
        rw [hv]
        constructor
        · rintro ⟨hk,hq,h⟩
          let p : P₀ := ⟨q,hq⟩
          exact ⟨p,rfl,hk,h.elim (fun hh => .inl ((read p rfl).1 hh)) (fun hh => .inr ((good p rfl).1 hh))⟩
        · rintro ⟨p,rfl,hk,h⟩
          exact ⟨hk,p.property,h.elim (fun hh => .inl ((read p rfl).2 hh)) (fun hh => .inr ((good p rfl).2 hh))⟩
      constructor
      · rintro ⟨q,m,hq⟩
        obtain ⟨p,rfl,hk,h⟩ := (rr q m).1 hq
        exact ⟨p,m,hk,h⟩
      · rintro ⟨p,m,hk,h⟩
        exact ⟨p.val,m,(rr p.val m).2 ⟨p,rfl,hk,h⟩⟩⟩
  obtain ⟨T,hT,_⟩ := owned_graph_trace R M (product R M Q I) K holds ψ
  refine ⟨T,fun p m i => (hT _ _).trans ⟨?_,?_⟩⟩
  · rintro ⟨hp,hi,p',m',e,h⟩
    obtain ⟨ep,em⟩ := pair_inj R M e
    have eP : p=p' := Subtype.ext ep
    subst p' m'
    exact ⟨((pair_mem_product R M _ _ _ _).1 hp).2,hi,h⟩
  · rintro ⟨hm,hi,h⟩
    exact ⟨(pair_mem_product R M _ _ _ _).2 ⟨p.property,hm⟩,hi,p,m,rfl,h⟩

#print axioms owned_supported_decisions
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
