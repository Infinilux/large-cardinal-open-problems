import KYOriginal33BucketForce

/-! Exact pure forcing predicate for a graph edge whose two coordinates
are the check names of actual ground objects. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 780000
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
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) := ⟨Laws⟩
variable (ht : R top Q) (j₀ : A) (hj₀ : R j₀ I)
variable (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ fixedTop

def tripleCodeAt {n} (u e q k : Fin n) : Formula n :=
  .ex ((pairAt u.succ e.succ 0).and (pairAt 0 q.succ k.succ))

theorem realize_tripleCodeAt {n} (u e q k : Fin n) (ρ : Fin n → A) :
    realize R (tripleCodeAt u e q k) ρ ↔ ρ u=pair R M (ρ e) (pair R M (ρ q) (ρ k)) := by
  simp only [tripleCodeAt,realize,realize_pairAt_any R M]
  constructor
  · rintro ⟨x,h,he⟩
    exact h.trans (congrArg (pair R M (ρ e)) he)
  · intro h
    exact ⟨_,h,rfl⟩

def tripleProbeAt {n} (u b a D f H t p₀ : Fin n) (vs : Fin 9 → Fin n) : Formula n :=
  .ex (.ex (.ex (.ex ((tripleCodeAt u.succ.succ.succ.succ 3 2 1).and
    ((condAt nativeLanguage 2 (fun k => (vs k).succ.succ.succ.succ)).and
      ((orderAt nativeLanguage 2 p₀.succ.succ.succ.succ (fun k => (vs k).succ.succ.succ.succ)).and
        ((pairMemAt H.succ.succ.succ.succ 3 0).and
          (forceBucketAt 2 a.succ.succ.succ.succ D.succ.succ.succ.succ 0 f.succ.succ.succ.succ
            1 b.succ.succ.succ.succ t.succ.succ.succ.succ (fun k => (vs k).succ.succ.succ.succ)))))))))

-- The condition in the statement below is native order, not ambient set inclusion.
def Probe (E : A) (p₀ : P₀) (a D f : A₀) (u b : A) : Prop :=
  ∃ (e : A) (q : P₀) (n : A) (g : A₀), u=pair R M e (pair R M q.val n) ∧
    q≤p₀ ∧ ordEdge R M E e g.val ∧
    Force B₀ bucketDecision q ![a,D,g,f,ck n,ck b]

theorem realize_tripleProbeAt {n} (u b a D f H t p₀ : Fin n) (vs : Fin 9 → Fin n) (ρ : Fin n → A)
    (hv : ρ ∘ vs=d) (p : P₀) (hp : ρ p₀=p.val)
    (aa dd ff : A₀) (ha : ρ a=aa.val) (hd : ρ D=dd.val) (hf : ρ f=ff.val)
    (htop : ρ t=top)
    (hHS : ∀ e g, ordEdge R M (ρ H) e g → realize R nativeLanguage.hs (extend g d)) :
    realize R (tripleProbeAt u b a D f H t p₀ vs) ρ ↔
      Probe R M Q G I Inc Act top ht j₀ hj₀ fixedTop (ρ H) p aa dd ff (ρ u) (ρ b) := by
  simp only [tripleProbeAt,realize,realize_tripleCodeAt R M,realize_condAt,
    realize_orderAt,realize_pairMemAt_any R M]
  change (∃ e q k g, ρ u=pair R M e (pair R M q k) ∧
    realize R nativeLanguage.condition (extend q (ρ ∘ vs)) ∧
    realize R nativeLanguage.below (extend q (extend (ρ p₀) (ρ ∘ vs))) ∧
    ordEdge R M (ρ H) e g ∧
    realize R (forceBucketAt 2 a.succ.succ.succ.succ D.succ.succ.succ.succ 0
        f.succ.succ.succ.succ 1 b.succ.succ.succ.succ t.succ.succ.succ.succ
        (fun k => (vs k).succ.succ.succ.succ))
      (extend g (extend k (extend q (extend e ρ))))) ↔ _
  rw [hv,hp]
  constructor
  · rintro ⟨e,q,k,g,hu,hq,hqp,he,hdc⟩
    let qq : P₀ := ⟨q,hq⟩
    let gg : A₀ := ⟨g,hHS e g he⟩
    have hh := realize_forceBucketAt R M Q G I Inc Act top ht j₀ hj₀ fixedTop
      2 a.succ.succ.succ.succ D.succ.succ.succ.succ 0 f.succ.succ.succ.succ 1
        b.succ.succ.succ.succ t.succ.succ.succ.succ (fun k => (vs k).succ.succ.succ.succ)
      (extend g (extend k (extend q (extend e ρ)))) hv qq rfl aa dd gg ff ha hd rfl hf htop
    exact ⟨e,qq,k,gg,hu,hqp,he,hh.1 hdc⟩
  · rintro ⟨e,q,k,g,hu,hqp,he,hdc⟩
    have hh := realize_forceBucketAt R M Q G I Inc Act top ht j₀ hj₀ fixedTop
      2 a.succ.succ.succ.succ D.succ.succ.succ.succ 0 f.succ.succ.succ.succ 1
        b.succ.succ.succ.succ t.succ.succ.succ.succ (fun k => (vs k).succ.succ.succ.succ)
      (extend g.val (extend k (extend q.val (extend e ρ)))) hv q rfl aa dd g ff ha hd rfl hf htop
    exact ⟨e,q.val,k,g.val,hu,q.property,hqp,he,hh.2 hdc⟩

/-- Ground-owned deciding graph of the triples (support, condition,
internal numeral). Its uniqueness and coverage are proved separately. -/
theorem exists_ground_bucket_probe_graph (H B : A) (p₀ : P₀) (a D f : A₀)
    (hHS : ∀ e g, ordEdge R M H e g → realize R nativeLanguage.hs (extend g d)) :
    ∃ J, ∀ u b, ordEdge R M J u b ↔
      R u (product R M I (product R M Q (InternalOmega.omega R M))) ∧ R b B ∧
        Probe R M Q G I Inc Act top ht j₀ hj₀ fixedTop H p₀ a D f u b := by
  let ν : Fin 15 → A := extend a.val (extend D.val (extend f.val
    (extend H (extend top (extend p₀.val d)))))
  let vs : Fin 9 → Fin 18 := fun j => ⟨j.val+9,by omega⟩
  let P := Probe R M Q G I Inc Act top ht j₀ hj₀ fixedTop H p₀ a D f
  let φ : Def R (fun p => ∃ u b, p=pair R M u b ∧ P u b) :=
    ⟨15,.ex (.ex ((pairAt 2 1 0).and (tripleProbeAt 1 0 3 4 5 6 7 8 vs))),ν,fun p => by
      simp only [realize,realize_pairAt_any R M]
      exact exists_congr (fun u => exists_congr (fun b => and_congr_right (fun _ => by
        exact realize_tripleProbeAt R M Q G I Inc Act top ht j₀ hj₀ fixedTop 1 0 3 4 5 6 7 8 vs
          (extend b (extend u (extend p ν))) (by funext j; fin_cases j <;> rfl)
          p₀ rfl a D f rfl rfl rfl rfl hHS)))⟩
  obtain ⟨J,hJ,_⟩ := owned_graph_trace R M (product R M I (product R M Q (InternalOmega.omega R M))) B P φ
  exact ⟨J,hJ⟩

#print axioms exists_ground_bucket_probe_graph
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
