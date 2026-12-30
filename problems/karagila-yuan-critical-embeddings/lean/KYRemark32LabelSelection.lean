import KYRemark32SwapBound
import KYPortableEastonHistoryLocal
import KYOriginalHighClosure

/-! Choose actual short-enumerations of a model-owned support family.
Regularity bounds the sizes in a common ordinal below the support limit.
The resulting injections form one internally owned graph. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.PortableMeasure (NamedChoice Graph)
open KYGroundModel.UltrapowerSentence (boundedEx)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1150000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "E" => InternalSeed.Edge R M

def ShortRowKeys (B lam m : A) : Prop :=
  sub R m B ∧ ∃ δ J, R δ lam ∧ CodedInjection R M m δ J

def shortRowKeysAt {n} (B lam m : Fin n) : Formula n :=
  (subAt m B).and (boundedEx lam (embedsAt m.succ 0))

theorem realize_shortRowKeysAt {n} (B lam m : Fin n) (ρ : Fin n → A) :
    realize R (shortRowKeysAt B lam m) ρ ↔ ShortRowKeys R M (ρ B) (ρ lam) (ρ m) := by
  simp only [shortRowKeysAt,ShortRowKeys,realize,realize_subAt R,
    realize_model_boundedEx R,realize_embedsAt R M]
  exact and_congr_right (fun _ =>
    ⟨fun ⟨δ,hδ,J,hJ⟩ => ⟨δ,J,hδ,hJ⟩,fun ⟨δ,J,hδ,hJ⟩ => ⟨δ,hδ,J,hJ⟩⟩)

theorem exists_short_label_pool (B lam : A) :
    ∃ I, ∀ m, R m I ↔ ShortRowKeys R M B lam m := by
  obtain ⟨I,hI⟩ := sepExists R M (power R M B)
    ⟨2,shortRowKeysAt 1 2 0,![B,lam],fun m => realize_shortRowKeysAt R M 1 2 0 _⟩
  exact ⟨I,fun m => (hI m).trans
    ⟨And.right,fun h => ⟨(mem_power R M _ _).2 h.1,h⟩⟩⟩

def SupportBound (F i b : A) : Prop :=
  ∃ m J, E F i m ∧ CodedInjection R M m b J

def supportBoundAt {n} (F i b : Fin n) : Formula n :=
  .ex ((pairMemAt F.succ i.succ 0).and (embedsAt 0 b.succ))

theorem realize_supportBoundAt {n} (F i b : Fin n) (ρ : Fin n → A) :
    realize R (supportBoundAt F i b) ρ ↔ SupportBound R M (ρ F) (ρ i) (ρ b) := by
  simp only [supportBoundAt,SupportBound,realize,realize_pairMemAt_any R M,
    realize_embedsAt R M,InternalSeed.Edge]
  exact ⟨fun ⟨m,hm,J,hJ⟩ => ⟨m,J,hm,hJ⟩,fun ⟨m,J,hm,hJ⟩ => ⟨m,hm,J,hJ⟩⟩

theorem common_bound_of_short_label_family {I lam μ F : A}
    (AC : NamedChoice R M) (reg : LiteralRegular R M lam) (hμ : R μ lam)
    (hF : FunctionCode R M F μ I)
    (short : ∀ m, R m I → ∃ δ J, R δ lam ∧ CodedInjection R M m δ J) :
    ∃ b, R b lam ∧ ∀ i, R i μ → SupportBound R M F i b := by
  let P := SupportBound R M F
  let φ : Def R (fun z => ∃ i b, z=pair R M i b ∧ P i b) :=
    ⟨1,.ex (.ex ((pairAt 2 1 0).and (supportBoundAt 3 1 0))),![F],fun z => by
      simp only [realize,realize_pairAt_any R M,realize_supportBoundAt R M,P]
      rfl⟩
  obtain ⟨J,hJ,hRead⟩ := choose_history_rows R M AC μ lam P φ (fun i hi => by
    obtain ⟨m,hm,hfm⟩ := hF.total i hi
    obtain ⟨δ,G,hδ,hG⟩ := short m hm
    exact ⟨δ,hδ,m,G,hfm,hG⟩)
  have hNG : ¬ ∀ b, R b lam → ∃ i d, R i μ ∧ R d lam ∧ E J i d ∧ (R b d ∨ b=d) :=
    fun h => reg.2 μ hμ ⟨J,⟨hJ.total,hJ.entries,hJ.single⟩,h⟩
  push Not at hNG
  obtain ⟨b,hb,hB⟩ := hNG
  refine ⟨b,hb,fun i hi => ?_⟩
  obtain ⟨d,hd,he⟩ := hJ.total i hi
  have hn := hB i d hi hd he
  have hdb := ((reg.1.1.2 b d hb hd).resolve_left hn.2).resolve_left hn.1
  obtain ⟨m,G,hm,hG⟩ := hRead i d he
  obtain ⟨L,hL⟩ := coded_inclusion R M
    (fun x hx => (CodedOrdinal.member R M reg.1.1 hb).1 x d hx hdb)
  obtain ⟨T,hT⟩ := coded_compose R M hG hL
  exact ⟨m,T,hm,hT⟩

def SupportInjection (F b i J : A) : Prop :=
  ∃ m, E F i m ∧ CodedInjection R M m b J

def supportInjectionAt {n} (F b i J : Fin n) : Formula n :=
  .ex ((pairMemAt F.succ i.succ 0).and (injectionAt 0 b.succ J.succ))

theorem realize_supportInjectionAt {n} (F b i J : Fin n) (ρ : Fin n → A) :
    realize R (supportInjectionAt F b i J) ρ ↔ SupportInjection R M (ρ F) (ρ b) (ρ i) (ρ J) := by
  simp only [supportInjectionAt,SupportInjection,realize,realize_pairMemAt_any R M,
    realize_injectionAt R M,InternalSeed.Edge]
  rfl

theorem choose_owned_short_label_injections {μ F b : A} (AC : NamedChoice R M)
    (existsInj : ∀ i, R i μ → SupportBound R M F i b) :
    ∃ B G, FunctionCode R M G μ B ∧ ∀ i J, E G i J → SupportInjection R M F b i J := by
  let φ : Formula 4 := supportInjectionAt 2 3 1 0
  have hφ (i J : A) : realize R φ (extend J (extend i ![F,b])) ↔
      SupportInjection R M F b i J := realize_supportInjectionAt R M 2 3 1 0 _
  obtain ⟨B,hB⟩ := collection_of_rank_bounds R M (actual_internal_rank_bounds R M) φ ![F,b] μ
  let ψ : Def R (fun z => ∃ i J, z=pair R M i J ∧ SupportInjection R M F b i J) :=
    ⟨2,.ex (.ex ((pairAt 2 1 0).and (supportInjectionAt 3 4 1 0))),![F,b],fun z => by
      simp only [realize,realize_pairAt_any R M,realize_supportInjectionAt R M]
      rfl⟩
  obtain ⟨G,hG,hRead⟩ := choose_history_rows R M AC μ B _ ψ (fun i hi => by
    obtain ⟨m,J,he,hJ⟩ := existsInj i hi
    obtain ⟨J',hJ',e⟩ := hB i hi ⟨J,(hφ i J).2 ⟨m,he,hJ⟩⟩
    exact ⟨J',hJ',(hφ i J').1 e⟩)
  exact ⟨B,G,hG,hRead⟩

#print axioms exists_short_label_pool
#print axioms common_bound_of_short_label_family
#print axioms choose_owned_short_label_injections
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
