import KYSyntacticCollapsePool
import KYPortableMeasureWF

/-! Use the supplied ground Choice sentence to select one actual
injection graph for each row of a model-owned family. All candidates
are in a single actual power set, so Separation suffices. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open UltrapowerSentence (boundedAll boundedEx)
open InternalSeed (FunctionCode)
open KYGroundModel.PortableMeasure (NamedChoice LeastNamed)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def InjectionCandidate (F Q K i I : A) : Prop :=
  ∃ p, R p Q ∧ ordEdge R M F i p ∧ CodedInjection R M p K I

def injectionCandidateAt {n} (F Q K i I : Fin n) : Formula n :=
  boundedEx Q ((pairMemAt F.succ i.succ 0).and (injectionAt 0 K.succ I.succ))

theorem realize_injectionCandidateAt {n} (F Q K i I : Fin n) (env : Fin n → A) :
    realize R (injectionCandidateAt F Q K i I) env ↔
      InjectionCandidate R M (env F) (env Q) (env K) (env i) (env I) := by
  simp only [injectionCandidateAt,InjectionCandidate,ordEdge,realize_model_boundedEx R,
    realize,realize_pairMemAt_any R M,realize_injectionAt R M]
  rfl

def LeastInjectionCandidate (F Q K V W i I : A) : Prop :=
  InjectionCandidate R M F Q K i I ∧ ∀ J, R J V → InjectionCandidate R M F Q K i J →
    J=I ∨ ordEdge R M W I J

def leastInjectionCandidateAt {n} (F Q K V W i I : Fin n) : Formula n :=
  (injectionCandidateAt F Q K i I).and (boundedAll V
    (Axioms.imp (injectionCandidateAt F.succ Q.succ K.succ i.succ 0)
      (Axioms.disj (.eq 0 I.succ) (pairMemAt W.succ I.succ 0))))

theorem realize_leastInjectionCandidateAt {n} (F Q K V W i I : Fin n) (env : Fin n → A) :
    realize R (leastInjectionCandidateAt F Q K V W i I) env ↔
      LeastInjectionCandidate R M (env F) (env Q) (env K) (env V) (env W) (env i) (env I) := by
  simp only [leastInjectionCandidateAt,LeastInjectionCandidate,ordEdge,
    realize_model_boundedAll R,realize_injectionCandidateAt R M,realize,Axioms.realize_imp,
    Axioms.realize_disj,realize_pairMemAt_any R M]
  rfl

theorem choose_coded_injections (AC : NamedChoice R M) {a F Q K : A}
    (hF : FunctionCode R M F a Q)
    (hSmall : ∀ p, R p Q → ∃ I, CodedInjection R M p K I) :
    ∃ V G, FunctionCode R M G a V ∧
      ∀ i I p, ordEdge R M G i I → ordEdge R M F i p → CodedInjection R M p K I := by
  let V := power R M (product R M (sUnion R M Q) K)
  have hBound {p I : A} (hp : R p Q) (hI : CodedInjection R M p K I) : R I V := by
    apply (mem_power R M _ _).2
    intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := hI.entries z hz
    exact (pair_mem_product R M _ _ _ _).2 ⟨(mem_sUnion R M _ _).2 ⟨p,hp,hx⟩,hy⟩
  obtain ⟨W,hW⟩ := AC V
  let P i I := LeastInjectionCandidate R M F Q K V W i I
  let φ : Formula 6 := .ex (.ex ((pairAt 2 1 0).and (leastInjectionCandidateAt 3 4 5 6 7 1 0)))
  have hφ : Def R (fun p => ∃ i I, p=pair R M i I ∧ P i I) :=
    ⟨5,φ,![F,Q,K,V,W],by
      intro p
      simp only [φ,P,realize,realize_pairAt_any R M,realize_leastInjectionCandidateAt R M]
      rfl⟩
  obtain ⟨G,hG,hEnt⟩ := owned_graph_trace R M a V P hφ
  have pick (i : A) (hi : R i a) : ∃! I, R I V ∧ P i I := by
    let ψ : Formula 5 := injectionCandidateAt 1 2 3 4 0
    have hψ : Def R (InjectionCandidate R M F Q K i) :=
      ⟨4,ψ,![F,Q,K,i],fun I =>
        realize_injectionCandidateAt R M 1 2 3 4 0 (extend I ![F,Q,K,i])⟩
    let D := sep R M V hψ
    have hD (I : A) : R I D ↔ R I V ∧ InjectionCandidate R M F Q K i I := mem_sep R M _ _ _
    obtain ⟨p,hp,hIp⟩ := hF.total i hi
    obtain ⟨J,hJ⟩ := hSmall p hp
    obtain ⟨I,hI,hUnique⟩ := hW D (fun J hJD => ((hD J).1 hJD).1)
      ⟨J,(hD J).2 ⟨hBound hp hJ,p,hp,hIp,hJ⟩⟩
    have hReal (L : A) : LeastNamed R M D W L ↔ R L V ∧ P i L := by
      constructor
      · intro h
        obtain ⟨hLV,hLP⟩ := (hD L).1 h.1
        exact ⟨hLV,hLP,fun J hJV hJP => h.2 J ((hD J).2 ⟨hJV,hJP⟩)⟩
      · intro h
        exact ⟨(hD L).2 ⟨h.1,h.2.1⟩,fun J hJD => h.2.2 J ((hD J).1 hJD).1 ((hD J).1 hJD).2⟩
    exact ⟨I,(hReal I).1 hI,fun J hJ' => hUnique J ((hReal J).2 hJ')⟩
  refine ⟨V,G,⟨?_,hEnt,?_⟩,?_⟩
  · intro i hi
    obtain ⟨I,⟨hIV,hIP⟩,_⟩ := pick i hi
    exact ⟨I,hIV,(hG _ _).2 ⟨hi,hIV,hIP⟩⟩
  · intro i I J e e'
    obtain ⟨hi,hIV,hIP⟩ := (hG _ _).1 e
    obtain ⟨_,hJV,hJP⟩ := (hG _ _).1 e'
    obtain ⟨_,_,hUnique⟩ := pick i hi
    exact (hUnique I ⟨hIV,hIP⟩).trans (hUnique J ⟨hJV,hJP⟩).symm
  · intro i I p e e'
    obtain ⟨p',_,hp',hI⟩ := ((hG i I).1 e).2.2.1
    exact (hF.single i p' p hp' e') ▸ hI

#print axioms choose_coded_injections
end KaragilaYuan.SyntacticForcingModel.InternalZF
