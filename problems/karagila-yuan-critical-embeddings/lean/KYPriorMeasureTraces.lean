import KYPriorWeakMeasureWF
import KYPriorSequenceCover

set_option Elab.async false
set_option maxHeartbeats 550000

/-! Genuine replacement graphs of definable traces in the prior model.
No family of externally chosen traces is assumed to be admitted. -/
namespace KYGroundModel.PriorMeasureTraces
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open UltrapowerSentence GlobalUltrapowerSentence
open CriticalSentenceParts (GraphFunction)
open WBaseClosure (modelSep)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P}
local notation "T" => GroundType C

def IsTrace (K A : T) (p : T → Prop) : Prop :=
  ∀ i : T, i.val ∈ A.val ↔ i.val ∈ K.val ∧ p i

def Large (K U : T) (p : T → Prop) : Prop :=
  ∃ A : T, A.val ∈ U.val ∧ IsTrace K A p

theorem trace_subset {K A : T} {p : T → Prop} (h : IsTrace K A p) : A.val ⊆ K.val :=
  fun x hx => (h ⟨x,C.transitive hx A.property⟩ |>.1 hx).1

theorem large_mono {K U A : T} {p q : T → Prop} (hU : MeasureOn C K U)
    (h : Large K U p) (hA : IsTrace K A q) (imp : ∀ i : T, i.val ∈ K.val → p i → q i) :
    Large K U q := by
  obtain ⟨S,hs,hS⟩ := h
  have sub : S.val ⊆ A.val := by
    intro i hi
    let a : T := ⟨i,C.transitive hi S.property⟩
    obtain ⟨aK,hp⟩ := (hS a).1 hi
    exact (hA a).2 ⟨aK,imp a aK hp⟩
  exact ⟨A,hU.2.1 S hs A ⟨trace_subset hA,sub⟩,hA⟩

theorem large_congr {K U : T} {p q : T → Prop} (h : Large K U p)
    (e : ∀ i : T, i.val ∈ K.val → (p i ↔ q i)) : Large K U q := by
  obtain ⟨A,hm,hA⟩ := h
  exact ⟨A,hm,fun i => (hA i).trans (and_congr_right (e i))⟩

theorem large_and {K U : T} {p q : T → Prop} (hU : MeasureOn C K U)
    (hp : Large K U p) (hq : Large K U q) : Large K U (fun i => p i ∧ q i) := by
  obtain ⟨A,ha,hA⟩ := hp
  obtain ⟨B,hb,hB⟩ := hq
  obtain ⟨D,hd,hD⟩ := hU.2.2.1 A ha B hb
  refine ⟨D,hd,fun i => ?_⟩
  rw [hD i,hA i,hB i]
  tauto

theorem large_not {K U A : T} {p : T → Prop} (hU : MeasureOn C K U)
    (hA : IsTrace K A p) (hn : ¬ Large K U p) : Large K U (fun i => ¬ p i) := by
  rcases hU.2.2.2.1 A (trace_subset hA) with h|⟨B,hb,hB⟩
  · exact (hn ⟨A,h,hA⟩).elim
  · exact ⟨B,hb,fun i => by rw [hB i,hA i]; tauto⟩

theorem no_large_empty {K U : T} {p : T → Prop} (hU : MeasureOn C K U)
    (h : Large K U p) (impossible : ∀ i : T, i.val ∈ K.val → ¬ p i) : False := by
  obtain ⟨A,ha,hA⟩ := h
  have notEmpty := (hU.1.2 A ha).2
  apply notEmpty
  apply (ZFSet.eq_empty _).2
  intro a ha'
  let a' : T := ⟨a,C.transitive ha' A.property⟩
  have h := (hA a').1 ha'
  exact impossible a' h.1 h.2

theorem exists_trace (M : GroundModelZF C) (K : T) {n : ℕ} (φ : Formula (n+1)) (env : Fin n → T) :
    ∃ A : T, IsTrace K A (fun i => realize GroundMem φ (extend i env)) :=
  modelSep C M φ env K

private def traceShift {n : ℕ} : Fin (n+2) → Fin (n+5) :=
  Fin.cases 0 (Fin.cases 3 (fun i => i.succ.succ.succ.succ.succ))

private def traceGraphF {n : ℕ} (φ : Formula (n+2)) : Formula (n+3) :=
  .ex ((pairAt 1 2 0).and (traceAt 3 0 (φ.rename traceShift)))

private theorem realize_traceGraphF (M : GroundModelZF C) (K out b : T)
    {n : ℕ} (φ : Formula (n+2)) (env : Fin n → T) :
    realize GroundMem (traceGraphF φ) (extend out (extend b (extend K env))) ↔
      ∃ A : T, out.val = ZFSet.pair b.val A.val ∧
        IsTrace K A (fun i => realize GroundMem φ (extend i (extend b env))) := by
  simp only [traceGraphF,realize,ground_realize_pairAt C M,realize_traceAt C,realize_rename]
  refine exists_congr fun A => and_congr_right fun _ => ?_
  have ev (i : T) : (fun j : Fin (n+2) =>
      extend i (extend A (extend out (extend b (extend K env)))) (traceShift j)) =
      extend i (extend b env) := by
    funext j
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) j
  exact forall_congr' fun i => by rw [ev i]; rfl

theorem trace_graph (M : GroundModelZF C) (K D U : T) {n : ℕ} (φ : Formula (n+2))
    (env : Fin n → T) (h : ∀ b : T, b.val ∈ D.val →
      Large K U (fun i => realize GroundMem φ (extend i (extend b env)))) :
    ∃ G : T, GraphFunction G.val D.val U.val ∧
      ∀ b A : T, ZFSet.pair b.val A.val ∈ G.val →
        IsTrace K A (fun i => realize GroundMem φ (extend i (extend b env))) := by
  let φ₀ := traceGraphF φ
  obtain ⟨graph,hgraph,hread⟩ := replace_ground_range C M D φ₀ (extend K env) (by
    intro b hb
    obtain ⟨A,_,hA⟩ := h b hb
    let o : T := ⟨_,rawPair_ground C M b.property A.property⟩
    refine ⟨o,(realize_traceGraphF M K o b φ env).2 ⟨A,rfl,hA⟩,?_⟩
    intro z hz
    obtain ⟨B,e,hB⟩ := (realize_traceGraphF M K z b φ env).1 hz
    exact Subtype.ext (e.trans (congrArg (fun v : T => ZFSet.pair b.val v.val) (GroundUltraWF.unique_trace C hB hA))))
  let G : T := ⟨graph,hgraph⟩
  have read (z : T) : z.val ∈ G.val ↔ ∃ b A : T, b.val ∈ D.val ∧
      z.val = ZFSet.pair b.val A.val ∧
      IsTrace K A (fun i => realize GroundMem φ (extend i (extend b env))) := by
    constructor
    · intro hz
      obtain ⟨b,hb,hf⟩ := (hread z).1 hz
      obtain ⟨A,eq,hA⟩ := (realize_traceGraphF M K z b φ env).1 hf
      exact ⟨b,A,hb,eq,hA⟩
    · rintro ⟨b,A,hb,he,hA⟩
      exact (hread z).2 ⟨b,hb,(realize_traceGraphF M K z b φ env).2 ⟨A,he,hA⟩⟩
  refine ⟨G,⟨?_,?_,?_⟩,?_⟩
  · intro b hb
    let b' : T := ⟨b,C.transitive hb D.property⟩
    obtain ⟨A,hA,hTrace⟩ := h b' hb
    let z : T := ⟨_,rawPair_ground C M b'.property A.property⟩
    exact ⟨A.val,hA,(read z).2 ⟨b',A,hb,rfl,hTrace⟩⟩
  · intro z hz
    obtain ⟨b,A,hb,eq,ha⟩ := (read ⟨z,C.transitive hz G.property⟩).1 hz
    obtain ⟨B,hB,hTrace⟩ := h b hb
    exact ⟨b.val,hb,A.val,(GroundUltraWF.unique_trace C ha hTrace).symm ▸ hB,eq⟩
  · intro b A B ha hb
    obtain ⟨b₁,a,hb₁,eq₁,h₁⟩ := (read ⟨_,C.transitive ha G.property⟩).1 ha
    obtain ⟨b₂,c,_,eq₂,h₂⟩ := (read ⟨_,C.transitive hb G.property⟩).1 hb
    obtain ⟨eb,ea⟩ := ZFSet.pair_inj.1 eq₁
    obtain ⟨ec,ed⟩ := ZFSet.pair_inj.1 eq₂
    have e : b₂=b₁ := Subtype.ext (ec.symm.trans eb)
    have t : a=c := GroundUltraWF.unique_trace C h₁ (e ▸ h₂)
    exact ea.trans (congrArg Subtype.val t |>.trans ed.symm)
  · intro b A he
    obtain ⟨b₀,A₀,_,eq,hA₀⟩ := (read ⟨_,C.transitive he G.property⟩).1 he
    obtain ⟨eb,ea⟩ := ZFSet.pair_inj.1 eq
    have hb : b = b₀ := Subtype.ext eb
    have ha : A = A₀ := Subtype.ext ea
    exact hb.symm ▸ ha.symm ▸ hA₀

theorem large_bounded_all (M : GroundModelZF C) {K U D : T} (hU : MeasureOn C K U)
    (hD : D.val ∈ K.val) {n : ℕ} (φ : Formula (n+2)) (env : Fin n → T)
    (h : ∀ b : T, b.val ∈ D.val →
      Large K U (fun i => realize GroundMem φ (extend i (extend b env)))) :
    Large K U (fun i => ∀ b : T, b.val ∈ D.val → realize GroundMem φ (extend i (extend b env))) := by
  obtain ⟨G,hG,hRead⟩ := trace_graph M K D U φ env h
  obtain ⟨A,ha,hA⟩ := hU.2.2.2.2.2 D hD G hG
  refine ⟨A,ha,fun i => (hA i).trans (and_congr_right fun hi => ?_)⟩
  constructor
  · intro hall b bD
    obtain ⟨s,hs,he⟩ := hG.total b.val bD
    let S : T := ⟨s,C.transitive hs U.property⟩
    exact ((hRead b S he i).1 (hall b bD S he)).2
  · intro hall b hb S he
    exact (hRead b S he i).2 ⟨hi,hall b hb⟩

#print axioms trace_graph
#print axioms large_bounded_all
end KYGroundModel.PriorMeasureTraces

