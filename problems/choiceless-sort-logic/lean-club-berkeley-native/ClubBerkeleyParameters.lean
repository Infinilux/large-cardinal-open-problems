import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.TransitiveClosure

/-!
Actual internal-ZF rigid transitive extensions (the freezing of an
arbitrary parameter in Fact 4.8), and the club-Berkeley consequence.
This is a set-model theorem: no external well-foundedness or choice
axiom for the object model is used.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- All old sets lie in T; adding {a,T} as the sole membership-maximal
set makes a intrinsically recognizable, since a ∈ T. -/
theoremₛ cb_rigid_extension_l {T a} (hT : M.TransitiveSet T) (ha : M.mem a T) :
    ∃ N b, M.TransitiveSet N ∧ M.mem a N ∧ M.mem T N ∧ M.mem b N ∧
      M.MemberSubset T N ∧
      (∀ x, M.mem x b ↔ x=a ∨ x=T) ∧
      (∀ x, M.mem x N → ¬M.mem b x) ∧
      (∀ x, M.mem x N → (∀ y, M.mem y N → ¬M.mem x y) → x=b) := by
  have K := ZF.modelsKP Z
  obtainₛ b, hb := ⟪{a,T}⟫
  obtainₛ p, hp := ⟪{T,b}⟫
  obtainₛ N, hN := ⟪T ∪ p⟫
  have hsub : M.MemberSubset T N := fun x hx => (hN x).mpr (Or.inl hx)
  have hTN : M.mem T N := (hN T).mpr (Or.inr ((hp T).mpr (Or.inl rfl)))
  have hbN : M.mem b N := (hN b).mpr (Or.inr ((hp b).mpr (Or.inr rfl)))
  have hTb : M.mem T b := (hb T).mpr (Or.inr rfl)
  have hbT : ¬M.mem b T := fun h => KP.mem_irrefl_d (ZF.modelsKP Z) T (hT b h T hTb)
  have ht : M.TransitiveSet N := by
    intro x hx y hy
    rcases (hN x).mp hx with h|h
    · exact hsub y (hT x h y hy)
    · rcases (hp x).mp h with rfl|rfl
      · exact hsub y hy
      · rcases (hb y).mp hy with hy|hy
        · rw [hy]; exact hsub a ha
        · rw [hy]; exact hTN
  refine ⟨N,b,ht,hsub a ha,hTN,hbN,hsub,hb,?_,?_⟩
  · intro x hx h
    rcases (hN x).mp hx with hx|hx
    · exact hbT (hT x hx b h)
    · rcases (hp x).mp hx with he|he
      · rw [he] at h; exact hbT h
      · rw [he] at h; exact KP.mem_irrefl_d (ZF.modelsKP Z) b h
  · intro x hx h
    rcases (hN x).mp hx with hx|hx
    · exact False.elim (h T hTN hx)
    · rcases (hp x).mp hx with rfl|rfl
      · exact False.elim (h b hbN hTb)
      · rfl

/-- Every internal elementary self-map fixes the rigidly marked
parameter. The maximal-element test is preserved by full internal
first-order elementarity, not by an external presentation assumption. -/
theoremₛ cb_rigid_parameter_fixed_l {ω T a N b c R j}
    (hω : M.IsOmega ω) (hT : M.TransitiveSet T) (haT : M.mem a T)
    (hN : M.TransitiveSet N) (haN : M.mem a N) (hTN : M.mem T N) (hbN : M.mem b N)
    (hb : ∀ x, M.mem x b ↔ x=a ∨ x=T)
    (top : ∀ x, M.mem x N → ¬M.mem b x)
    (unique : ∀ x, M.mem x N → (∀ y, M.mem y N → ¬M.mem x y) → x=b)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j) :
    Rd_entry_d a a j ∧ Rd_entry_d T T j := by
  obtain_dep ⟨b',hb',hbb'⟩ := map.1.1.2.2 b hbN
  let φ : Formula 1 2 := .neg (.mem (.bound 1) .newest)
  let ρ (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  have tr := map.forall_delta_l Z hω hN hN hm hm φ
    (by exact ⟨rfl,rfl⟩) (.neg (.mem _ _)) (ρ b) (ρ b') (fun _ => hbb')
  have hread (x y : M.Domain) : Formula.satisfies ((ρ x).push y) φ ↔ ¬M.mem x y := by
    simp only [φ,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff]
    rfl
  have top' : ∀ x, M.mem x N → ¬M.mem b' x :=
    fun x hx => (hread b' x).mp (tr.mp (fun y hy => (hread b y).mpr (top y hy)) x hx)
  have eb := unique b' hb' top'
  subst b'
  obtain_dep ⟨a',_,haa'⟩ := map.1.1.2.2 a haN
  obtain_dep ⟨T',_,hTT'⟩ := map.1.1.2.2 T hTN
  have hqa : a'=a ∨ a'=T := (hb a').mp ((map.member_l I Z hω hm hm haa' hbb').mp ((hb a).mpr (Or.inl rfl)))
  have hqT : T'=a ∨ T'=T := (hb T').mp ((map.member_l I Z hω hm hm hTT' hbb').mp ((hb T).mpr (Or.inr rfl)))
  have he := (map.member_l I Z hω hm hm haa' hTT').mp haT
  rcases hqa with h₁|h₁ <;> rcases hqT with h₂|h₂
  · rw [h₁,h₂] at he
    exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) a he)
  · change Rd_entry_d a a' j at haa'
    change Rd_entry_d T T' j at hTT'
    rw [h₁] at haa'; rw [h₂] at hTT'
    exact ⟨haa',hTT'⟩
  · rw [h₁,h₂] at he
    exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) T (hT a haT T he))
  · rw [h₁,h₂] at he
    exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) T he)

/-- Standard closed unbounded set on an ordinal, internally. -/
def CbClub (lam C : M.Domain) : Prop :=
  M.MemberSubset C lam ∧
    (∀ α, M.mem α lam → ∃ β, M.mem β C ∧ M.mem α β) ∧
    ∀ δ, M.mem δ lam → M.IsLimitOrdinal δ →
      (∀ α, M.mem α δ → ∃ β, M.mem β C ∧ M.mem β δ ∧ M.mem α β) →
      M.mem δ C

/-- The defining elementary self-embedding property of a regular club
Berkeley cardinal, expressed using full internal elementary codes. -/
def CbBerkeley (ω lam : M.Domain) : Prop :=
  M.IsRegularCardinal I lam ∧
    ∀ C, CbClub lam C → ∀ N, M.TransitiveSet N → M.mem lam N →
      ∃ c R j μ μ', Smem_d I c N R ∧ Smap_d I ω c c N N j ∧
        M.mem μ C ∧ Rd_entry_d μ μ' j ∧ M.mem μ μ' ∧
        (∀ i, M.mem i μ → Rd_entry_d i i j)

/-- A club-Berkeley map can always be obtained on a transitive
extension containing the prescribed data, fixing a tagged parameter.
The set T can already contain all the objects and witnesses needed
for the bounded truth table argument. -/
theoremₛ cb_berkeley_fixed_parameter_l {ω lam C T a}
    (hω : M.IsOmega ω) (hCB : CbBerkeley Z ω lam) (hC : CbClub lam C)
    (hT : M.TransitiveSet T) (hlamT : M.mem lam T) (haT : M.mem a T) :
    ∃ N c R j μ μ', M.TransitiveSet N ∧ M.MemberSubset T N ∧
      Smem_d I c N R ∧ Smap_d I ω c c N N j ∧ M.mem μ C ∧
      Rd_entry_d μ μ' j ∧ M.mem μ μ' ∧ (∀ i, M.mem i μ → Rd_entry_d i i j) ∧
      Rd_entry_d a a j ∧ Rd_entry_d T T j := by
  obtain_dep ⟨N,b,hN,haN,hTN,hbN,hsub,hb,top,unique⟩ := cb_rigid_extension_l Z hT haT
  obtain_dep ⟨c,R,j,μ,μ',hm,map,hμC,hμ,move,fix⟩ := hCB.2 C hC N hN (hsub lam hlamT)
  obtain ⟨haf,hTf⟩ := cb_rigid_parameter_fixed_l Z hω hT haT hN haN hTN hbN hb top unique hm map
  exact ⟨N,c,R,j,μ,μ',hN,hsub,hm,map,hμC,hμ,move,fix,haf,hTf⟩

#print axioms cb_rigid_extension_l
#print axioms cb_rigid_parameter_fixed_l
#print axioms cb_berkeley_fixed_parameter_l
end YesMetaZFC.SetTheory.Internal
