import KY.Submodel
import YesMetaZFC.Model.SetTheory.LevyReflection.Collection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateModel

/-! One bound for all admitted witness names. A bound is taken in the
ground, for the translated formula and every possible source-name
and condition. No choice function in the symmetric model is used. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel
universe u
variable {M : Structure.{u}} {K : Guard} {P : Order M}
variable (A : Pool K P) {G : M.Domain → Prop} (Z : M.Models ZF)
  (g : Generic_d M P.B P.R P.z G)
local_alias "W" => model A G

/-- Ground name sets can be covered by one allowed name, after
dropping the disallowed elements. The cover may include other names. -/
def Covers (K : Guard) (P : Order M) : Prop :=
  ∀ S : M.Domain, ∃ t, Allowed K P t ∧ ∀ a, M.mem a S → Allowed K P a →
    ∀ p, M.mem p P.B → Entry_d M a p t

include Z g in
theorem coverValue (cover : Covers K P) (S : M.Domain) :
    ∃ T : W.Domain, ∀ a, M.mem a S → ∀ x : W.Domain, value A a x → W.mem x T := by
  obtain ⟨t,ht,rows⟩ := cover S
  obtain ⟨T,_,v⟩ := valExists (G := G) A ht
  obtain ⟨p,hp⟩ := g.inhabited
  exact ⟨T,fun a ha x hx => (qval_mem_l P.laws Z g v).mpr
    ⟨a,p,rows a ha hx.1 p (g.proper p hp).1,hp,hx.2⟩⟩

include Z in
private theorem enclose {n} (f : Fin n → M.Domain) (S : M.Domain) :
    ∃ D, M.MemberSubset S D ∧ ∀ i, M.mem (f i) D := by
  induction n with
  | zero => exact ⟨S,fun _ h => h,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨T,sub,hit⟩ := ih (fun i => f i.succ)
    let a := f 0
    obtainₛ D,hD := ⟪T ∪ {a}⟫
    exact ⟨D,fun x hx => (hD x).mpr (.inl (sub x hx)),
      Fin.cases ((hD a).mpr (.inr rfl)) (fun i => (hD _).mpr (.inl (hit i)))⟩

variable {n : Nat}
noncomputable def witnessTest (K : Guard) (φ : BinarySchema n) : UnarySchema (n+1+4) :=
  ⟨Definitional.ClosedFormula.of_open
    (.conj (test K) ((translate K φ.code.erase).rename name_shift_l))
    ⟨testClosed K,by simp -implicitDefEqProofs [closed K _ φ.code.closed]⟩⟩

include Z in
theorem witnessRead (φ : BinarySchema n) (ρ : Env M n) (a p b : M.Domain) :
    (witnessTest K φ).denote (fenv_l (ρ.push a) P.B P.R P.z p) b ↔
      Allowed K P b ∧ forces K P φ.code.erase ((ρ.push a).push b) p := by
  simp only [witnessTest,UnarySchema.read_open,Formula.satisfies_conj_iff,
    testRead K M Z.1,Formula.satisfies_rename,fenv_name_l]
  rfl

include Z in
theorem witnessBound (φ : BinarySchema n) (ρ : Env M n) (S : M.Domain) :
    ∃ T : M.Domain, ∀ a, M.mem a S → ∀ p, M.mem p P.B →
      ∀ b, Allowed K P b → forces K P φ.code.erase ((ρ.push a).push b) p →
      ∃ c, M.mem c T ∧ Allowed K P c ∧ forces K P φ.code.erase ((ρ.push a).push c) p := by
  let B := P.B
  obtainₛ E,hE := ⟪S ∪ B⟫
  obtain ⟨D,sub,hit⟩ := enclose Z ((((ρ.push P.B).push P.R).push P.z).bound) E
  obtainₛ ω,hw := ⟪ωₛ[M]⟫
  obtain ⟨T,bound⟩ := ZF.lr_bound_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw D (witnessTest K φ)
  refine ⟨T,fun a ha p hp b hb force => ?_⟩
  have inside : ∀ i, M.mem ((fenv_l (ρ.push a) P.B P.R P.z p).bound i) D :=
    Fin.cases (sub p ((hE p).mpr (.inr hp))) (Fin.cases (hit 0) (Fin.cases (hit 1)
      (Fin.cases (hit 2) (Fin.cases (sub a ((hE a).mpr (.inl ha)))
        (fun i => hit i.succ.succ.succ)))))
  obtain ⟨c,hc,tested⟩ := bound _ inside ⟨b,(witnessRead Z φ ρ a p b).mpr ⟨hb,force⟩⟩
  exact ⟨c,hc,(witnessRead Z φ ρ a p c).mp tested⟩

theorem parameters (η : Env W n) : ∃ ρ : Env M n, ∀ i, value A (ρ.bound i) (η.bound i) := by
  obtain ⟨f,h⟩ := Classical.axiomOfChoice (fun i => representative A (η.bound i))
  exact ⟨⟨f,fun _ => P.z⟩,h⟩

include Z g in
theorem collection (cover : Covers K P) (φ : BinarySchema n) (η : Env W n)
    (X : W.Domain) (total : ∀ x, W.mem x X → ∃ y, φ.denote η x y) :
    ∃ T : W.Domain, ∀ x, W.mem x X → ∃ y, W.mem y T ∧ φ.denote η x y := by
  obtain ⟨ρ,hρ⟩ := parameters A η
  obtain ⟨t,ht,v⟩ := representative A X
  obtain ⟨S,hs,supp⟩ := ht.1
  obtain ⟨T,bound⟩ := witnessBound (K := K) (P := P) Z φ ρ S
  obtain ⟨Y,hit⟩ := coverValue A Z g cover T
  refine ⟨Y,fun x hx => ?_⟩
  obtain ⟨a,r,ar,_,va⟩ := (qval_mem_l P.laws Z g v).mp hx
  have ax : value A a x := ⟨A.child ht ar,va⟩
  obtain ⟨y,hy⟩ := total x hx
  obtain ⟨b,by'⟩ := representative A y
  have read (c : M.Domain) (z : W.Domain) (cz : value A c z) :=
    evaluation A Z g φ.code.erase φ.code.closed ((ρ.push a).push c) ((η.push x).push z)
      (Fin.cases cz (Fin.cases ax hρ))
  obtain ⟨p,hp,f⟩ := (read b y by').2.mpr ((BinarySchema.denote_iff φ η x y).mp hy)
  obtain ⟨c,hc,allow,force⟩ := bound a (supp_entry_l M supp hs ar).1 p
    (g.proper p hp).1 b by'.1 f
  obtain ⟨z,cz⟩ := valExists (G := G) A allow
  exact ⟨z,hit c hc z cz,(BinarySchema.denote_iff φ η x z).mpr
    ((read c z cz).2.mp ⟨p,hp,force⟩)⟩
end KY.Guarded
