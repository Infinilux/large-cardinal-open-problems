import KY.WitnessBound

/-! Ground Separation on a bounded name support gives one canonical
name for each guarded cut. The only extra guard check is that this
particular name is admitted. The membership argument is adapted from
YesMetaZFC Model/Forcing/Extension/Choice.lean (fdf328e5, Apache-2.0). -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel
universe u
variable {M : Structure.{u}} {K : Guard} {P : Order M}
variable (A : Pool K P) {G : M.Domain → Prop} (Z : M.Models ZF)
  (g : Generic_d M P.B P.R P.z G)
local_alias "W" => model A G

variable {n : Nat}

/-- A support obligation about names only. It is independent of the
chosen generic. No existence or truth clause occurs here. -/
def CutStable (K : Guard) (P : Order M) : Prop :=
  ∀ {n} (φ : Formula 1 (n+1)), φ.FreeClosed → ∀ ρ : Env M n,
    (∀ i, Allowed K P (ρ.bound i)) → ∀ t, Allowed K P t →
    ∀ q, Name_d M P.B q →
    (∀ a p, Entry_d M a p q ↔ M.mem p P.B ∧ Source_d M P.R t a p ∧
      forces K P φ (ρ.push a) p) → Allowed K P q

private def cutIndex : Fin (n+1+4) → Fin (n+4+2) :=
  Fin.cases 0 (Fin.cases 2 (Fin.cases 3 (Fin.cases 4
    (Fin.cases 1 (fun i => i.succ.succ.succ.succ.succ.succ)))))

include Z in
theorem cutName (stable : CutStable K P) (φ : Formula 1 (n+1)) (fc : φ.FreeClosed)
    (ρ : Env M n) (adm : ∀ i, Allowed K P (ρ.bound i)) {t} (ht : Allowed K P t)
    {S} (hs : M.mem t S) (supp : Supp_d M P.B S) :
    ∃ q, Allowed K P q ∧
      (∀ v, M.mem v q → ∃ a p, M.mem a S ∧ M.mem p P.B ∧ KPair_d M v a p) ∧
      ∀ a p, Entry_d M a p q ↔ M.mem p P.B ∧ Source_d M P.R t a p ∧
        forces K P φ (ρ.push a) p := by
  let δ := (((ρ.push t).push P.B).push P.R).push P.z
  let ψ : BinarySchema (n+4) :=
    ⟨Definitional.ClosedFormula.of_open
      (.conj (source_m (.bound 3) (.bound 5) (.bound 1) .newest)
        ((translate K φ).rename cutIndex))
      ⟨by simp -implicitDefEqProofs,by simp -implicitDefEqProofs [closed K φ fc]⟩⟩
  have read a p : ψ.denote δ a p ↔ Source_d M P.R t a p ∧ forces K P φ (ρ.push a) p := by
    simp only [ψ,BinarySchema.read_open,Formula.satisfies_conj_iff,source_sat_l M Z.1,
      Formula.satisfies_rename]
    apply and_congr Iff.rfl
    exact Formula.closed_env_l _ (closed K φ fc) (η := fenv_l (ρ.push a) P.B P.R P.z p)
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun _ => rfl)))))))
  obtain ⟨q,nq,raw,rows⟩ := name_comp_l M Z ψ δ P.B S (fun a ha => ⟨S,ha,supp⟩)
  have spec (a p) : Entry_d M a p q ↔ M.mem p P.B ∧ Source_d M P.R t a p ∧
      forces K P φ (ρ.push a) p := by
    rw [rows,read]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨_,edge,_⟩ := h.2.1
    exact (supp_entry_l M supp hs edge).1
  refine ⟨q,stable φ fc ρ adm t ht q nq spec,?_,spec⟩
  intro v hv
  obtain ⟨a,p,ha,hp,pair,_⟩ := (raw v).mp hv
  exact ⟨a,p,ha,hp,pair⟩

include Z g in
theorem cut (stable : CutStable K P) (φ : Formula 1 (n+1)) (fc : φ.FreeClosed)
    (η : Env W n) {t} {X : W.Domain} (v : value A t X)
    {S} (hs : M.mem t S) (supp : Supp_d M P.B S) :
    ∃ (q : M.Domain) (Y : W.Domain), value A q Y ∧
      (∀ r, M.mem r q → ∃ a p, M.mem a S ∧ M.mem p P.B ∧ KPair_d M r a p) ∧
      ∀ x, W.mem x Y ↔ W.mem x X ∧ Formula.satisfies (η.push x) φ := by
  obtain ⟨ρ,hρ⟩ := parameters A η
  obtain ⟨q,hq,raw,rows⟩ := cutName Z stable φ fc ρ (fun i => (hρ i).1) v.1 hs supp
  obtain ⟨Y,vy⟩ := valExists (G := G) A hq
  refine ⟨q,Y,vy,raw,fun x => ?_⟩
  have ev (a) (ax : value A a x) :=
    evaluation A Z g φ fc (ρ.push a) (η.push x) (Fin.cases ax hρ)
  constructor
  · intro h
    obtain ⟨a,p,ap,hp,va⟩ := (qval_mem_l P.laws Z g vy.2).mp h
    obtain ⟨_,src,f⟩ := (rows a p).mp ap
    exact ⟨source_val_l P.laws Z g v.2 va src hp,
      (ev a ⟨A.child hq ap,va⟩).2.mp ⟨p,hp,f⟩⟩
  · rintro ⟨hx,hφ⟩
    obtain ⟨a,b,ab,hb,va⟩ := (qval_mem_l P.laws Z g v.2).mp hx
    have reg := ev a ⟨A.child v.1 ab,va⟩
    obtain ⟨p,hp,f⟩ := reg.2.mpr hφ
    obtain ⟨d,hd,db,dp⟩ := g.directed _ _ hb hp
    have good := g.proper _ hd
    have moved := reg.1.1 p d (g.proper p hp).1 ⟨good.1,good.2,dp⟩ f
    exact (qval_mem_l P.laws Z g vy.2).mpr
      ⟨a,d,(rows _ _).mpr ⟨good.1,⟨b,ab,db⟩,moved⟩,hd,va⟩

include Z g in
theorem separation (stable : CutStable K P) (φ : Formula 1 (n+1)) (fc : φ.FreeClosed)
    (η : Env W n) (X : W.Domain) :
    ∃ Y, ∀ x, W.mem x Y ↔ W.mem x X ∧ Formula.satisfies (η.push x) φ := by
  obtain ⟨t,vt⟩ := representative A X
  obtain ⟨_,hs,supp⟩ := vt.1.1
  obtain ⟨_,Y,_,_,eq⟩ := cut A Z g stable φ fc η vt hs supp
  exact ⟨Y,eq⟩
end KY.Guarded
