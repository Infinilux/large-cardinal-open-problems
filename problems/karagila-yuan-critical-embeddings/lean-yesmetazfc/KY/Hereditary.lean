import KY.SymmetricZF

/-! Internal finite-support tests can be closed hereditarily without
external recursion through a possibly ill-founded membership relation.
A certificate is one ground set of names closed under taking children. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel
universe u
variable {M : Structure.{u}} {K : Guard} {P : Order M}
variable (A : Pool K P) {G : M.Domain → Prop} (Z : M.Models ZF)
  (g : Generic_d M P.B P.R P.z G)
local_alias "W" => model A G

private def skipSet : Fin 5 → Fin 6 := Fin.cases 0 (fun i => i.succ.succ)

noncomputable def hsGuard (K : Guard) : Guard where
  body := .existsE (.conj (.mem (.bound 1) .newest)
    (.forallE (.imp (.mem .newest (.bound 1))
      (.conj ((test K (n := 0)).rename skipSet)
        (.forallE (.forallE (.imp (entry_m (.bound 1) .newest (.bound 2))
          (.mem (.bound 1) (.bound 3)))))))))
  closed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,testClosed]

def Certificate (K : Guard) (P : Order M) (S : M.Domain) : Prop :=
  ∀ a, M.mem a S → Allowed K P a ∧ ∀ s p, Entry_d M s p a → M.mem s S

include Z
theorem hsRead {t : M.Domain} : Allowed (hsGuard K) P t ↔
    ∃ S, M.mem t S ∧ Certificate K P S := by
  let σ : Env M 0 := ⟨Fin.elim0,fun _ => t⟩
  let ρ := fenv_l σ P.B P.R P.z t
  have rd : Formula.satisfies ρ (hsGuard K).body ↔ ∃ S, M.mem t S ∧ Certificate K P S := by
    simp only [hsGuard,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_rename,entry_sat_l M Z.1]
    refine exists_congr fun S => and_congr Iff.rfl (forall_congr' fun a =>
      imp_congr_right fun _ => and_congr ?_ Iff.rfl)
    have eq : (((ρ.push S).push a).reindex skipSet) = ρ.push a := by
      rw [Env.mk.injEq]
      exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
    rw [eq]
    exact testRead K M Z.1 _ _ _ σ _ _
  refine ⟨fun h => rd.mp h.2,fun h => ⟨?_,rd.mpr h⟩⟩
  obtain ⟨S,ht,c⟩ := h
  exact (c t ht).1.1

theorem hsChild {t s p : M.Domain} (ht : Allowed (hsGuard K) P t)
    (edge : Entry_d M s p t) : Allowed (hsGuard K) P s := by
  obtain ⟨S,h,c⟩ := (hsRead Z).mp ht
  exact (hsRead Z).mpr ⟨S,(c t h).2 _ _ edge,c⟩

theorem hsRoot {t : M.Domain} (ht : Allowed (hsGuard K) P t) : Allowed K P t := by
  obtain ⟨S,h,c⟩ := (hsRead Z).mp ht
  exact (c t h).1

theorem hsBuild {t : M.Domain} (ht : Allowed K P t)
    (kids : ∀ s p, Entry_d M s p t → Allowed (hsGuard K) P s) : Allowed (hsGuard K) P t := by
  obtain ⟨S,ts,supp⟩ := ht.1
  obtain ⟨D,hd⟩ := System.admittedPart Z (hsGuard K) P S
  obtainₛ U,hu := ⟪D ∪ {t}⟫
  refine (hsRead Z).mpr ⟨U,(hu t).mpr (.inr rfl),fun a ha => ?_⟩
  rcases (hu a).mp ha with h | rfl
  · obtain ⟨as',adm⟩ := (hd a).mp h
    exact ⟨hsRoot Z adm,fun s p edge => (hu s).mpr (.inl ((hd s).mpr
      ⟨(supp_entry_l M supp as' edge).1,hsChild Z adm edge⟩))⟩
  · exact ⟨ht,fun s p edge => (hu s).mpr (.inl ((hd s).mpr
      ⟨(supp_entry_l M supp ts edge).1,kids s p edge⟩))⟩

theorem hsMap {F t u : M.Domain} (aut : Symmetry K P F)
    (ht : Allowed (hsGuard K) P t) (tu : Nmap_d M F t u) :
    Allowed (hsGuard K) P u := by
  obtain ⟨S,ts,c⟩ := (hsRead Z).mp ht
  obtainₛ H,hh := ⟪{F,F}⟫
  obtain ⟨T,hT⟩ := System.orbit Z S H
  have hf := (hh F).mpr (.inl rfl)
  refine (hsRead Z).mpr ⟨T,(hT u).mpr ⟨t,ts,F,hf,tu⟩,fun a ha => ?_⟩
  obtain ⟨b,hb,J,hj,ba⟩ := (hT a).mp ha
  have eq : J = F := ((hh J).mp hj).elim id id
  subst J
  have adm := (c b hb).1
  refine ⟨(aut.stable adm.1 ba).mp adm,fun s p edge => ?_⟩
  obtain ⟨x,q,xq,xs,_⟩ := (nmap_entry_l M Z.1 (check_ind_l M Z)
    (KP.exists_pair (ZF.modelsKP Z)) ba s p).mp edge
  exact (hT s).mpr ⟨x,(c b hb).2 x q xq,F,hf,xs⟩
end KY.Guarded
