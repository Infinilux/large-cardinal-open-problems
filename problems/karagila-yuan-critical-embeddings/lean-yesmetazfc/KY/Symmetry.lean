import KY.PoolZF
import YesMetaZFC.Model.Forcing.Automorphism.RealSetName

/-! Automorphism invariance of guarded forcing. Adapted from
YesMetaZFC Model/Forcing/Automorphism/RealSetName.lean at fdf328e5
(Apache-2.0). The quantified domain here is the guard, so the two
directions require transport of admissibility. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel
universe u
variable {M : Structure.{u}} {K : Guard} {P : Order M}
variable (A : Pool K P) {G : M.Domain → Prop} (Z : M.Models ZF)
  (g : Generic_d M P.B P.R P.z G)
local_alias "W" => model A G

variable {F : M.Domain}

structure Symmetry (K : Guard) (P : Order M) (F : M.Domain) : Prop where
  aut : Aut_d M P.B P.R P.z F
  stable : ∀ {s t}, Name_d M P.B s → Nmap_d M F s t → (Allowed K P s ↔ Allowed K P t)

variable (h : Symmetry K P F)
include h
private theorem negMap {D E : M.Domain → Prop}
    (tr : ∀ p q, Entry_d M p q F → (D p ↔ E q)) {p q} (pq : Entry_d M p q F) :
    Neg_d M P.B P.R P.z D p ↔ Neg_d M P.B P.R P.z E q := by
  constructor
  · intro no y hy yes
    obtain ⟨x,xy⟩ := h.aut.onto y hy.1
    exact no x ((aut_below_l h.aut pq xy).mpr hy) ((tr x y xy).mpr yes)
  · intro no x hx yes
    obtain ⟨y,xy⟩ := h.aut.total x hx.1
    exact no y ((aut_below_l h.aut pq xy).mp hx) ((tr x y xy).mp yes)

include Z
private theorem allMap {D E : M.Domain → Prop}
    (tr : ∀ x y, Allowed K P x → Nmap_d M F x y → (D x ↔ E y)) :
    (∀ x, Allowed K P x → D x) ↔ ∀ y, Allowed K P y → E y := by
  constructor
  · intro d y hy
    obtain ⟨x,hx,xy⟩ := aut_nmap_onto_l Z h.aut hy.1
    have ax := (h.stable hx xy).mpr hy
    exact (tr x y ax xy).mp (d x ax)
  · intro e x hx
    obtain ⟨y,xy⟩ := nmap_exists_l M Z F x
    exact (tr x y hx xy).mpr (e y ((h.stable hx.1 xy).mp hx))

private theorem guardedMap {a n} (φ : Formula a n) (ρ η : Env M n)
    (adm : ∀ t : Term n, Allowed K P (t.eval ρ))
    (maps : ∀ t : Term n, Nmap_d M F (t.eval ρ) (t.eval η))
    {p q} (pq : Entry_d M p q F) :
    Code_d M P.B P.R P.z (translate K φ) ρ p ↔
    Code_d M P.B P.R P.z (translate K φ) η q := by
  have push {n} {ρ : Env M n} (r : ∀ t : Term n, Allowed K P (t.eval ρ))
      {x} (hx : Allowed K P x) : ∀ t : Term (n+1), Allowed K P (t.eval (ρ.push x)) := by
    intro t
    cases t with
    | free i => exact r (.free i)
    | bound i => exact Fin.cases hx (fun i => r (.bound i)) i
  have pair {n} {ρ η : Env M n} (r : ∀ t : Term n, Nmap_d M F (t.eval ρ) (t.eval η))
      {x y} (xy : Nmap_d M F x y) :
      ∀ t : Term (n+1), Nmap_d M F (t.eval (ρ.push x)) (t.eval (η.push y)) := by
    intro t
    cases t with
    | free i => exact r (.free i)
    | bound i => exact Fin.cases xy (fun i => r (.bound i)) i
  have neg := @negMap M K P F h
  have conj {D E V W : M.Domain → Prop}
      (r : ∀ p q, Entry_d M p q F → (D p ↔ E q))
      (s : ∀ p q, Entry_d M p q F → (V p ↔ W q)) :=
    fun p q pq => and_congr (r p q pq) (s p q pq)
  induction φ generalizing p q with
  | falsum => simp only [translate,Code_d,Formula.satisfies_falsum_iff]
  | truth => simp only [translate,Code_d,Formula.satisfies_truth_iff]
  | mem s t =>
    simp only [translate,code_mem_l M Z.1]
    exact aut_mem_force_l Z h.aut (adm s).1 (adm t).1 (maps s) (maps t) pq
  | atom r _ ts =>
    cases r
    · simp only [translate,code_eq_l M Z.1]
      exact aut_eq_force_l Z h.aut (adm (ts 0)).1 (adm (ts 1)).1 (maps _) (maps _) pq
    · simp only [translate,everyRead K M Z.1,imp_code_m,code_neg_l M Z.1,Neg_d,
        code_conj_l,code_mem_l M Z.1,Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
      apply allMap Z h
      intro x y hx xy
      have hm (t : Term _) (p q) (r : Entry_d M p q F) :=
        aut_mem_force_l Z h.aut hx.1 (adm t).1 xy (maps t) r
      simpa only [Neg_d] using neg (conj (hm (ts 0)) (fun _ _ r => neg (hm (ts 1)) r)) pq
  | neg φ ih =>
    simp only [translate,code_neg_l M Z.1]
    exact neg (fun _ _ r => ih ρ η adm maps r) pq
  | conj φ ψ ih jh =>
    simp only [translate,code_conj_l]
    exact and_congr (ih ρ η adm maps pq) (jh ρ η adm maps pq)
  | disj φ ψ ih jh =>
    simp only [translate,code_neg_l M Z.1,Neg_d,code_conj_l]
    simpa only [Neg_d] using neg (conj (fun _ _ r => neg (fun _ _ s => ih ρ η adm maps s) r)
      (fun _ _ r => neg (fun _ _ s => jh ρ η adm maps s) r)) pq
  | imp φ ψ ih jh =>
    simp only [translate,imp_code_m,code_neg_l M Z.1,Neg_d,code_conj_l]
    simpa only [Neg_d] using neg (conj (fun _ _ r => ih ρ η adm maps r)
      (fun _ _ r => neg (fun _ _ s => jh ρ η adm maps s) r)) pq
  | iff φ ψ ih jh =>
    simp only [translate,imp_code_m,code_neg_l M Z.1,Neg_d,code_conj_l]
    simpa only [Neg_d] using and_congr
      (neg (conj (fun _ _ r => ih ρ η adm maps r)
        (fun _ _ r => neg (fun _ _ s => jh ρ η adm maps s) r)) pq)
      (neg (conj (fun _ _ r => jh ρ η adm maps r)
        (fun _ _ r => neg (fun _ _ s => ih ρ η adm maps s) r)) pq)
  | forallE φ ih =>
    simp only [translate,everyRead K M Z.1]
    exact allMap Z h (fun x y hx xy => ih (ρ.push x) (η.push y) (push adm hx) (pair maps xy) pq)
  | existsE φ ih =>
    simp only [translate,code_neg_l M Z.1,Neg_d,everyRead K M Z.1]
    simpa only [Neg_d] using neg (fun _ _ r => allMap Z h (fun x y hx xy => neg
      (fun _ _ s => ih (ρ.push x) (η.push y) (push adm hx) (pair maps xy) s) r)) pq

theorem symmetry {n} (φ : Formula 1 n) (fc : φ.FreeClosed) (ρ η : Env M n)
    (adm : ∀ i, Allowed K P (ρ.bound i))
    (maps : ∀ i, Nmap_d M F (ρ.bound i) (η.bound i))
    (t : M.Domain) (ht : Allowed K P t)
    {p q} (pq : Entry_d M p q F) :
    forces K P φ ρ p ↔ forces K P φ η q := by
  obtain ⟨u,tu⟩ := nmap_exists_l M Z F t
  let r : Env M n := ⟨ρ.bound,fun _ => t⟩
  let s : Env M n := ⟨η.bound,fun _ => u⟩
  have tr := guardedMap Z h φ r s
    (fun a => by cases a with | free _ => exact ht | bound i => exact adm i)
    (fun a => by cases a with | free _ => exact tu | bound i => exact maps i) pq
  have changeFree (a b : Env M n) (eq : a.bound = b.bound) (x) :
      forces K P φ a x ↔ forces K P φ b x := by
    cases a
    cases b
    cases eq
    exact Formula.closed_env_l _ (closed K φ fc) rfl
  exact (changeFree ρ r rfl p).trans (tr.trans (changeFree s η rfl q))
end KY.Guarded
