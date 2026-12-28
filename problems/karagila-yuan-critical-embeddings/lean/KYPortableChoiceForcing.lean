import KYPortableCohenApart

set_option Elab.async false
set_option maxHeartbeats 2100000

/-! The exact finite standard forcing formulas read by the local
no-choice argument. The incompatibility is proved by forcing rules
alone, not by positing another generic through a common extension. -/

namespace KaragilaYuan.SyntacticForcingModel

open InternalLos KYGroundModel FiniteRowTransfer GroundDischarge GroundHS
open GroundOrbit (relabel)

universe u v
variable {P : Type u} {A : Type v} [Preorder P] (B : Frame P A)

theorem force_relabel_native {n m : ℕ} (φ : Formula n) (f : Fin n → Fin m)
    (p : P) (σ : Fin m → A) :
    Force B (relabel f φ) p σ ↔ Force B φ p (σ ∘ f) := by
  induction φ generalizing m p with
  | eq i j => rfl
  | mem i j => rfl
  | not φ ih =>
    simp only [relabel, Force]
    exact forall_congr' (fun q => imp_congr_right (fun _ => not_congr (ih f q σ)))
  | and φ ψ ihφ ihψ =>
    simp only [relabel,Force]
    exact (ihφ f p σ).and (ihψ f p σ)
  | ex φ ih =>
    simp only [relabel,Force]
    apply forall_congr'; intro q
    apply imp_congr_right; intro hq
    apply exists_congr; intro r
    apply and_congr_right; intro hr
    apply exists_congr; intro x
    let j := GroundOrbit.liftRename f
    have env : (extend x σ) ∘ j = extend x (σ ∘ f) := by
      funext k
      exact Fin.cases rfl (fun _ => rfl) k
    exact (ih j r (extend x σ)).trans (by rw [env])

theorem force_not_all_of_not_point {n : ℕ} (φ : Formula (n+1)) (p : P)
    (ρ : Fin n → A) (a : A) (h : Force B (.not φ) p (extend a ρ)) :
    Force B (.not (Axioms.all φ)) p ρ := by
  intro q hqp hq
  apply hq q le_rfl
  intro r hrq
  exact ⟨r,le_rfl,a,force_mono B (.not φ) (extend a ρ) (hrq.trans hqp) h⟩

theorem force_not_imp_of_and_not {n : ℕ} (φ ψ : Formula n) (p : P)
    (ρ : Fin n → A) (h : Force B φ p ρ) (h' : Force B (.not ψ) p ρ) :
    Force B (.not (Axioms.imp φ ψ)) p ρ := by
  intro q hqp hq
  exact hq q le_rfl ⟨force_mono B φ ρ hqp h,force_mono B (.not ψ) ρ hqp h'⟩

def valueClaimAt : Formula 3 :=
  (functionalAt 0).and (pairMemAt 0 1 2)

theorem force_valueClaim_conflict (p : P) (f n x y : A)
    (hx : Force B valueClaimAt p ![f,n,x])
    (hy : Force B valueClaimAt p ![f,n,y])
    (hne : ∀ q, q≤p → ¬ B.eqF q x y) : False := by
  let σ : Fin 1 → A := fun _ => f
  let ρ := extend y (extend x (extend n σ))
  let px : Formula 4 := pairMemAt 3 2 1
  let py : Formula 4 := pairMemAt 3 2 0
  let cl : Formula 4 := Axioms.imp (px.and py) (.eq 1 0)
  have hx' : Force B px p ρ := by
    have e : (relabel (![3,2,1] : Fin 3 → Fin 4) (pairMemAt 0 1 2)) = px := rfl
    have read := force_relabel_native B (pairMemAt (n:=3) 0 1 2) ![3,2,1] p ρ
    have env : ρ ∘ (![3,2,1] : Fin 3 → Fin 4) = ![f,n,x] := by
      funext k; fin_cases k <;> rfl
    rw [e,env] at read
    exact read.mpr hx.2
  have hy' : Force B py p ρ := by
    have e : (relabel (![3,2,0] : Fin 3 → Fin 4) (pairMemAt 0 1 2)) = py := rfl
    have read := force_relabel_native B (pairMemAt (n:=3) 0 1 2) ![3,2,0] p ρ
    have env : ρ ∘ (![3,2,0] : Fin 3 → Fin 4) = ![f,n,y] := by
      funext k; fin_cases k <;> rfl
    rw [e,env] at read
    exact read.mpr hy.2
  have hrel : Force B (functionalAt 0) p σ := by
    have e : (relabel (fun _ : Fin 1 => (0 : Fin 3)) (functionalAt 0)) = functionalAt 0 := rfl
    have read := force_relabel_native B (functionalAt (n:=1) 0) (fun _ : Fin 1 => (0 : Fin 3)) p ![f,n,x]
    rw [e] at read
    exact read.mp hx.1
  have notCl : Force B (.not cl) p ρ :=
    force_not_imp_of_and_not B (px.and py) (.eq 1 0) p ρ ⟨hx',hy'⟩ hne
  have notAll := force_not_all_of_not_point B cl p (extend x (extend n σ)) y notCl
  have notAll' := force_not_all_of_not_point B (Axioms.all cl) p (extend n σ) x notAll
  have notAll'' := force_not_all_of_not_point B (Axioms.all (Axioms.all cl)) p σ n notAll'
  exact notAll'' p le_rfl hrel

#print axioms force_valueClaim_conflict
end KaragilaYuan.SyntacticForcingModel
