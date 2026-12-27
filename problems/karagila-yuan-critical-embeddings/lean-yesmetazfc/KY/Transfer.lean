import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasure

/-! The only formulas transported below are bounded, except for the one
outer universal quantifier over candidate choice functions. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Cof / cofCode (κ A) in M :=
  ⟪∀ γ ∈ κ, ∃ a ∈ A, γ ∈ a⟫

set_predicate Tail / tailCode (A V γ f g) in M :=
  ⟪∀ a ∈ A, γ ∈ a → ∀ x ∈ V, rd_entry0_sat_l(a,x,f) → rd_entry0_sat_l(a,x,g)⟫

set_predicate Selects / selCode (A V C n f) in M :=
  ⟪∀ a ∈ A, ∀ B ∈ V, rd_entry0_sat_l(a,B,C) → ∃ b ∈ V,
    rd_entry0_sat_l(n,b,B) ∧ ∃ x ∈ V, rd_entry0_sat_l(a,x,f) ∧ x ∈ b⟫

set_predicate Picks / picksCode (ω V B w) in M :=
  ⟪Fn0_d(ω,V,w) ∧ ∀ n ∈ ω, ∃ b ∈ V, rd_entry0_sat_l(n,b,B) ∧
    ∃ x ∈ V, rd_entry0_sat_l(n,x,w) ∧ x ∈ b⟫

set_predicate Bans / bansCode (A V C ω w) in M :=
  ⟪∀ a ∈ A, ∀ B ∈ V, rd_entry0_sat_l(a,B,C) → ¬ Picks(ω,V,B,w)⟫

theorem cofDelta {n} (κ A : Term n) : (cofCode κ A).IsDelta0 :=
  .forallMem _ (.existsMem _ (.mem _ _))
theorem tailDelta {n} (A V γ f g : Term n) : (tailCode A V γ f g).IsDelta0 :=
  .forallMem _ (.imp (.mem _ _) (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
theorem selDelta {n} (A V C i f : Term n) : (selCode A V C i f).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _)))))))
theorem picksDelta {n} (ω V B w : Term n) : (picksCode ω V B w).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _))))))
theorem bansDelta {n} (A V C ω w : Term n) : (bansCode A V C ω w).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (picksDelta ..))))

local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω X P Y Q j : M.Domain} (hw : M.IsOmega ω) (e : Spred_emb_d I ω X P Y Q j)
  (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
include Z hw e tx ty

theorem cofTransfer {κ A κ' A' : M.Domain}
    (hκ : Rd_entry_d κ κ' j) (hA : Rd_entry_d A A' j) :
    Cof κ A ↔ Cof κ' A' := by
  let φ : Formula 1 2 := cofCode (.bound 0) (.bound 1)
  have tr := spred_delta_l I Z hw e tx ty (n := 2) φ
    (by simp -implicitDefEqProofs [φ]) (cofDelta ..)
    ⟨(Fin.cases κ (fun _ => A)), fun _ => ω⟩
    ⟨(Fin.cases κ' (fun _ => A')), fun _ => ω⟩
    (Fin.cases hκ (fun _ => hA))
  simp only [φ, cofCode_sat_l] at tr
  exact tr

theorem tailTransfer {A V γ f g A' V' γ' f' g' : M.Domain}
    (hA : Rd_entry_d A A' j) (hV : Rd_entry_d V V' j) (hγ : Rd_entry_d γ γ' j) (hf : Rd_entry_d f f' j) (hg : Rd_entry_d g g' j) :
    Tail A V γ f g ↔ Tail A' V' γ' f' g' := by
  let φ : Formula 1 5 := tailCode (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have tr := spred_delta_l I Z hw e tx ty (n := 5) φ
    (by simp -implicitDefEqProofs [φ]) (tailDelta ..)
    ⟨(Fin.cases A (Fin.cases V (Fin.cases γ (Fin.cases f (fun _ => g))))), fun _ => ω⟩
    ⟨(Fin.cases A' (Fin.cases V' (Fin.cases γ' (Fin.cases f' (fun _ => g'))))), fun _ => ω⟩
    (Fin.cases hA (Fin.cases hV (Fin.cases hγ (Fin.cases hf (fun _ => hg)))))
  simp only [φ, tailCode_sat_l Z.1] at tr
  exact tr

theorem selTransfer {A V C i f A' V' C' i' f' : M.Domain}
    (hA : Rd_entry_d A A' j) (hV : Rd_entry_d V V' j) (hC : Rd_entry_d C C' j) (hi : Rd_entry_d i i' j) (hf : Rd_entry_d f f' j) :
    Selects A V C i f ↔ Selects A' V' C' i' f' := by
  let φ : Formula 1 5 := selCode (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have tr := spred_delta_l I Z hw e tx ty (n := 5) φ
    (by simp -implicitDefEqProofs [φ]) (selDelta ..)
    ⟨(Fin.cases A (Fin.cases V (Fin.cases C (Fin.cases i (fun _ => f))))), fun _ => ω⟩
    ⟨(Fin.cases A' (Fin.cases V' (Fin.cases C' (Fin.cases i' (fun _ => f'))))), fun _ => ω⟩
    (Fin.cases hA (Fin.cases hV (Fin.cases hC (Fin.cases hi (fun _ => hf)))))
  simp only [φ, selCode_sat_l Z.1] at tr
  exact tr

theorem bansTransfer {A V C W A' V' C' W' : M.Domain}
    (hA : Rd_entry_d A A' j) (hV : Rd_entry_d V V' j) (hC : Rd_entry_d C C' j) (hW : Rd_entry_d W W' j) :
    (∀ w, M.mem w X → Bans A V C W w) ↔ (∀ w, M.mem w Y → Bans A' V' C' W' w) := by
  let φ : Formula 1 5 := bansCode (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
  have tr := spred_forall_delta_l I Z hw e tx ty (n := 4) φ
    (by simp -implicitDefEqProofs [φ]) (bansDelta ..)
    ⟨(Fin.cases A (Fin.cases V (Fin.cases C (fun _ => W)))), fun _ => ω⟩
    ⟨(Fin.cases A' (Fin.cases V' (Fin.cases C' (fun _ => W')))), fun _ => ω⟩
    (Fin.cases hA (Fin.cases hV (Fin.cases hC (fun _ => hW))))
  simp only [φ, bansCode_sat_l Z.1] at tr
  exact tr

end KY
