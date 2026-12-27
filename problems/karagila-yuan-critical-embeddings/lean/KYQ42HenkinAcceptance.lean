import KYQ42HenkinStages

/-! Acceptance with finite environments of actual Henkin variable names.
All statements use the same consistent chain. -/
namespace KYGroundModel.Q42Henkin

open KaragilaYuan.InternalLos
open Q42Deduction
open scoped Classical

set_option maxHeartbeats 1250000
set_option Elab.async false

def Fits {n m : ℕ} (ρ : Fin n → ℕ) : Prop := ∀ i, ρ i < m

def place {n m : ℕ} {ρ : Fin n → ℕ} (h : Fits (m:=m) ρ) : Fin n → Fin m :=
  fun i => ⟨m-1-ρ i,by have := h i; omega⟩

theorem fits_mono {n m k : ℕ} {ρ : Fin n → ℕ} (h : Fits (m:=m) ρ) (hm : m ≤ k) :
    Fits (m:=k) ρ :=
  fun i => (h i).trans_le hm

theorem fits_some {n} (ρ : Fin n → ℕ) : ∃ m, Fits (m:=m) ρ := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih (fun i => ρ i.succ)
    refine ⟨max (ρ 0 + 1) m,fun i => ?_⟩
    exact Fin.cases ((Nat.lt_succ_self _).trans_le (Nat.le_max_left _ _))
      (fun j => (hm j).trans_le (Nat.le_max_right _ _)) i

theorem place_forward {n m k} {ρ : Fin n → ℕ} (h : Fits (m:=m) ρ) (hm : m≤k) :
    forward hm ∘ place h = place (fits_mono h hm) := by
  funext i
  apply Fin.ext
  have hi := h i
  simp only [Function.comp_apply,place,forward]
  omega

theorem fits_extend {n m} {ρ : Fin n → ℕ} (h : Fits (m:=m) ρ) :
    Fits (m:=m+1) (extend m ρ) :=
  fun i => Fin.cases (Nat.lt_succ_self m) (fun j => (h j).trans (Nat.lt_succ_self m)) i

theorem place_extend_fresh {n m} {ρ : Fin n → ℕ} (h : Fits (m:=m) ρ) :
    place (fits_extend h) = binderRename (place h) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · apply Fin.ext
    change m+1-1-m = 0
    omega
  · apply Fin.ext
    have hj := h j
    change m+1-1-ρ j = m-1-ρ j+1
    omega

theorem place_plug {n m} {ρ : Fin n → ℕ} (h : Fits (m:=m) ρ) (i : Fin n) :
    let h' : Fits (m:=m) (extend (ρ i) ρ) :=
      fun j => Fin.cases (h i) (fun k => h k) j
    place h' = Fin.cases (place h i) id ∘ binderRename (place h) := by
  dsimp only
  funext j
  exact Fin.cases rfl (fun k => rfl) j

variable {T : Set (Formula 0)} (hc : SyntacticallyConsistent T)

def Accepts {n} (φ : Formula n) (ρ : Fin n → ℕ) : Prop :=
  ∃ m, ∃ h : Fits (m:=m) ρ, Derives T (stage T hc m) (rename (place h) φ)

theorem accepts_transport {n m k} {φ : Formula n} {ρ : Fin n → ℕ} (h : Fits (m:=m) ρ) (hm : m≤k)
    (d : Derives T (stage T hc m) (rename (place h) φ)) :
    Derives T (stage T hc k) (rename (place (fits_mono h hm)) φ) := by
  have hd := stage_transport hc hm d
  rwa [rename_comp,place_forward] at hd

theorem accepts_common {n} {φ ψ : Formula n} {ρ : Fin n → ℕ}
    (hφ : Accepts hc φ ρ) (hψ : Accepts hc ψ ρ) :
    ∃ m, ∃ h : Fits (m:=m) ρ,
      Derives T (stage T hc m) (rename (place h) φ) ∧ Derives T (stage T hc m) (rename (place h) ψ) := by
  obtain ⟨m,hm,hφ⟩ := hφ
  obtain ⟨k,hk,hψ⟩ := hψ
  exact ⟨max m k,fits_mono hm (Nat.le_max_left _ _),accepts_transport hc hm (Nat.le_max_left _ _) hφ,
    accepts_transport hc hk (Nat.le_max_right _ _) hψ⟩

theorem accepts_compatible {n} {φ : Formula n} {ρ : Fin n → ℕ} (hφ : Accepts hc φ ρ)
    (hn : Accepts hc (.not φ) ρ) : False := by
  obtain ⟨m,h,d,dn⟩ := accepts_common hc hφ hn
  exact stage_consistent T hc m (.notElim dn d)

theorem accepts_total {n} (φ : Formula n) (ρ : Fin n → ℕ) :
    Accepts hc φ ρ ∨ Accepts hc (.not φ) ρ := by
  obtain ⟨k,hk⟩ := fits_some ρ
  obtain ⟨m,hm,hquery⟩ := query_fair (rename (place hk) φ)
  have er : query m = rename (place (fits_mono hk hm)) φ := by
    rwa [rename_comp,place_forward] at hquery
  have hstep := stage_decides T hc m
  have e : weaken (query m) =
      rename (place (fits_mono hk (hm.trans (Nat.le_succ _)))) φ := by
    have es : forward (Nat.le_succ m) = Fin.succ := by
      rw [forward_step (le_rfl (a:=m)),forward_refl]
      rfl
    rw [er,weaken,rename_comp,← es,place_forward (fits_mono hk hm) (Nat.le_succ m)]
  rcases hstep with ⟨hφ,_⟩|hneg
  · exact .inl ⟨m+1,fits_mono hk (hm.trans (Nat.le_succ _)),.assume _ (e ▸ hφ)⟩
  · have en : weaken (.not (query m)) =
        rename (place (fits_mono hk (hm.trans (Nat.le_succ _)))) (.not φ) := congrArg Formula.not e
    exact .inr ⟨m+1,fits_mono hk (hm.trans (Nat.le_succ _)),.assume _ (en ▸ hneg)⟩

theorem accepts_not {n} (φ : Formula n) (ρ : Fin n → ℕ) :
    Accepts hc (.not φ) ρ ↔ ¬ Accepts hc φ ρ :=
  ⟨fun h ha => accepts_compatible hc ha h,fun h =>
    (accepts_total hc φ ρ).resolve_left h⟩

theorem accepts_and {n} (φ ψ : Formula n) (ρ : Fin n → ℕ) :
    Accepts hc (.and φ ψ) ρ ↔ Accepts hc φ ρ ∧ Accepts hc ψ ρ := by
  constructor
  · rintro ⟨m,h,d⟩
    exact ⟨⟨m,h,.andLeft d⟩,⟨m,h,.andRight d⟩⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨m,hm,d₁,d₂⟩ := accepts_common hc ha hb
    exact ⟨m,hm,.andIntro d₁ d₂⟩

theorem accepts_exists {n} (φ : Formula (n+1)) (ρ : Fin n → ℕ) :
    Accepts hc (.ex φ) ρ ↔ ∃ a : ℕ, Accepts hc φ (extend a ρ) := by
  constructor
  · intro h
    obtain ⟨k,hk,d⟩ := h
    obtain ⟨m,hm,hquery⟩ := query_fair (rename (place hk) (Formula.ex φ))
    let h' : Fits (m:=m) ρ := fits_mono hk hm
    have er : query m = Formula.ex (rename (binderRename (place h')) φ) := by
      rw [hquery,rename_comp,place_forward]
      rfl
    have d' : Derives T (stage T hc m) (query m) := er.symm ▸ accepts_transport hc hk hm d
    have dnext : Derives T (stage T hc (m+1)) (weaken (query m)) :=
      derives_context_mono (derives_rename d' Fin.succ) (by
        intro θ ht
        obtain ⟨ψ,hψ,rfl⟩ := List.mem_map.mp ht
        exact stage_contains T hc hψ)
    have hnext := stage_decides T hc m
    rcases hnext with ⟨_,hb⟩|hn
    · let hw : Fits (m:=m+1) (extend m ρ) := fits_extend h'
      have hbody : Derives T (stage T hc (m+1)) (rename (binderRename (place h')) φ) :=
        .assume _ (hb _ er)
      have hf : rename (place hw) φ = rename (binderRename (place h')) φ :=
        congrArg (fun slots => rename slots φ) (place_extend_fresh h')
      exact ⟨m,m+1,hw,hf.symm ▸ hbody⟩
    · exact (stage_consistent T hc (m+1) (.notElim (.assume _ hn) dnext)).elim
  · rintro ⟨a,k,hk,d⟩
    let m := k+1
    have hm : k≤m := Nat.le_succ _
    have h₁ : Fits (m:=m) (extend a ρ) := fits_mono hk hm
    have h₂ : Fits (m:=m) ρ := fun i => h₁ i.succ
    let i : Fin m := ⟨m-1-a,by have := h₁ 0; omega⟩
    refine ⟨m,h₂,Derives.exIntro i ?_⟩
    have e : Fin.cases i id ∘ binderRename (place h₂) = place h₁ := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    rw [plug,rename_comp,e]
    exact accepts_transport hc hk hm d

theorem accepts_theory {φ : Formula 0} (hφ : φ ∈ T) : Accepts hc φ Axioms.emptyEnv := by
  refine ⟨0,fun i => Fin.elim0 i,?_⟩
  have e : (place (ρ:=(Axioms.emptyEnv : Fin 0 → ℕ)) (m:=0) (fun i => Fin.elim0 i)) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  rw [e]
  exact .theory φ hφ

#print axioms accepts_total
#print axioms accepts_exists
#print axioms accepts_theory
end KYGroundModel.Q42Henkin
