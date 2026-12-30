module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Aleph

@[expose] public section

open Set Cardinal Ordinal
open scoped Cardinal Ordinal
noncomputable section
namespace LocalCompactness

/-!
# Feller–Holy Question 29, first bullet
The selector argument for local compactness of L_{ω₁,ω}.
The vocabulary and each fragment are measured by actual cardinals.
No bound is placed on the size of the entire theory.
-/
abbrev Bits := ℕ → Bool

/-- The part of the semantics of L_{ω₁,ω} used in the selector construction. -/
structure Logic where
  Lang : Type 1
  Sym : Lang → Type
  Sent : Lang → Type
  Model : Lang → Type 1
  sat : ∀ {L}, Model L → Sent L → Prop
  neg : ∀ {L}, Sent L → Sent L
  imp : ∀ {L}, Sent L → Sent L → Sent L
  conj : ∀ {L}, (ℕ → Sent L) → Sent L
  negate : ∀ {L} (M : Model L) φ, sat M (neg φ) ↔ ¬ sat M φ
  imply : ∀ {L} (M : Model L) φ ψ, sat M (imp φ ψ) ↔ (sat M φ → sat M ψ)
  countable : ∀ {L} (M : Model L) φ, sat M (conj φ) ↔ ∀ n, sat M (φ n)
  imp_inj : ∀ {L} (φ : Sent L), Function.Injective (imp φ)

variable (D : Logic)

def Sat {L : D.Lang} (T : Set (D.Sent L)) := ∃ M : D.Model L, ∀ φ ∈ T, D.sat M φ

def Local {L : D.Lang} (κ : Cardinal) (T : Set (D.Sent L)) :=
  ∀ Δ : Set (D.Sent L), Δ ⊆ T → #Δ < κ → Sat D Δ

def Compact (κ : Cardinal) := ∀ (L : D.Lang), #(D.Sym L) ≤ κ →
  ∀ T : Set (D.Sent L), Local D κ T → Sat D T

/-- Disjoint renaming, restriction and expansion on the same domain.
The n-th auxiliary atom is P_n(c). -/
structure Joined {I : Type} (L : I → D.Lang) where
  lang : D.Lang
  size : #(D.Sym lang) ≤ #(Σ i, D.Sym (L i)) + ℵ₀
  atom : ℕ → D.Sent lang
  rename : ∀ i, D.Sent (L i) ↪ D.Sent lang
  reduct : ∀ i, D.Model lang → D.Model (L i)
  truth : ∀ i M φ, D.sat M (rename i φ) ↔ D.sat (reduct i M) φ
  expand : ∀ i r (M : D.Model (L i)), ∃ N : D.Model lang,
    (∀ n, D.sat N (atom n) ↔ (r : Bits) n = true) ∧ reduct i N = M

variable {D} {I : Type} {L : I → D.Lang} (J : Joined D L)

def pattern (r : Bits) := D.conj (fun n => if r n then J.atom n else D.neg (J.atom n))

theorem realizes (N : D.Model J.lang) (r : Bits) :
    D.sat N (pattern J r) ↔ ∀ n, D.sat N (J.atom n) ↔ r n = true := by
  rw [pattern, D.countable]
  apply forall_congr'
  intro n
  cases h : r n <;> simp [D.negate]

def guarded (r : Bits) (i : I) (φ : D.Sent (L i)) := D.imp (pattern J r) (J.rename i φ)

def combined (T : ∀ i, Set (D.Sent (L i))) (b : Bits → I) : Set (D.Sent J.lang) :=
  {ψ | ∃ (r : Bits) (φ : D.Sent (L (b r))), φ ∈ T (b r) ∧ guarded J r (b r) φ = ψ}

theorem unsat (T : ∀ i, Set (D.Sent (L i))) (bad : ∀ i, ¬ Sat D (T i)) (b : Bits → I) :
    ¬ Sat D (combined J T b) := by
  classical
  rintro ⟨N,h⟩
  let r : Bits := fun n => decide (D.sat N (J.atom n))
  have yes : D.sat N (pattern J r) := (realizes J N r).mpr fun n => by simp [r]
  apply bad (b r)
  refine ⟨J.reduct (b r) N,fun φ m => ?_⟩
  have q := h _ ⟨r,φ,m,rfl⟩
  exact (J.truth _ _ _).mp ((D.imply _ _ _).mp q yes)

theorem fragment (κ : Cardinal) (k : I → Cardinal) (cof : ∀ c < κ, ∃ i, c < k i)
    (T : ∀ i, Set (D.Sent (L i))) (good : ∀ i, Local D (k i) (T i))
    (b : Bits → I) (onto : Function.Surjective b) : Local D κ (combined J T b) := by
  intro Δ sub small
  obtain ⟨i, hi⟩ := cof _ small
  obtain ⟨r,rfl⟩ := onto i
  let A := T (b r) ∩ (guarded J r (b r)) ⁻¹' Δ
  have inj : Function.Injective (guarded J r (b r)) :=
    (D.imp_inj _).comp (J.rename _).injective
  have little : #A < k (b r) := lt_of_le_of_lt
    ((mk_le_mk_of_subset inter_subset_right).trans (mk_preimage_of_injective _ Δ inj)) hi
  obtain ⟨M,hM⟩ := good (b r) A inter_subset_left little
  obtain ⟨N,bits,red⟩ := J.expand (b r) r M
  refine ⟨N, ?_⟩
  intro ψ m
  obtain ⟨u,φ,member,rfl⟩ := sub m
  apply (D.imply _ _ _).mpr
  intro pos
  have same : u = r := by
    funext n
    exact Bool.eq_iff_iff.mpr (((realizes J N u).mp pos n).symm.trans (bits n))
  subst u
  rw [J.truth, red]
  exact hM φ ⟨member,m⟩

private theorem symbols {κ : Cardinal} (inf : ℵ₀ ≤ κ) (hi : #I ≤ κ)
    (size : ∀ i, #(D.Sym (L i)) ≤ κ) : #(D.Sym J.lang) ≤ κ := by
  have u : #(Σ i, D.Sym (L i)) ≤ κ := by
    rw [mk_sigma]
    apply le_trans (sum_le_sum _ (fun _ => κ) size)
    rw [sum_const, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' hi (le_refl κ)).trans_eq (mul_eq_self inf)
  exact J.size.trans ((add_le_add u inf).trans_eq (add_eq_self inf))

/-- A single selector theory pastes local failures at a cofinal family
of smaller thresholds. -/
theorem selector {κ : Cardinal} (inf : ℵ₀ ≤ κ) (hi : #I ≤ κ)
    (k : I → Cardinal) (cof : ∀ c < κ, ∃ i, c < k i) (lt : ∀ i, k i < κ)
    (bad : ∀ i, ¬ Compact D (k i)) (b : Bits → I) (onto : Function.Surjective b)
    (join : ∀ L' : I → D.Lang, Nonempty (Joined D L')) : ¬ Compact D κ := by
  classical
  have failures (i : I) : ∃ L' : D.Lang, #(D.Sym L') ≤ k i ∧
      ∃ T : Set (D.Sent L'), Local D (k i) T ∧ ¬ Sat D T := by
    have h := bad i
    unfold Compact at h
    push Not at h
    exact h
  choose L' sz T good fail using failures
  obtain ⟨U⟩ := join L'
  intro h
  have bound := symbols U inf hi (fun i => (sz i).trans (lt i).le)
  exact unsat U T fail b (h U.lang bound _ (fragment U κ k cof T good b onto))

abbrev Index := (ω₁ : Ordinal.{0}).ToType
def threshold (i : Index) : Cardinal.{0} := ℵ_ (Order.succ (ToType.mk.symm i).val)

/-- The only compactness lower bound assumed here is Theorem 2 of
Feller–Holy. It excludes each of our smaller countertheory thresholds. -/
theorem q29_first (D : Logic) (join : ∀ L' : Index → D.Lang, Nonempty (Joined D L'))
    (theorem2 : ∀ κ, ℵ₁ ≤ κ → Compact D κ → ℵ_ ω₁ ≤ κ) :
    ¬ Compact D (ℵ_ ω₁) := by
  have card : #Index = ℵ₁ := by rw [Index, mk_toType, card_omega]
  have large : #Index ≤ #Bits := by
    rw [card, Bits, mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_bool, mk_nat]
    exact aleph_one_le_iff.mpr (Cardinal.cantor _)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp large
  let _ : Nonempty Index := nonempty_toType_iff.mpr (omega_pos 1).ne'
  have lim : Order.IsSuccLimit (ω₁ : Ordinal.{0}) := isSuccLimit_omega 1
  have upper (i : Index) : threshold i < ℵ_ ω₁ :=
    aleph_lt_aleph.mpr (lim.succ_lt (ToType.mk.symm i).property)
  have lower (i : Index) : ℵ₁ ≤ threshold i :=
    aleph_one_le_iff.mpr (aleph0_lt_aleph.mpr
      (lt_of_le_of_lt bot_le (Order.lt_succ _)))
  have cof (c : Cardinal) (h : c < ℵ_ (ω₁ : Ordinal.{0})) : ∃ i, c < threshold i := by
    by_contra no
    apply h.not_ge
    rw [aleph_limit lim]
    apply ciSup_le'
    intro a
    have wall := le_of_not_gt (fun lt => no ⟨ToType.mk a,lt⟩)
    rw [threshold, OrderIso.symm_apply_apply] at wall
    exact (aleph_le_aleph.mpr (Order.le_succ a.val)).trans wall
  have width : #Index ≤ ℵ_ ω₁ := by
    rw [card]
    exact aleph_one_le_iff.mpr (aleph0_lt_aleph.mpr (omega_pos 1))
  exact selector (aleph0_le_aleph _) width threshold cof upper
    (fun i h => (upper i).not_ge (theorem2 _ (lower i) h)) _
    (Function.invFun_surjective e.injective) join

#print axioms selector
#print axioms q29_first
end LocalCompactness
