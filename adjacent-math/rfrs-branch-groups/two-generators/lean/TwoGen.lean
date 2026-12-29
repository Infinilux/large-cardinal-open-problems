/-
SPDX-License-Identifier: Apache-2.0
Two-generator refinement (Infinilux, AI-assisted).
Based on Theo7c/open-maths-results, commit 144873d127bf14f2b961222cef1de2922a413762,
problems/finitely-generated-biorderable-weakly-branch-group/lean.
The sequence, limit and tree transport below adapt FGBIWB/{Seq,Lim,Transport}.lean.
Changes: reserve two initial levels, pack the two local actions into one,
recover each witness by a commutator, and restrict the ambient cone.
-/
import FGBIWB.Main

namespace TwoGen
open BIWB7 FGBIWB
variable {d : ℕ → ℕ}

/-- The first two odometer translates of a level-two cone miss that cone. -/
theorem separate (hd : ∀ n, 2 ≤ d n) {v x : X d} (h : Pref 2 v x)
    {j : ℕ} (hj : 0 < j) (hj' : j ≤ 2) : ¬ Pref 2 v ((odo hd ^ j) x) := by
  intro h'
  have h1 := V_pow hd 2 j x
  rw [← V_congr h', ← V_congr h] at h1
  have h2 : 0 ≡ j [MOD N d 2] := Nat.ModEq.add_left_cancel' (V 2 v) h1
  exact hj.ne' (Nat.eq_zero_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.mp h2.symm)
    (lt_of_le_of_lt hj' (lt_N hd 2)))

def pack (t b c : A d) := b * (t * c * t⁻¹)

/-- A shifted copy meets the packed generator only in the central cone. -/
theorem recover (hd : ∀ n, 2 ≤ d n) {v : X d} {b c : A d}
    (hb : Supp b 2 v) (hc : Supp c 2 v) (k : ℕ) (hk : 2 ≤ k) :
    let t := odo hd
    let T := t ^ N d k
    let G := Subgroup.closure (Set.range ![t, pack t b c])
    b * (T * c * T⁻¹) * b⁻¹ * (T * c * T⁻¹)⁻¹ ∈ G := by
  intro t T G
  let D := t⁻¹ * T
  have dt : D * t = T := by
    unfold D
    rw [mul_assoc, (Commute.self_pow t (N d k)).symm.eq, inv_mul_cancel_left]
  have td : t * D = T := mul_inv_cancel_left _ _
  have st (x : X d) : Pref 2 (T x) x := (odo_shift hd k x).1.mono hk
  have h1 (x : X d) (h : Pref 2 v x) : ¬ Pref 2 v (t x) := by
    simpa only [pow_one] using separate hd h (j := 1) (by decide) (by decide)
  have h2 (x : X d) (h : Pref 2 v (t⁻¹ x)) : ¬ Pref 2 v (t x) := by
    simpa only [t, pow_two, mul_app, app_inv_self] using
      separate hd h (j := 2) (by decide) (by decide)
  have he (x : X d) (h : Pref 2 v x) : ¬ Pref 2 v (t⁻¹ x) := by
    intro h'
    exact h1 _ h' (by rwa [app_inv_self])
  have hC : Supp (T * c * T⁻¹) 2 v := by
    intro x hx
    have h : ¬ Pref 2 v (T⁻¹ x) := by
      intro hy
      exact hx (by simpa only [app_inv_self] using hy.trans (st (T⁻¹ x)).symm)
    rw [mul_app, mul_app, hc _ h, app_inv_self]
  have hB (x : X d) (hx : ¬ Pref 2 v (t x)) : (D * b * D⁻¹) x = x := by
    have h : ¬ Pref 2 v (D⁻¹ x) := by
      intro hy
      have hp := hy.trans (st (D⁻¹ x)).symm
      rw [← td, mul_app, app_inv_self] at hp
      exact hx hp
    rw [mul_app, mul_app, hb _ h, app_inv_self]
  have eqn : D * pack t b c * D⁻¹ = (D * b * D⁻¹) * (T * c * T⁻¹) := by
    rw [← dt]
    unfold pack
    group
  have hh := comm_sets (f := pack t b c) (g := D * pack t b c * D⁻¹)
    (α := b) (α' := T * c * T⁻¹) (E := {x | Pref 2 v x})
    (S1 := {x | Pref 2 v (t⁻¹ x)}) (S2 := {x | Pref 2 v (t x)})
    (by intro x hx hy; unfold pack; rw [mul_app, mul_app, mul_app, hc _ hy, app_inv_self, hb _ hx])
    (by intro x hx hy; rw [eqn, mul_app, hC _ hx, hB _ hy])
    (fun x u w => (h2 x u w).elim) hb hC
    (by intro x hx; unfold pack; rw [mul_app, mul_app, mul_app, hc _ (he x hx), app_inv_self])
    (by
      intro x hx
      have hm : T * c * T⁻¹ ∈ H 2 v := hC
      rw [eqn, mul_app, hB _ (h1 _ (Pref.trans hx (H_pref hm x).symm))])
  have mt : t ∈ G := Subgroup.subset_closure ⟨0, rfl⟩
  have mp : pack t b c ∈ G := Subgroup.subset_closure ⟨1, rfl⟩
  have md : D ∈ G := G.mul_mem (G.inv_mem mt) (G.pow_mem mt _)
  have mx := G.mul_mem (G.mul_mem md mp) (G.inv_mem md)
  rw [← hh]
  exact G.mul_mem (G.mul_mem (G.mul_mem mp mx) (G.inv_mem mp)) (G.inv_mem mx)

theorem restrict_cone {G U : Subgroup (A d)} (hle : G ≤ U)
    (h : ∃ C, IsCone U C) : ∃ C, IsCone G C := by
  obtain ⟨C, hc⟩ := h
  refine ⟨C ∩ (G : Set (A d)), fun _ hx => hx.2, ?_, ?_, fun h => hc.one h.1, ?_⟩
  · exact fun x hx y hy => ⟨hc.mul x hx.1 y hy.1, G.mul_mem hx.2 hy.2⟩
  · exact fun u hu x hx => ⟨hc.conj u (hle hu) x hx.1,
      G.mul_mem (G.mul_mem hu hx.2) (G.inv_mem hu)⟩
  · intro x hx
    rcases hc.tri x (hle hx) with h | h | h
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, G.inv_mem hx⟩)

theorem reserved_seq (h1 : Lemma1) (hF : FreeConj) (h4 : Lemma4) (hd : ∀ n, 2 ≤ d n)
    (W : ℕ → FreeGroup (Fin 3)) : ∃ (s : ℕ → State hd) (R : ℕ → ℕ) (a a' : ℕ → A d),
      (s 0).b = 1 ∧ (s 0).c = 1 ∧ ∀ i, (s i).k ≤ R i ∧ i + 2 ≤ R i ∧ Det W i (s i) (R i) ∧
        Link (s i) (R i) (s (i + 1)) (a i) (a' i) := by
  obtain ⟨s0, hb, hc⟩ := state_zero hd
  choose R hk hi hD using fun i (s : State hd) => exists_R W (i+2) s
  choose nx a a' hL using fun i (s : State hd) => block h1 hF h4 s (R i s) (hk i s)
  let s : ℕ → State hd := fun i => Nat.rec s0 (fun i s => nx i s) i
  exact ⟨s, fun i => R i (s i), fun i => a i (s i), fun i => a' i (s i), hb, hc,
    fun i => ⟨hk i _, hi i _, fun j hj => hD i _ j (by omega), hL i (s i)⟩⟩

theorem packed_limit (h1 : Lemma1) (hF : FreeConj) (h4 : Lemma4) (hd : ∀ n, 2 ≤ d n) :
    ∃ u : A d, (∃ C, IsCone (Subgroup.closure (Set.range ![odo hd, u])) C) ∧
      ∀ n, ∃ g ∈ Subgroup.closure (Set.range ![odo hd, u]), g ≠ 1 ∧ ∃ v, Supp g n v := by
  obtain ⟨W, hW⟩ := exists_surjective_nat (FreeGroup (Fin 3))
  obtain ⟨s, R, a, a', b0, c0, hs⟩ := reserved_seq h1 hF h4 hd W
  have hk : ∀ i, (s i).k ≤ R i := fun i => (hs i).1
  have hi2 : ∀ i, i + 2 ≤ R i := fun i => (hs i).2.1
  have hi : ∀ i, i ≤ R i := fun i => le_trans (by omega : i ≤ i+2) (hi2 i)
  have hD : ∀ i, Det W i (s i) (R i) := fun i => (hs i).2.2.1
  have hL : ∀ i, Link (s i) (R i) (s (i + 1)) (a i) (a' i) := fun i => (hs i).2.2.2
  have hR1 : ∀ i, R i + 4 ≤ R (i + 1) := fun i => (hL i).k ▸ hk (i + 1)
  have hmono : StrictMono R := strictMono_nat_of_lt_succ fun i => by have := hR1 i; omega
  have hR : ∀ p q, p < q → R p + 3 ≤ R q := fun p q h => by
    have h2 := hmono.monotone (Nat.succ_le_of_lt h)
    have h3 := hR1 p
    change R (p + 1) ≤ R q at h2
    omega
  obtain ⟨b, hb⟩ := limit (fun i => (s i).b) R hmono.monotone hi fun i => by
    simp only [(hL i).b]; exact agree_of_H (by omega) (hL i).ha
  obtain ⟨c, hc⟩ := limit (fun i => (s i).c) R hmono.monotone hi fun i => by
    simp only [(hL i).c]; exact agree_of_H (by omega) (hL i).ha'
  let U : Subgroup (A d) := Subgroup.closure (Set.range ![odo hd, b, c])
  let u := pack (odo hd) b c
  let G : Subgroup (A d) := Subgroup.closure (Set.range ![odo hd, u])
  have mt : odo hd ∈ U := Subgroup.subset_closure ⟨0, rfl⟩
  have mb : b ∈ U := Subgroup.subset_closure ⟨1, rfl⟩
  have mc : c ∈ U := Subgroup.subset_closure ⟨2, rfl⟩
  have hle : G ≤ U := by
    rw [show G = Subgroup.closure (Set.range ![odo hd, u]) from rfl, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact mt
    · exact U.mul_mem mb (U.mul_mem (U.mul_mem mt mc) (U.inv_mem mt))
  refine ⟨u, restrict_cone hle ?_, ?_⟩
  · let φ : FreeGroup (Fin 3) →* A d := FreeGroup.lift ![odo hd, b, c]
    have hφ : ∀ i w, AgreeTo (R i) ((s i).φ w) (φ w) := by
      intro i w
      refine agree_lift (fun j => ?_) w
      fin_cases j
      · exact agree_refl _ _
      · exact hb i
      · exact hc i
    have up : ∀ w i j, i ≤ j → (s i).φ w ∈ (s i).C → (s j).φ w ∈ (s j).C := by
      intro w i j hij h
      induction j, hij using Nat.le_induction with
      | base => exact h
      | succ j _ ih => exact (hL j).pos w ih
    have rng : Subgroup.closure (Set.range ![odo hd, b, c]) = φ.range :=
      (FreeGroup.range_lift_eq_closure).symm
    unfold U
    rw [rng]
    refine ⟨{g | ∃ w, g = φ w ∧ ∃ i, (s i).φ w ∈ (s i).C}, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨w, rfl, _⟩; exact ⟨w, rfl⟩
    · rintro _ ⟨w, rfl, i, h⟩ _ ⟨w', rfl, j, h'⟩
      refine ⟨w * w', (map_mul _ _ _).symm, max i j, ?_⟩
      rw [map_mul]
      exact (s _).S.cone.mul _ (up w _ _ (le_max_left i j) h) _ (up w' _ _ (le_max_right i j) h')
    · rintro _ ⟨u, rfl⟩ _ ⟨w, rfl, i, h⟩
      refine ⟨u * w * u⁻¹, by simp, i, ?_⟩
      rw [map_mul, map_mul, map_inv]
      refine (s i).S.cone.conj _ ?_ _ h
      have : (s i).φ.range ≤ (s i).U := by
        refine FreeGroup.range_lift_le ?_
        rintro _ ⟨j, rfl⟩
        fin_cases j
        · exact (s i).ht
        · exact (s i).hb
        · exact (s i).hc
      exact this ⟨u, rfl⟩
    · rintro ⟨w, h, i, h'⟩
      obtain ⟨j, rfl⟩ := hW w
      have h2 := up _ _ _ (le_max_left i j) h'
      have h3 : (s (max i j)).φ (W j) ≠ 1 := fun h => (s _).S.cone.one (h ▸ h2)
      obtain ⟨x, hx⟩ := hD _ j (le_max_right i j) h3
      refine hx ?_
      have := hφ (max i j) (W j) x
      rwa [← h] at this
    · rintro _ ⟨w, rfl⟩
      by_cases hw : φ w = 1
      · exact Or.inr (Or.inl hw)
      obtain ⟨n, x, hx⟩ := exists_level hw
      have h2 : (s n).φ w ≠ 1 := fun h => hx (by
        have := (hφ n w x).mono (hi n)
        rw [h] at this; exact this.symm)
      have hU : (s n).φ w ∈ (s n).U := by
        have : (s n).φ.range ≤ (s n).U := by
          refine FreeGroup.range_lift_le ?_
          rintro _ ⟨j, rfl⟩
          fin_cases j
          · exact (s n).ht
          · exact (s n).hb
          · exact (s n).hc
        exact this ⟨w, rfl⟩
      rcases (s n).S.cone.tri _ hU with h | h | h
      · exact Or.inl ⟨w, rfl, n, h⟩
      · exact absurd h h2
      · exact Or.inr (Or.inr ⟨w⁻¹, (map_inv _ _).symm, n, by rwa [map_inv]⟩)
  · intro q
    obtain ⟨b1, b2⟩ := prod_lim (fun i => e2 hd (R i)) (fun i => R i + 2) R a (fun i => (s i).b)
      (fun i => (hL i).ha) (e2_disj hd hR) b0 (fun i => (hL i).b) hi b hb
    obtain ⟨c1, c2⟩ := prod_lim (fun i => e1 hd (R i)) (fun i => R i + 3) R a' (fun i => (s i).c)
      (fun i => (hL i).ha') (e1_disj hd hR) c0 (fun i => (hL i).c) hi c hc
    set T := odo hd ^ N d (R q + 1) with hT
    let v := e1 hd 2
    have sb : Supp b 2 v := by
      intro x hx
      apply b1
      intro p hp
      apply hx
      intro j hj
      have hr := hi2 p
      apply Fin.ext
      rw [e2_at hd hp (by omega)]
      change (if j = 2 then 1 else 0) = _
      split_ifs <;> omega
    have sc : Supp c 2 v := by
      intro x hx
      apply c1
      intro p hp
      apply hx
      intro j hj
      have hr := hi2 p
      apply Fin.ext
      rw [e1_at hd hp (by omega)]
      change (if j = 2 then 1 else 0) = _
      split_ifs <;> omega
    have hwit := recover hd sb sc (R q + 1) (by have := hi2 q; omega)
    let E : Set (X d) := {x | Pref (R q + 2) (e2 hd (R q)) x}
    -- the shifted q-th piece of `c` lies in `E`
    have hin : ∀ x, x ∉ E → ¬ Pref (R q + 3) (e1 hd (R q)) (T⁻¹ x) := by
      intro x hx h
      have := shift_e hd (R q) (h.mono (by omega))
      rw [← hT, app_inv_self] at this
      exact hx this
    have hα' : ∀ x, x ∉ E → (T * a' q * T⁻¹) x = x := by
      intro x hx
      rw [mul_app, mul_app, (hL q).ha' _ (hin x hx), app_inv_self]
    have hcomm := comm_sets (f := b) (g := T * c * T⁻¹) (α := a q) (α' := T * a' q * T⁻¹) (E := E)
      (S1 := {x | ∃ p, p ≠ q ∧ Pref (R p + 2) (e2 hd (R p)) x})
      (S2 := {x | ∃ p, p ≠ q ∧ Pref (R p + 3) (e1 hd (R p)) (T⁻¹ x)})
      (by
        intro x hx h
        refine b1 x fun p hp => ?_
        by_cases hpq : p = q
        · subst hpq; exact hx hp
        · exact h ⟨p, hpq, hp⟩)
      (by
        intro x hx h
        rw [mul_app, mul_app, c1 (T⁻¹ x), app_inv_self]
        intro p hp
        by_cases hpq : p = q
        · subst hpq; exact hin x hx hp
        · exact h ⟨p, hpq, hp⟩)
      (by
        rintro x ⟨p, hp, h⟩ ⟨p', hp', h'⟩
        refine (cross_disj hd hR q p p' hp hp' (T⁻¹ x) ?_ h').elim
        rwa [← hT, app_inv_self])
      (fun x hx => (hL q).ha x hx) hα'
      (fun x hx => b2 q x hx)
      (by
        intro x hx
        rw [mul_app, mul_app, mul_app, mul_app]
        congr 1
        by_cases h : Pref (R q + 3) (e1 hd (R q)) (T⁻¹ x)
        · exact c2 q _ h
        rw [(hL q).ha' _ h]
        refine c1 _ fun p hp => ?_
        by_cases hpq : p = q
        · subst hpq; exact h hp
        have low := (odo_shift hd (R q + 1) (T⁻¹ x)).1
        rw [← hT, app_inv_self] at low
        rcases Nat.lt_or_gt_of_ne hpq with h0 | h0
        · have h5 := hR _ _ h0
          have e3 := e1_at hd hp (i := R p) (by omega)
          rw [← low _ (by omega), e2_at hd hx (by omega)] at e3
          split_ifs at e3 <;> omega
        · have h5 := hR _ _ h0
          have e3 := e1_at hd hp (i := R q) (by omega)
          rw [← low _ (by omega), e2_at hd hx (by omega)] at e3
          split_ifs at e3 <;> omega)
    refine ⟨b * (T * c * T⁻¹) * b⁻¹ * (T * c * T⁻¹)⁻¹, hwit, ?_,
      e2 hd (R q), ?_⟩
    · rw [hcomm]
      intro h
      refine (hL q).nc ?_
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
      exact h
    · rw [hcomm]
      have m1 : a q ∈ H (R q + 2) (e2 hd (R q)) := (hL q).ha
      have m2 : T * a' q * T⁻¹ ∈ H (R q + 2) (e2 hd (R q)) := hα'
      have m3 := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ m1 m2)
        (Subgroup.inv_mem _ m1)) (Subgroup.inv_mem _ m2)
      intro x hx
      exact m3 x fun h => hx (h.mono ((hi q).trans (by omega)))


/-- Two generators suffice for every allowed branching sequence. -/
theorem exists_two_generators (d : ℕ → ℕ) (hd : ∀ n, 2 ≤ d n) :
    ∃ g : Fin 2 → AutT d, Biorderable (Subgroup.closure (Set.range g)) ∧
      WeaklyBranch (Subgroup.closure (Set.range g)) := by
  obtain ⟨u, ⟨C, hC⟩, hr⟩ := packed_limit (lemma1_of_density density) freeConj lemma4 hd
  let G : Subgroup (A d) := Subgroup.closure (Set.range ![odo hd, u])
  have hG : Subgroup.closure (Set.range fun i => β hd (![odo hd, u] i)) = G.map (β hd) := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; rfl
  refine ⟨fun i => β hd (![odo hd, u] i), ?_⟩
  rw [hG]
  refine ⟨?_, ?_, ?_⟩
  · exact biorderable_of_equiv (G.equivMapOfInjective (β hd) (β_injective hd))
      (biorderable_of_cone G C hC)
  · rintro ⟨n, w⟩ ⟨m, u'⟩ hpq
    change n = m at hpq
    subst hpq
    obtain ⟨g, hg, h⟩ := trans_odo hd (U := G) (Subgroup.subset_closure ⟨0, rfl⟩) n
      (ext0 hd w) (ext0 hd u')
    refine ⟨β hd g, Subgroup.mem_map_of_mem _ hg, ?_⟩
    rw [← vert_ext0 hd ⟨n, w⟩, ← vert_ext0 hd ⟨n, u'⟩, β_vert]
    exact vert_eq_iff.2 h.symm
  · intro n hbot
    obtain ⟨a, haG, ha1, v, hsupp⟩ := hr n
    have h1 : β hd a ∈ rist (G.map (β hd)) (vert v n) :=
      ⟨Subgroup.mem_map_of_mem _ haG, β_supp hd hsupp⟩
    have h2 : β hd a ∈ ristLevel (G.map (β hd)) n :=
      le_iSup (fun w : {w : Vertex d // w.level = n} => rist (G.map (β hd)) w.1)
        ⟨vert v n, rfl⟩ h1
    rw [hbot, Subgroup.mem_bot] at h2
    exact ha1 (β_injective hd (h2.trans (map_one _).symm))

/-- Iterating parent on a ray truncates its length. -/
theorem truncRay (x : X d) (m j : ℕ) :
    Vertex.parent^[j] (vert x m) = vert x (m - j) := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases m with
    | zero => rw [Nat.zero_sub]; exact (ih 0).trans (by rw [Nat.zero_sub])
    | succ m =>
      rw [parent_vert, ih, Nat.succ_sub_succ_eq_sub]

/-- At each level some vertex lies outside a prescribed first-level cone. -/
theorem outside (hd : ∀ n, 2 ≤ d n) (v : Vertex d) (hv : v.level = 1) (m : ℕ) :
    ∃ w : Vertex d, w.level = m ∧ ¬ v.InSubtree w := by
  have hn : vert (e1 hd 0) 1 ≠ vert (e1 hd 1) 1 := by
    intro he
    have h := congrArg Fin.val (vert_eq_iff.mp he 0 (by decide))
    simp [e1_val] at h
  obtain ⟨x, hx⟩ : ∃ x : X d, vert x 1 ≠ v := by
    by_cases h : vert (e1 hd 0) 1 = v
    · exact ⟨e1 hd 1, fun h' => hn (h.trans h'.symm)⟩
    · exact ⟨_, h⟩
  refine ⟨vert x m, rfl, ?_⟩
  rintro ⟨j, hj⟩
  rw [truncRay] at hj
  have hq : m - j = 1 := (congrArg Vertex.level hj).trans hv
  rw [hq] at hj
  exact hx hj

/-- A level-transitive abelian action has trivial first rigid level stabiliser. -/
theorem not_abelian (hd : ∀ n, 2 ≤ d n) (G : Subgroup (AutT d)) (hw : WeaklyBranch G)
    (hc : ∀ a ∈ G, ∀ b ∈ G, a * b = b * a) : False := by
  apply hw.2 1
  apply le_bot_iff.mp
  apply iSup_le
  rintro ⟨v, hv⟩ a ha
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨w, hwx, hout⟩ := outside hd v hv x.level
  obtain ⟨b, hb, he⟩ := hw.1 w x hwx
  have h := congrArg (fun g : AutT d => (g : Equiv.Perm (Vertex d)) w) (hc a ha.1 b hb)
  change (a : Equiv.Perm (Vertex d)) ((b : Equiv.Perm (Vertex d)) w) =
    (b : Equiv.Perm (Vertex d)) ((a : Equiv.Perm (Vertex d)) w) at h
  rw [he, ha.2 w hout, he] at h
  exact h

theorem no_single_generator (d : ℕ → ℕ) (hd : ∀ n, 2 ≤ d n) (a : AutT d) :
    ¬ WeaklyBranch (Subgroup.closure ({a} : Set (AutT d))) := by
  intro hw
  apply not_abelian hd _ hw
  intro x hx y hy
  obtain ⟨m, rfl⟩ := Subgroup.mem_closure_singleton.mp hx
  obtain ⟨n, rfl⟩ := Subgroup.mem_closure_singleton.mp hy
  exact zpow_mul_comm a m n

/-- The same witness is generated by two and cannot be generated by one. -/
theorem sharp (d : ℕ → ℕ) (hd : ∀ n, 2 ≤ d n) :
    ∃ g : Fin 2 → AutT d, Biorderable (Subgroup.closure (Set.range g)) ∧
      WeaklyBranch (Subgroup.closure (Set.range g)) ∧
      ∀ a : AutT d, Subgroup.closure (Set.range g) ≠ Subgroup.closure {a} := by
  obtain ⟨g, hb, hw⟩ := exists_two_generators d hd
  exact ⟨g, hb, hw, fun a he => no_single_generator d hd a (he ▸ hw)⟩

#print axioms sharp

end TwoGen

#print axioms TwoGen.exists_two_generators
