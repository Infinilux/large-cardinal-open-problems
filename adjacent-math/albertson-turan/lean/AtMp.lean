import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Tactic

noncomputable section
attribute [local instance] Classical.propDecidable

namespace AlbertsonTuran
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 度单调路径：无重复、相邻、度单调（本版 Mathlib 中 `Chain'` 已更名 `IsChain`）。 -/
def degMonoPath (G : SimpleGraph V) (l : List V) : Prop :=
  l.Nodup ∧ l.IsChain G.Adj ∧
    ((l.map fun x => G.degree x).IsChain (· ≤ ·) ∨
      (l.map fun x => G.degree x).IsChain (· ≥ ·))

/-- 最长 度单调路径 的顶点数。 -/
def mp (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ l, degMonoPath G l ∧ l.length = k}

/-- mp 的长度集有上界（无重复列表长度 ≤ 顶点数）。 -/
private theorem at_mp_bdd (G : SimpleGraph V) :
    BddAbove {k | ∃ l, degMonoPath G l ∧ l.length = k} :=
  ⟨Fintype.card V, fun _ ⟨_l, h, hk⟩ => hk ▸ h.1.length_le_card⟩

theorem le_mp_of_path {G : SimpleGraph V} {l : List V} (h : degMonoPath G l) :
    l.length ≤ mp G :=
  le_csSup (at_mp_bdd G) (a := l.length) ⟨l, h, rfl⟩

theorem mp_le_of_forall {G : SimpleGraph V} {k : ℕ}
    (h : ∀ l, degMonoPath G l → l.length ≤ k) : mp G ≤ k := by
  show sSup _ ≤ k
  apply csSup_le
  · exact ⟨0, [], ⟨List.nodup_nil, List.IsChain.nil, Or.inl List.IsChain.nil⟩, rfl⟩
  · rintro _ ⟨l, hl, rfl⟩; exact h l hl

theorem four_le_mp {G : SimpleGraph V} {v₀ v₁ v₂ v₃ : V}
    (hadj : G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃)
    (hdist : v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃)
    (hmono : (G.degree v₀ ≤ G.degree v₁ ∧ G.degree v₁ ≤ G.degree v₂ ∧
        G.degree v₂ ≤ G.degree v₃) ∨
      (G.degree v₀ ≥ G.degree v₁ ∧ G.degree v₁ ≥ G.degree v₂ ∧
        G.degree v₂ ≥ G.degree v₃)) : 4 ≤ mp G := by
  have hchain : ∀ {R : ℕ → ℕ → Prop} {a b c d : ℕ},
      R a b → R b c → R c d → [a, b, c, d].IsChain R :=
    fun h1 h2 h3 => .cons_cons h1 (.cons_cons h2 (.cons_cons h3 (.singleton _)))
  have hpath : degMonoPath G [v₀, v₁, v₂, v₃] := by
    refine ⟨?_, .cons_cons hadj.1 (.cons_cons hadj.2.1
      (.cons_cons hadj.2.2 (.singleton _))), ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, not_or,
        List.nodup_nil, List.mem_nil_iff, not_false_eq_true, and_true]
      exact ⟨⟨hdist.1, hdist.2.1, hdist.2.2.1⟩, ⟨hdist.2.2.2.1, hdist.2.2.2.2.1⟩,
        hdist.2.2.2.2.2⟩
    · rcases hmono with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl (hchain h1 h2 h3)
      · exact Or.inr (hchain h1 h2 h3)
  exact le_mp_of_path hpath

/-- 扰动序：先比度、再比编号，严格全序（不同顶点可比）。 -/
private def at_lt {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) : Prop :=
  G.degree x < G.degree y ∨ (G.degree x = G.degree y ∧ x.val < y.val)

private theorem at_lt_degree_le {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (h : at_lt G x y) : G.degree x ≤ G.degree y := by
  rcases h with h | ⟨h, -⟩ <;> omega

private theorem at_lt_trans {n : ℕ} {G : SimpleGraph (Fin n)} {x y z : Fin n}
    (h1 : at_lt G x y) (h2 : at_lt G y z) : at_lt G x z := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

private theorem at_lt_total {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (h : x ≠ y) : at_lt G x y ∨ at_lt G y x := by
  rcases lt_trichotomy (G.degree x) (G.degree y) with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy x.val y.val with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact absurd (Fin.ext h2) h
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inr (Or.inl h1)

/-- 以 v 为首、扰动序严格递减的相邻无重复列表。 -/
private def at_desc {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (l : List (Fin n)) : Prop :=
  ∃ t, l = v :: t ∧ l.Nodup ∧ l.IsChain G.Adj ∧ l.IsChain (fun x y => at_lt G y x)

/-- a v：上述列表的最大长度。 -/
private def at_a {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  sSup {k | ∃ l, at_desc G v l ∧ l.length = k}

private theorem at_a_bdd {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    BddAbove {k | ∃ l, at_desc G v l ∧ l.length = k} :=
  ⟨Fintype.card (Fin n), fun _ ⟨_l, ⟨_t, _ht, h, _hc, _hd⟩, hk⟩ => hk ▸ h.length_le_card⟩

private theorem at_a_mem_one {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    1 ∈ {k | ∃ l, at_desc G v l ∧ l.length = k} :=
  ⟨[v], ⟨[], rfl, List.nodup_singleton v, List.IsChain.singleton v,
    List.IsChain.singleton v⟩, rfl⟩

private theorem at_a_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    {k | ∃ l, at_desc G v l ∧ l.length = k}.Nonempty :=
  ⟨1, at_a_mem_one G v⟩

private theorem at_one_le_a {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    1 ≤ at_a G v :=
  le_csSup (at_a_bdd G v) (at_a_mem_one G v)

/-- 递减列表中元素扰动序不超过首元。 -/
private theorem at_desc_mem {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {v : Fin n} {l : List (Fin n)}, at_desc G v l →
      ∀ u ∈ l, u = v ∨ at_lt G u v := by
  intro v l
  induction l generalizing v with
  | nil => rintro ⟨t, ht, -⟩; simp at ht
  | cons a t ih =>
    rintro ⟨s, hs, hnodup, hadj, hdec⟩ u hu
    injection hs with hs1 hs2; subst hs1
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Or.inl rfl
    · cases t with
      | nil => simp at hu
      | cons b t' =>
        -- 尾列表是以 b 为首的递减列表
        have htail : at_desc G b (b :: t') :=
          ⟨t', rfl, (List.nodup_cons.mp hnodup).2,
            (List.isChain_cons_cons.mp hadj).2,
            (List.isChain_cons_cons.mp hdec).2⟩
        have hblt : at_lt G b a := (List.isChain_cons_cons.mp hdec).1
        rcases ih htail u hu with rfl | hult
        · exact Or.inr hblt
        · exact Or.inr (at_lt_trans hult hblt)

/-- 递减列表是度单调路径，故 a v ≤ mp G。 -/
private theorem at_a_le_mp {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    at_a G v ≤ mp G := by
  show sSup _ ≤ mp G
  apply csSup_le (at_a_nonempty G v)
  rintro _ ⟨l, ⟨-, -, hnodup, hadj, hdec⟩, rfl⟩
  apply le_mp_of_path
  refine ⟨hnodup, hadj, Or.inr ?_⟩
  exact List.isChain_map_of_isChain (fun x => G.degree x)
      (fun x y (h : at_lt G y x) =>
        show G.degree y ≤ G.degree x from at_lt_degree_le h) hdec

/-- 边上扰动序小的一端 a 值严格更小：把其最优列表接到大端前面。 -/
private theorem at_a_lt_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (hadj : G.Adj x y) (hlt : at_lt G y x) : at_a G y < at_a G x := by
  obtain ⟨l, hdesc, hlen⟩ := Nat.sSup_mem (at_a_nonempty G y) (at_a_bdd G y)
  obtain ⟨t, rfl, hnodup, hchain, hdec⟩ := hdesc
  have hxnot : x ∉ y :: t := by
    intro hx
    rcases at_desc_mem ⟨t, rfl, hnodup, hchain, hdec⟩ x hx with rfl | hlt'
    · -- x = y 与 at_lt y x 矛盾
      rcases hlt with h | ⟨-, h⟩ <;> omega
    · -- at_lt x y 与 at_lt y x 矛盾
      have h1 := at_lt_degree_le hlt
      have h2 := at_lt_degree_le hlt'
      rcases hlt with h | ⟨-, h⟩ <;> rcases hlt' with h' | ⟨-, h'⟩ <;> omega
  have hcons : ∀ {R : Fin n → Fin n → Prop}, R x y →
      (y :: t).IsChain R → (x :: y :: t).IsChain R := by
    intro R hR hc
    cases t with
    | nil => exact .cons_cons hR (.singleton y)
    | cons b t' => exact .cons_cons hR hc
  have hnew : at_desc G x (x :: y :: t) :=
    ⟨y :: t, rfl, List.nodup_cons.mpr ⟨hxnot, hnodup⟩,
      hcons hadj hchain, hcons hlt hdec⟩
  have hle : (x :: y :: t).length ≤ at_a G x :=
    le_csSup (at_a_bdd G x) ⟨x :: y :: t, hnew, rfl⟩
  have hay : at_a G y = (y :: t).length := hlen.symm
  simp only [List.length_cons] at hle hay
  omega

theorem colorable_mp {n : ℕ} (G : SimpleGraph (Fin n)) [Nonempty (Fin n)] :
    G.Colorable (mp G) := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => ⟨at_a G v - 1, by
      have h1 := at_one_le_a G v
      have h2 := at_a_le_mp G v
      omega⟩) ?_⟩
  intro u v hadj
  have hne : at_a G u ≠ at_a G v := by
    rcases at_lt_total (G.ne_of_adj hadj) with h | h
    · exact ne_of_lt (at_a_lt_of_adj hadj.symm h)
    · exact ne_of_gt (at_a_lt_of_adj hadj h)
  intro hcol
  apply hne
  have h1 := at_one_le_a G u
  have h2 := at_one_le_a G v
  have := congrArg Fin.val hcol
  simp only at this
  omega

theorem colorable_three_of_mp_le {n : ℕ} (G : SimpleGraph (Fin n)) (h : mp G ≤ 3) :
    G.Colorable 3 := by
  cases n with
  | zero => exact ⟨SimpleGraph.Coloring.ofIsEmpty⟩
  | succ n =>
    have : Nonempty (Fin (n + 1)) := ⟨0⟩
    exact SimpleGraph.Colorable.mono h (colorable_mp G)

end AlbertsonTuran
end
