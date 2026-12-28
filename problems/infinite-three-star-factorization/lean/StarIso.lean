import StarFinal

open SimpleGraph Set
open scoped Classical
namespace ThreeStarFactorization
noncomputable section

/-- Standard disjoint union of three countably infinite stars. `none`
denotes a centre and `some n` denotes its n-th leaf. -/
def S3 : SimpleGraph (Fin 3 × Option ℕ) where
  Adj x y := x.1=y.1 ∧ ((x.2=none ∧ y.2≠none) ∨ (x.2≠none ∧ y.2=none))
  symm := ⟨by intro x y h; rcases h with ⟨he,hh⟩; rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
              · exact ⟨he.symm,Or.inr ⟨h2,h1⟩⟩
              · exact ⟨he.symm,Or.inl ⟨h2,h1⟩⟩⟩
  loopless := ⟨by intro x h; tauto⟩

/-- The incidence characterization really gives an isomorphism with the
standard disjoint union, rather than merely a local graph property. -/
theorem iso_three_stars (H : SimpleGraph ℕ) (h : IsS3Forest H) : Nonempty (S3 ≃g H) := by
  obtain ⟨C,hC,hind,huniq,hinf⟩ := h
  let c : Fin 3 ≃ ↥C := Fintype.equivOfCardEq (by simp [hC])
  let neighbours (i : Fin 3) := {x : ℕ // H.Adj (c i).val x}
  have he (i : Fin 3) : Nonempty (ℕ ≃ neighbours i) := by
    let _ : Infinite (neighbours i) := (hinf (c i).val (c i).property).to_subtype
    exact nonempty_equiv_of_countable
  let l (i : Fin 3) : ℕ ≃ neighbours i := (he i).some
  let f : Fin 3 × Option ℕ → ℕ := fun p => p.2.elim (c p.1).val (fun n => (l p.1 n).val)
  have leaf_adj (i : Fin 3) (n : ℕ) : H.Adj (c i).val (l i n).val := (l i n).property
  have leaf_not_center (i : Fin 3) (n : ℕ) : (l i n).val ∉ C := fun hmem =>
    hind (c i).val (c i).property (l i n).val hmem (leaf_adj i n)
  have unique_center (i j : Fin 3) (n : ℕ) (h' : H.Adj (c i).val (l j n).val) : i=j := by
    obtain ⟨y,_,hy⟩ := huniq (l j n).val (leaf_not_center j n)
    have h1 := (hy (c i).val).mp h'.symm
    have h2 := (hy (c j).val).mp (leaf_adj j n).symm
    exact c.injective (Subtype.ext (h1.trans h2.symm))
  have hf : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ hf
    rcases u with _|u <;> rcases v with _|v
    · exact Prod.ext (c.injective (Subtype.ext hf)) rfl
    · change (c i).val = (l j v).val at hf
      exact (leaf_not_center j v (hf ▸ (c i).property)).elim
    · change (l i u).val = (c j).val at hf
      exact (leaf_not_center i u (hf.symm ▸ (c j).property)).elim
    · change (l i u).val = (l j v).val at hf
      have he : i=j := unique_center i j v (hf ▸ leaf_adj i u)
      subst j
      exact Prod.ext rfl (congrArg some ((l i).injective (Subtype.ext hf)))
  have hs : Function.Surjective f := by
    intro x
    by_cases hx : x ∈ C
    · obtain ⟨i,hi⟩ := c.surjective ⟨x,hx⟩
      exact ⟨(i,none),congrArg Subtype.val hi⟩
    · obtain ⟨y,hy,h⟩ := huniq x hx
      have ha := (h y).mpr rfl
      obtain ⟨i,hi⟩ := c.surjective ⟨y,hy⟩
      have hl : H.Adj (c i).val x := by rw [hi]; exact ha.symm
      obtain ⟨n,hn⟩ := (l i).surjective ⟨x,hl⟩
      exact ⟨(i,some n),congrArg Subtype.val hn⟩
  have hrel (a b : Fin 3 × Option ℕ) : H.Adj (f a) (f b) ↔ S3.Adj a b := by
    rcases a with ⟨i,u⟩; rcases b with ⟨j,v⟩
    rcases u with _|u <;> rcases v with _|v
    · have hn := hind (c i).val (c i).property (c j).val (c j).property
      simp [f,S3,hn]
    · change H.Adj (c i).val (l j v).val ↔ i=j ∧ ((none=none ∧ some v≠none) ∨ (none≠none ∧ some v=none))
      simp
      exact ⟨unique_center i j v,fun e => e ▸ leaf_adj j v⟩
    · change H.Adj (l i u).val (c j).val ↔ i=j ∧ ((some u=none ∧ none≠none) ∨ (some u≠none ∧ none=none))
      simp
      exact ⟨fun h => (unique_center j i u h.symm).symm,fun e => e ▸ (leaf_adj j u).symm⟩
    · have hn : ¬ H.Adj (l i u).val (l j v).val := by
        intro h
        obtain ⟨y,hy,huni⟩ := huniq (l i u).val (leaf_not_center i u)
        exact leaf_not_center j v ((huni _).mp h ▸ hy)
      change H.Adj (l i u).val (l j v).val ↔ i=j ∧ ((some u=none ∧ some v≠none) ∨ (some u≠none ∧ some v=none))
      simp [hn]
  exact ⟨{toEquiv := Equiv.ofBijective f ⟨hf,hs⟩,map_rel_iff' := hrel _ _}⟩

/-- Exact original graph-factorization question, with actual isomorphisms
to the standard three-star forest. -/
theorem original_S3_factorization : ∃ F : ℕ → SimpleGraph ℕ,
    (∀ n, Nonempty (S3 ≃g F n)) ∧
    ∀ x y : ℕ, x≠y → ∃! n : ℕ, (F n).Adj x y := by
  obtain ⟨F,hF,hE⟩ := three_star_factorization
  exact ⟨F,fun n => iso_three_stars (F n) (hF n),hE⟩

#print axioms iso_three_stars
#print axioms original_S3_factorization
end
end ThreeStarFactorization
