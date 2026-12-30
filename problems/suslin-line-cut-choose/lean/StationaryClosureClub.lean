import StationaryPrefixTree

namespace BaireGames
open Set Function Cardinal Order
open scoped Cardinal
noncomputable section

lemma mk_prefix_le (B : Type) : #(Prefix B) ≤ max (#B) ℵ₀ := by
  let m := max (#B) ℵ₀
  have hm : ℵ₀≤m := le_max_right _ _
  rw [Cardinal.mk_sigma]
  apply (sum_le_mk_mul_iSup _).trans
  have hpow : ∀ n : ℕ, #(Fin n→B)≤m := fun n => by
    rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,(Cardinal.mk_fintype (α:=Fin n))]
    simpa only [Fintype.card_fin] using (power_nat_le_max (c:=#B) (n:=n))
  calc
    #ℕ * (⨆ n : ℕ,#(Fin n→B)) ≤ m*m :=
      mul_le_mul' (by simpa using hm) (ciSup_le' hpow)
    _ = m := mul_eq_self hm

def mapPrefix {B A : Type} (g : B→A) (p : Prefix B) : Prefix A :=
  ⟨p.1,g ∘ p.2⟩

variable {A : Type} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
  [Nonempty A]

def stepOutput (S : Set A) (f : A→ℕ→A) (b : A)
    (t : Prefix (Iio b) × Iio b × ℕ) : A := by
  let q := extendPrefix S f (mapPrefix Subtype.val t.1) t.2.1.1
  exact if h : t.2.2<q.1 then q.2 ⟨t.2.2,h⟩ else b

omit [Nonempty A] in
lemma stepOutput_range_bounded (hA : ℵ₀<#A) (S : Set A) (f : A→ℕ→A) (b : A) :
    BddAbove (range (stepOutput S f b)) := by
  let m := max (#(Iio b)) ℵ₀
  have hm : ℵ₀≤m := le_max_right _ _
  have hmlt : m<#A := max_lt_iff.2 ⟨mk_Iio_lt _ (ord_cardinalMk),hA⟩
  apply small_set_bounded
  rw [cof_eq_cardinalMk]
  apply mk_range_le.trans_lt
  have hcard : #(Prefix (Iio b) × Iio b × ℕ)≤m := by
    rw [Cardinal.mk_prod,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,
      Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat]
    calc
      #(Prefix (Iio b)) * (#(Iio b)*ℵ₀) ≤ m*(m*m) :=
        mul_le_mul' (mk_prefix_le _) (mul_le_mul' (le_max_left _ _) hm)
      _ = m := by rw [mul_eq_self hm,mul_eq_self hm]
  exact hcard.trans_lt hmlt

def outputBound (hA : ℵ₀<#A) (S : Set A) (f : A→ℕ→A) (b : A) : A :=
  (stepOutput_range_bounded hA S f b).choose

omit [Nonempty A] in
lemma outputBound_le (hA : ℵ₀<#A) (S : Set A) (f : A→ℕ→A) (b : A)
    (t : Prefix (Iio b) × Iio b × ℕ) :
    stepOutput S f b t≤outputBound hA S f b :=
  (stepOutput_range_bounded hA S f b).choose_spec ⟨t,rfl⟩

def closureClub (hA : ℵ₀<#A) (S : Set A) (f : A→ℕ→A) : Set A :=
  {a | ∀ b<a, outputBound hA S f b < a}

lemma closureClub_club (hA : ℵ₀<#A) (S : Set A) (f : A→ℕ→A) :
    IsClub (closureClub hA S f) := by
  have := noMax_of_uncountable hA
  exact IsClub.diag (ne_of_gt (cof_uncountable hA))
    (fun b => isClub_Ioi (outputBound hA S f b))

omit [WellFoundedLT A] [IsRegularCardinalOrder A] [Nonempty A] in
/-- Finitely many values strictly below a countably cofinal ordinal
have a common strict bound still below that ordinal. -/
lemma finite_bound_below {δ : A} {x : ℕ→A} (hx : SeqSup x δ)
    {p : Prefix A} (hp : ∀i,p.2 i<δ) {γ : A} (hγ : γ<δ) :
    ∃ b<δ,γ<b ∧ ∀ i,p.2 i<b := by
  have he : ∀ i : Fin p.1, ∃ n : ℕ,p.2 i<x n := by
    intro i
    obtain ⟨_,⟨n,rfl⟩,hn,_⟩ := hx.2.exists_between (hp i)
    exact ⟨n,hn⟩
  choose n hn using he
  obtain ⟨_,⟨m,rfl⟩,hm,_⟩ := hx.2.exists_between hγ
  let k := max m (Finset.univ.sup n)
  refine ⟨x k,seqSup_lt hx k,hm.trans_le (hx.1.monotone (le_max_left _ _)),fun i=>?_⟩
  exact (hn i).trans_le (hx.1.monotone ((Finset.le_sup (Finset.mem_univ i)).trans
    (le_max_right _ _)))

omit [Nonempty A] in
lemma closed_under_step (hA : ℵ₀<#A) {S : Set A} {f : A→ℕ→A}
    {δ : A} (hδ : δ∈closureClub hA S f) {x : ℕ→A} (hx : SeqSup x δ)
    {p : Prefix A} (hp : ∀ i,p.2 i<δ) {γ : A} (hγ : γ<δ) :
    ∀ i : Fin (extendPrefix S f p γ).1, (extendPrefix S f p γ).2 i<δ := by
  obtain ⟨b,hb,hgb,hpb⟩ := finite_bound_below hx hp hγ
  let p' : Prefix (Iio b) := ⟨p.1,fun i=>⟨p.2 i,hpb i⟩⟩
  have hep : mapPrefix Subtype.val p'=p := by
    cases p
    rfl
  intro i
  have h := outputBound_le hA S f b (p',⟨γ,hgb⟩,i.val)
  have hs : stepOutput S f b (p',⟨γ,hgb⟩,i.val) = (extendPrefix S f p γ).2 i := by
    unfold stepOutput
    dsimp only
    rw [hep]
    rw [dite_eq_left i.isLt]
  rw [hs] at h
  exact h.trans_lt (hδ b hb)

end
end BaireGames
