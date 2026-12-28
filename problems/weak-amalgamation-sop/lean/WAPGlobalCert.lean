import WAPHomog

open Set Function
open scoped Classical
namespace HiddenClique
noncomputable section

/-- Enumerate a finite set by an actual injective tuple. -/
def enumeration (D : Finset ℕ) : Fin D.card ↪ ℕ :=
  (D.equivFinOfCardEq rfl).symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

theorem enumeration_range (D : Finset ℕ) : range (enumeration D) = ↑D := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩; exact ((D.equivFinOfCardEq rfl).symm i).property
  · intro h
    exact ⟨(D.equivFinOfCardEq rfl) ⟨x,h⟩,by simp [enumeration]⟩

/-- Certificates transport along actual visible partial isomorphisms. -/
theorem Cert.map {d e : Data ℕ} {D : Set ℕ} {n : ℕ} {r z : Fin n ↪ ℕ} {b : Bool}
    (hc : Cert d r z b) (f : Equiv.Perm ℕ) (hp : VisiblePres d e f D) (hD : range r ∪ range z ⊆ D) :
    Cert e (r.trans f.toEmbedding) (z.trans f.toEmbedding) b := by
  have hr : range (r.trans f.toEmbedding) = f '' range r := by ext x; simp [range_comp]
  have hz : range (z.trans f.toEmbedding) = f '' range z := by ext x; simp [range_comp]
  have hrr (i : Fin n) : r i∈D := hD (Or.inl (mem_range_self i))
  have hzz (i : Fin n) : z i∈D := hD (Or.inr (mem_range_self i))
  refine ⟨hc.size,?_,?_,fun i => (hp.S _ (hzz i) _ (hzz _)).mp (hc.cycle i),
    fun i => (hp.T _ (hzz i) _ (hrr i)).mp (hc.matching i),fun i => (hp.U _ (hzz i)).symm.trans (hc.sign i)⟩
  · rw [hr,hz]; exact Set.disjoint_image_of_injective f.injective hc.separate
  · rw [hr,hz,←Set.image_union]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hne
    exact (hp.G x (hD hx) y (hD hy)).mp (hc.clique x hx y hy (fun h => hne (congrArg f h)))

theorem perm_pres (d : Data ℕ) (f : Equiv.Perm ℕ) : VisiblePres d (permute d f) f Set.univ := by
  constructor <;> intros <;> simp [permute]

/-- Every finite clique in H has an actual visible certificate of its
hidden bit. The generic extension construction supplies it. -/
theorem H_certifies {n : ℕ} (r : Fin n ↪ ℕ) (hn : 3≤n) (hcl : Clique H (range r)) :
    ∃ z : Fin n ↪ ℕ, Cert H r z (decide (H.P (range r))) := by
  let D := Finset.univ.image r
  let p := Condition.restrictTo H H_valid D
  have hD : (↑D : Set ℕ) = range r := by ext x; simp [D]
  have hr : range r ⊆ (↑D : Set ℕ) := hD.ge
  have hcl' : Clique p.data (range r) := hcl.transfer (restrict_agree H D).symm hr
  let z : Fin n ↪ ℕ := ⟨fun i => D.sup id + 1 + i.val,fun i j h => Fin.ext (by change D.sup id + 1 + i.val = D.sup id + 1 + j.val at h; omega)⟩
  have hf : Disjoint (↑D : Set ℕ) (range z) := by
    apply Set.disjoint_left.mpr
    intro x hx hz
    obtain ⟨i,rfl⟩ := hz
    have h := Finset.le_sup (f:=id) hx
    change D.sup id + 1 + i.val ≤ D.sup id at h
    omega
  let b := decide (H.P (range r))
  have hb : p.data.P (range r) ↔ b=true := ((restrict_agree H D).P _ hr).trans (by simp [b])
  let q : Condition := ⟨D∪Finset.univ.image z,certify p.data r z b,by
    have h := certify_supported (b:=b) (z:=z) p.supported hr
    change Supported (certify p.data r z b) ((↑D : Set ℕ) ∪ range z) at h
    simpa only [Finset.coe_union,Finset.coe_image,Finset.coe_univ,Set.image_univ] using h, valid_certify p.supported hf hcl' p.valid hb⟩
  have hqp : Condition.Extends q p := ⟨Finset.subset_union_left,certify_agree hf hcl'⟩
  obtain ⟨f,hf',hfix⟩ := H_extension hqp (restrict_agree H D).symm
  have hc := certify_contains (b:=b) p.supported hr hf hn
  have hmap : Cert (permute q.data f) (r.trans f.toEmbedding) (z.trans f.toEmbedding) b :=
    hc.map f (perm_pres _ _) (Set.subset_univ _)
  have hsub := hmap.subset_of_supported (Condition.perm q f).supported
  have hH := hmap.transfer hf'.symm hsub
  have hrr : r.trans f.toEmbedding=r := by ext i; exact hfix _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  rw [hrr] at hH
  exact ⟨z.trans f.toEmbedding,hH⟩

/-- Visible global automorphisms of H preserve all hidden predicates:
the two signs have existential visible witnesses. -/
theorem visible_auto_hidden (f : Equiv.Perm ℕ) (h : VisiblePres H H f Set.univ) : Pres H H f Set.univ := by
  refine ⟨h,?_⟩
  intro R _
  have forward (Q : Set ℕ) (hf : VisiblePres H H f Set.univ) (hq : H.P Q) : H.P (f '' Q) := by
    obtain ⟨hfin,hcard,hcl⟩ := H_valid.support Q hq
    let D := hfin.toFinset
    let r := enumeration D
    have hR : range r=Q := (enumeration_range D).trans hfin.coe_toFinset
    have hn : 3≤D.card := by rw [Set.ncard_eq_toFinset_card Q hfin] at hcard; exact hcard
    obtain ⟨z,hz⟩ := H_certifies r hn (hR.symm ▸ hcl)
    have hmap := hz.map f hf (Set.subset_univ _)
    have hp' := (H_valid.rule _ _ _ hmap).mpr (by simp [hR,hq])
    have hrr : range (r.trans f.toEmbedding)=f '' Q := by rw [←hR]; ext x; simp [range_comp]
    rwa [hrr] at hp'
  constructor
  · exact forward R h
  · intro hR
    have hinv : VisiblePres H H f.symm Set.univ := by
      constructor
      · intro x _ y _; simpa using (h.G (f.symm x) (mem_univ _) (f.symm y) (mem_univ _)).symm
      · intro x _ y _; simpa using (h.S (f.symm x) (mem_univ _) (f.symm y) (mem_univ _)).symm
      · intro x _ y _; simpa using (h.T (f.symm x) (mem_univ _) (f.symm y) (mem_univ _)).symm
      · intro x _; simpa using (h.U (f.symm x) (mem_univ _)).symm
    -- The forward proof uses only the supplied visible automorphism;
    -- repeat it with the inverse and then take the original set.
    obtain ⟨hfin,hcard,hcl⟩ := H_valid.support _ hR
    let D := hfin.toFinset
    let r := enumeration D
    have hQ : range r=f '' R := (enumeration_range D).trans hfin.coe_toFinset
    have hn : 3≤D.card := by rw [Set.ncard_eq_toFinset_card _ hfin] at hcard; exact hcard
    obtain ⟨z,hz⟩ := H_certifies r hn (hQ.symm ▸ hcl)
    have hmap := hz.map f.symm hinv (Set.subset_univ _)
    have hp' := (H_valid.rule _ _ _ hmap).mpr (by simp [hQ,hR])
    have hrr : range (r.trans f.symm.toEmbedding)=R := by
      rw [show range (r.trans f.symm.toEmbedding)=f.symm '' range r by ext x; simp [range_comp],hQ,←Set.image_comp]
      simp
    rwa [hrr] at hp'

#print axioms H_certifies
#print axioms visible_auto_hidden
end
end HiddenClique
