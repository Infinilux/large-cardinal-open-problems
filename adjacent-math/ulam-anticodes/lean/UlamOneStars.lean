
import UlamOneBase

namespace UlamEndpoint
open Finset

def edgeOf {n : Nat} (a b : Fin n) (hne : a≠b) : Edge n :=
  if h : a<b then edge a b h else edge b a (lt_of_le_of_ne (le_of_not_gt h) hne.symm)

theorem hit_edgeOf {n : Nat} {a b c : Fin n} (hne : a≠b) :
    hit (edgeOf a b hne) c ↔ a=c ∨ b=c := by
  by_cases h : a<b
  · simp [edgeOf,h,hit,edge]
  · simp [edgeOf,h,hit,edge,or_comm]

theorem edgeOf_hit1 {n : Nat} {a b : Fin n} (hne : a≠b) : hit (edgeOf a b hne) a :=
  (hit_edgeOf hne).mpr (Or.inl rfl)

theorem edgeOf_hit2 {n : Nat} {a b : Fin n} (hne : a≠b) : hit (edgeOf a b hne) b :=
  (hit_edgeOf hne).mpr (Or.inr rfl)

theorem singleton_hits_center {n : Nat} {E F : Edge n → Prop} (hm : multi E)
    {a z : Fin n} (ha : star E a) (hf : ¬ multi F) (h : star (diff E F) z) :
    star F a := by
  intro e he
  by_contra hh
  have hn : ¬ E e := fun h' => hh (ha e h')
  have hF (f : Edge n) (h' : F f) : f=e := by
    by_contra hne
    exact hf ⟨f,e,h',he,hne⟩
  have hEz : star E z := by
    intro f hE
    have hnot : ¬F f := fun h' => hn (hF f h' ▸ hE)
    exact h f (fun hi => hnot (hi.mp hE))
  have az := distinct_edges_center hm ha hEz
  exact hh (az.symm ▸ h e (fun hi => hn (hi.mpr he)))

/-- Stars with different centers can differ by a star only in the
three-edge pattern on their two centers and a third vertex. -/
theorem two_center_pattern {n : Nat} {E F : Edge n → Prop} (hmE : multi E) (hmF : multi F)
    {a b w : Fin n} (hab : a≠b) (ha : star E a) (hb : star F b)
    (hw : star (diff E F) w) :
    a≠w ∧ b≠w ∧
    (∀ e, E e ↔ hit e a ∧ (hit e b ∨ hit e w)) ∧
    (∀ e, F e ↔ hit e b ∧ (hit e a ∨ hit e w)) := by
  classical
  let e₀ := edgeOf a b hab
  have h₀a : hit e₀ a := edgeOf_hit1 hab
  have h₀b : hit e₀ b := edgeOf_hit2 hab
  have hshared : ∀ e, E e → F e → e=e₀ :=
    fun e he hf => hit2_unique hab (ha e he) (hb e hf) h₀a h₀b
  have hcommon : E e₀ ∧ F e₀ := by
    by_contra hh
    have hdis : ∀ e, E e → ¬F e := fun e he hf =>
      hh (hshared e he hf ▸ And.intro he hf)
    have hEa : star E w := fun e he => hw e (fun hf => hdis e he (hf.mp he))
    have hFb : star F w := fun e hf => hw e (fun hf' => hdis e (hf'.mpr hf) hf)
    exact hab ((distinct_edges_center hmE ha hEa).trans (distinct_edges_center hmF hb hFb).symm)
  obtain ⟨e₁,he₁,hn₁⟩ : ∃ e₁, E e₁ ∧ e₁≠e₀ := by
    obtain ⟨e,f,he,hf,hn⟩ := hmE
    by_cases hh : e=e₀
    · exact ⟨f,hf,fun hh' => hn (hh.trans hh'.symm)⟩
    · exact ⟨e,he,hh⟩
  obtain ⟨f₁,hf₁,hn₂⟩ : ∃ f₁, F f₁ ∧ f₁≠e₀ := by
    obtain ⟨e,f,he,hf,hn⟩ := hmF
    by_cases hh : e=e₀
    · exact ⟨f,hf,fun hh' => hn (hh.trans hh'.symm)⟩
    · exact ⟨e,he,hh⟩
  have hresE (e : Edge n) (hE : E e) (hn : e≠e₀) : hit e w :=
    hw e (fun hi => hn (hshared e hE (hi.mp hE)))
  have hresF (e : Edge n) (hF : F e) (hn : e≠e₀) : hit e w :=
    hw e (fun hi => hn (hshared e (hi.mpr hF) hF))
  have haw : a≠w := by
    intro h
    exact hn₂ (hit2_unique hab (h.symm ▸ hresF f₁ hf₁ hn₂) (hb f₁ hf₁) h₀a h₀b)
  have hbw : b≠w := by
    intro h
    exact hn₁ (hit2_unique hab (ha e₁ he₁) (h.symm ▸ hresE e₁ he₁ hn₁) h₀a h₀b)
  refine ⟨haw,hbw,?_,?_⟩
  · intro e
    refine ⟨?_,?_⟩
    · intro he
      refine ⟨ha e he,?_⟩
      by_cases h : e=e₀
      · exact Or.inl (h.symm ▸ h₀b)
      · exact Or.inr (hresE e he h)
    · rintro ⟨hEa,hEb|hEw⟩
      · exact (hit2_unique hab hEa hEb h₀a h₀b).symm ▸ hcommon.1
      · exact (hit2_unique haw hEa hEw (ha e₁ he₁) (hresE e₁ he₁ hn₁)).symm ▸ he₁
  · intro e
    refine ⟨?_,?_⟩
    · intro he
      refine ⟨hb e he,?_⟩
      by_cases h : e=e₀
      · exact Or.inl (h.symm ▸ h₀a)
      · exact Or.inr (hresF e he h)
    · rintro ⟨hFb,hFa|hFw⟩
      · exact (hit2_unique hab hFa hFb h₀a h₀b).symm ▸ hcommon.2
      · exact (hit2_unique hbw hFb hFw (hb f₁ hf₁) (hresF f₁ hf₁ hn₂)).symm ▸ hf₁

theorem singleton_intersect {n : Nat} {E F : Edge n → Prop} (hE : ¬multi E) (hF : ¬multi F)
    {e f : Edge n} (he : E e) (hf : F f) (h : ∃ z, star (diff E F) z) :
    ∃ z, hit e z ∧ hit f z := by
  by_cases h₀ : e=f
  · subst f
    exact ⟨e.val.1,Or.inl rfl,Or.inl rfl⟩
  · obtain ⟨z,hz⟩ := h
    exact ⟨z,hz e (fun hi => hF ⟨e,f,hi.mp he,hf,h₀⟩),
      hz f (fun hi => hE ⟨e,f,he,hi.mpr hf,h₀⟩)⟩

theorem adjacent_no_triangle {n : Nat} {a b c : Fin n} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    {e f g : Edge n} (he : hit e a ∧ hit e b) (hf : hit f b ∧ hit f c)
    (hg : hit g a ∧ hit g c) (he' : e.val.2.val=e.val.1.val+1)
    (hf' : f.val.2.val=f.val.1.val+1) (hg' : g.val.2.val=g.val.1.val+1) : False := by
  have step (z : Edge n) (i j : Fin n) (hne : i≠j) (hzi : hit z i) (hzj : hit z j)
      (hz' : z.val.2.val=z.val.1.val+1) : i.val=j.val+1 ∨ j.val=i.val+1 := by
    rcases hzi with he|he <;> rcases hzj with hf|hf
    · exact (hne (he.symm.trans hf)).elim
    · exact Or.inr (hf ▸ (he ▸ hz'))
    · exact Or.inl (he ▸ (hf ▸ hz'))
    · exact (hne (he.symm.trans hf)).elim
  have h1 := step e a b hab he.1 he.2 he'
  have h2 := step f b c hbc hf.1 hf.2 hf'
  have h3 := step g a c hac hg.1 hg.2 hg'
  omega

theorem all_small_common_center {n : Nat} (hn : 1≤n) (S : Finset (Perm n))
    (hsmall : ∀ p∈S, ¬multi (inv p))
    (hpair : ∀ p∈S, ∀ q∈S, ∃ a, star (diff (inv p) (inv q)) a) :
    ∃ a, ∀ p∈S, star (inv p) a := by
  classical
  by_cases h : ∃ p∈S, ∃ e, inv p e
  · obtain ⟨p,hp,⟨e,he⟩⟩ := h
    let a := e.val.1
    let b := e.val.2
    have hab : a<b := e.prop
    have one_adj (p : Perm n) (hp : p∈S) (e : Edge n) (he : inv p e) :
        e.val.2.val=e.val.1.val+1 :=
      single_inv_adjacent e.prop he (hsmall p hp)
    by_cases ha : ∀ q∈S, star (inv q) a
    · exact ⟨a,ha⟩
    · by_cases hb : ∀ q∈S, star (inv q) b
      · exact ⟨b,hb⟩
      · exfalso
        simp only [star,not_forall] at ha hb
        obtain ⟨q,hq,f,hf,hfa⟩ := ha
        obtain ⟨r,hr,g,hg,hgb⟩ := hb
        obtain ⟨z,hze,hzf⟩ := singleton_intersect (hsmall p hp) (hsmall q hq) he hf (hpair p hp q hq)
        obtain ⟨w,hwe,hwg⟩ := singleton_intersect (hsmall p hp) (hsmall r hr) he hg (hpair p hp r hr)
        obtain ⟨c,hcf,hcg⟩ := singleton_intersect (hsmall q hq) (hsmall r hr) hf hg (hpair q hq r hr)
        have hfb : hit f b := by
          rcases hze with hh|hh
          · exfalso
            apply hfa
            change hit f e.val.1
            rw [hh]
            exact hzf
          · change hit f e.val.2
            rw [hh]
            exact hzf
        have hga : hit g a := by
          rcases hwe with hh|hh
          · change hit g e.val.1
            rw [hh]
            exact hwg
          · exfalso
            apply hgb
            change hit g e.val.2
            rw [hh]
            exact hwg
        have hac : a≠c := fun hc => hfa (hc.symm ▸ hcf)
        have hbc : b≠c := fun hc => hgb (hc.symm ▸ hcg)
        exact adjacent_no_triangle (ne_of_lt hab) hac hbc ⟨Or.inl rfl,Or.inr rfl⟩
          ⟨hfb,hcf⟩ ⟨hga,hcg⟩ (one_adj p hp e he) (one_adj q hq f hf) (one_adj r hr g hg)
  · refine ⟨⟨0,by omega⟩,?_⟩
    intro p hp e he
    exact (h ⟨p,hp,e,he⟩).elim

#print axioms all_small_common_center
#print axioms two_center_pattern
end UlamEndpoint

