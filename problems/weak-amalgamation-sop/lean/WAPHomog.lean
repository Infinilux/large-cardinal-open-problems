import WAPLimit

open Set Function
open scoped Classical
namespace HiddenClique
noncomputable section
variable {A B : Type}

/-- The exact induced partial isomorphism on the visible reduct. -/
structure VisiblePres (d : Data A) (e : Data B) (f : A → B) (D : Set A) : Prop where
  G : ∀ x∈D, ∀ y∈D, d.G x y ↔ e.G (f x) (f y)
  S : ∀ x∈D, ∀ y∈D, d.S x y ↔ e.S (f x) (f y)
  T : ∀ x∈D, ∀ y∈D, d.T x y ↔ e.T (f x) (f y)
  U : ∀ x∈D, d.U x ↔ e.U (f x)

/-- The same partial map also preserves every hidden clique bit. -/
structure Pres (d : Data A) (e : Data B) (f : A → B) (D : Set A) : Prop extends VisiblePres d e f D where
  P : ∀ R⊆D, d.P R ↔ e.P (f '' R)

theorem Pres.mono {d : Data A} {e : Data B} {f : A→B} {D E : Set A} (h : Pres d e f D) (he : E⊆D) : Pres d e f E :=
  ⟨⟨fun x hx y hy => h.G x (he hx) y (he hy),fun x hx y hy => h.S x (he hx) y (he hy),
    fun x hx y hy => h.T x (he hx) y (he hy),fun x hx => h.U x (he hx)⟩,fun R hR => h.P R (hR.trans he)⟩

theorem pres_of_agree_perm {d e : Data A} (f : Equiv.Perm A) (D : Set A)
    (h : Agree e (permute d f) (f '' D)) : Pres d e f D := by
  refine ⟨⟨?_ ,?_ ,?_ ,?_⟩,?_⟩
  · intro x hx y hy; simpa [permute] using (h.G _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)).symm
  · intro x hx y hy; simpa [permute] using (h.S _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)).symm
  · intro x hx y hy; simpa [permute] using (h.T _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)).symm
  · intro x hx; simpa [permute] using (h.U _ (mem_image_of_mem _ hx)).symm
  · intro R hR
    simpa [permute,←Set.image_comp] using (h.P (f '' R) (Set.image_mono hR)).symm

theorem agree_perm_of_pres {d e : Data A} (f : Equiv.Perm A) (D : Set A) (h : Pres d e f D) :
    Agree e (permute d f) (f '' D) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; simpa [permute] using (h.G x hx y hy).symm
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; simpa [permute] using (h.S x hx y hy).symm
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; simpa [permute] using (h.T x hx y hy).symm
  · rintro _ ⟨x,hx,rfl⟩; simpa [permute] using (h.U x hx).symm
  · intro R hR
    have hRD : f.symm '' R⊆D := by
      rintro _ ⟨x,hx,rfl⟩; obtain ⟨y,hy,rfl⟩ := hR hx; simpa using hy
    simpa [permute,←Set.image_comp] using (h.P _ hRD).symm

theorem Pres.inverse {d e : Data A} {f : Equiv.Perm A} {D : Set A} (h : Pres d e f D) : Pres e d f.symm (f '' D) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; simpa using (h.G x hx y hy).symm
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; simpa using (h.S x hx y hy).symm
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; simpa using (h.T x hx y hy).symm
  · rintro _ ⟨x,hx,rfl⟩; simpa using (h.U x hx).symm
  · intro R hR
    have hRD : f.symm '' R⊆D := by
      rintro _ ⟨x,hx,rfl⟩; obtain ⟨y,hy,rfl⟩ := hR hx; simpa using hy
    simpa [←Set.image_comp] using (h.P _ hRD).symm

theorem permute_comp (d : Data ℕ) (f g : Equiv.Perm ℕ) : permute (permute d f) g = permute d (f.trans g) := by
  apply Condition.data_ext <;> try rfl
  funext R; change d.P (f.symm '' (g.symm '' R)) = d.P ((f.trans g).symm '' R)
  rw [←Set.image_comp]; rfl

/-- An actual finite partial automorphism of the expanded structure H;
a permutation records a temporary total bijection extending the finite
map, not yet a full automorphism. -/
structure PartialIso where
  dom : Finset ℕ
  map : Equiv.Perm ℕ
  pres : Pres H H map dom

namespace PartialIso

def Extends (q p : PartialIso) : Prop := p.dom⊆q.dom ∧ ∀ x∈p.dom, q.map x=p.map x

theorem extends_refl (p : PartialIso) : Extends p p := ⟨Subset.rfl,fun _ _ => rfl⟩

theorem extends_trans {p q r : PartialIso} (h : Extends r q) (k : Extends q p) : Extends r p :=
  ⟨k.1.trans h.1,fun x hx => (h.2 x (k.1 hx)).trans (k.2 x hx)⟩

def inv (p : PartialIso) : PartialIso := ⟨p.dom.image p.map,p.map.symm,by simpa only [Finset.coe_image] using p.pres.inverse⟩

theorem inv_inv (p : PartialIso) : inv (inv p)=p := by
  have hd : (inv (inv p)).dom=p.dom := by simp [inv,Finset.image_image]
  have hm : (inv (inv p)).map=p.map := rfl
  cases p; simp_all [inv]

theorem inv_extends {p q : PartialIso} (h : Extends q p) : Extends (inv q) (inv p) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨y,h.1 hy,h.2 y hy⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    change q.map.symm (p.map y)=p.map.symm (p.map y)
    rw [← h.2 y hy,q.map.symm_apply_apply,h.2 y hy,p.map.symm_apply_apply]

/-- The true extension property of H extends any finite partial
isomorphism to include one more domain element. -/
theorem forth (p : PartialIso) (x : ℕ) : ∃ q, Extends q p ∧ x∈q.dom := by
  let D := insert x p.dom
  let R := p.dom.image p.map
  let a := Condition.restrictTo H H_valid R
  let b := Condition.perm (Condition.restrictTo H H_valid D) p.map
  have hR : (↑R : Set ℕ) = p.map '' ↑p.dom := Finset.coe_image
  have hp : Agree H (permute H p.map) R := by rw [hR]; exact agree_perm_of_pres p.map _ p.pres
  have hd : (↑R : Set ℕ) ⊆ p.map '' (↑D : Set ℕ) := by rw [hR]; exact Set.image_mono (Finset.subset_insert _ _)
  have hb : Agree b.data (permute H p.map) (p.map '' (↑D : Set ℕ)) := agree_permute (restrict_agree H D) p.map
  have ha : Agree H a.data R := (restrict_agree H R).symm
  have hba : Condition.Extends b a := by
    refine ⟨?_,(hb.mono hd).trans (hp.symm.trans ha)⟩
    exact Finset.image_subset_image (Finset.subset_insert _ _)
  obtain ⟨e,he,hef⟩ := H_extension hba ha
  let g := p.map.trans e
  have hdom : (↑(Condition.perm b e).dom : Set ℕ)=g '' (↑D : Set ℕ) := by
    rw [Condition.perm_dom]; change e '' ↑(D.image p.map)=_; rw [Finset.coe_image,←Set.image_comp]; rfl
  have hdata : (Condition.perm b e).data=permute (restrict H D) g := permute_comp _ _ _
  rw [hdom,hdata] at he
  have hpres := pres_of_agree_perm g (↑D : Set ℕ) he
  have hpres' : Pres H H g D := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · intro y hy z hz; exact ((restrict_agree H D).G y hy z hz).symm.trans (hpres.G y hy z hz)
    · intro y hy z hz; exact ((restrict_agree H D).S y hy z hz).symm.trans (hpres.S y hy z hz)
    · intro y hy z hz; exact ((restrict_agree H D).T y hy z hz).symm.trans (hpres.T y hy z hz)
    · intro y hy; exact ((restrict_agree H D).U y hy).symm.trans (hpres.U y hy)
    · intro T hT; exact ((restrict_agree H D).P T hT).symm.trans (hpres.P T hT)
  refine ⟨⟨D,g,hpres'⟩,⟨Finset.subset_insert _ _,?_⟩,Finset.mem_insert_self _ _⟩
  intro y hy
  exact hef (p.map y) (Finset.mem_image_of_mem _ hy)

/-- Extend the range by applying the same result to the inverse. -/
theorem back (p : PartialIso) (x : ℕ) : ∃ q, Extends q p ∧ x∈(inv q).dom := by
  obtain ⟨q,hq,hx⟩ := forth (inv p) x
  refine ⟨inv q,?_,?_⟩
  · simpa only [inv_inv] using inv_extends hq
  · simpa only [inv_inv] using hx

/-- A concrete back-and-forth chain. -/
def step (p : PartialIso) (n : ℕ) : PartialIso := (back (forth p n).choose n).choose

theorem step_ext (p : PartialIso) (n : ℕ) : Extends (step p n) p :=
  extends_trans (back (forth p n).choose n).choose_spec.1 (forth p n).choose_spec.1

theorem step_dom (p : PartialIso) (n : ℕ) : n∈(step p n).dom :=
  (back (forth p n).choose n).choose_spec.1.1 (forth p n).choose_spec.2

theorem step_ran (p : PartialIso) (n : ℕ) : n∈(inv (step p n)).dom := (back (forth p n).choose n).choose_spec.2

def chain (p : PartialIso) : ℕ → PartialIso
  | 0 => p
  | n+1 => step (chain p n) n

theorem chain_mono (p : PartialIso) {i j : ℕ} (h : i≤j) : Extends (chain p j) (chain p i) := by
  induction h with
  | refl => exact extends_refl _
  | step _ ih => exact extends_trans (step_ext _ _) ih

def limitFun (p : PartialIso) (x : ℕ) : ℕ := (chain p (x+1)).map x

def limitInv (p : PartialIso) (y : ℕ) : ℕ := (chain p (y+1)).map.symm y

theorem limit_agree (p : PartialIso) (n x : ℕ) (hx : x∈(chain p n).dom) : limitFun p x=(chain p n).map x := by
  let k := max n (x+1)
  have h1 := chain_mono p (show n≤k from le_max_left ..)
  have h2 := chain_mono p (show x+1≤k from le_max_right ..)
  exact (h2.2 x (step_dom _ _)).symm.trans (h1.2 x hx)

theorem limit_inv_agree (p : PartialIso) (n x : ℕ) (hx : x∈(inv (chain p n)).dom) : limitInv p x=(chain p n).map.symm x := by
  let k := max n (x+1)
  have h1 := inv_extends (chain_mono p (show n≤k from le_max_left ..))
  have h2 := inv_extends (chain_mono p (show x+1≤k from le_max_right ..))
  exact (h2.2 x (step_ran _ _)).symm.trans (h1.2 x hx)

def limit (p : PartialIso) : Equiv.Perm ℕ where
  toFun := limitFun p
  invFun := limitInv p
  left_inv := by
    intro x
    have h : (limitFun p x)∈(inv (chain p (x+1))).dom := Finset.mem_image_of_mem _ (step_dom _ _)
    rw [limit_inv_agree p (x+1) _ h]; exact (chain p (x+1)).map.symm_apply_apply x
  right_inv := by
    intro y
    have hy := step_ran (chain p y) y
    obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp hy
    change (chain p (y+1)).map x=y at hxy
    have h : limitInv p y=x := (chain p (y+1)).map.symm_apply_eq.mpr hxy.symm
    rw [h,limit_agree p (y+1) x hx,hxy]

theorem cover_finite_chain (p : PartialIso) (D : Finset ℕ) : ∃ n, D⊆(chain p n).dom := by
  refine ⟨D.sup id+1,?_⟩
  intro x hx
  exact (chain_mono p (Nat.succ_le_succ (Finset.le_sup (f:=id) hx))).1 (step_dom _ _)

/-- The back-and-forth limit is an actual automorphism, not merely a
coherent list of partial maps. -/
theorem limit_pres (p : PartialIso) : Pres H H (limit p) Set.univ := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x _ y _
    obtain ⟨n,hn⟩ := cover_finite_chain p {x,y}
    have hx := hn (Finset.mem_insert_self x {y})
    have hy := hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    change H.G x y ↔ H.G (limitFun p x) (limitFun p y)
    rw [limit_agree p n x hx,limit_agree p n y hy]
    exact (chain p n).pres.G x hx y hy
  · intro x _ y _
    obtain ⟨n,hn⟩ := cover_finite_chain p {x,y}
    have hx := hn (Finset.mem_insert_self x {y})
    have hy := hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    change H.S x y ↔ H.S (limitFun p x) (limitFun p y)
    rw [limit_agree p n x hx,limit_agree p n y hy]
    exact (chain p n).pres.S x hx y hy
  · intro x _ y _
    obtain ⟨n,hn⟩ := cover_finite_chain p {x,y}
    have hx := hn (Finset.mem_insert_self x {y})
    have hy := hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    change H.T x y ↔ H.T (limitFun p x) (limitFun p y)
    rw [limit_agree p n x hx,limit_agree p n y hy]
    exact (chain p n).pres.T x hx y hy
  · intro x _
    change H.U x ↔ H.U (limitFun p x)
    rw [limit_agree p (x+1) x (step_dom _ _)]
    exact (chain p (x+1)).pres.U x (step_dom _ _)
  · intro R _
    by_cases hR : R.Finite
    · obtain ⟨n,hn⟩ := cover_finite_chain p hR.toFinset
      have hsub : R⊆(↑(chain p n).dom : Set ℕ) := fun x hx => hn (hR.mem_toFinset.mpr hx)
      have he : (limit p) '' R=(chain p n).map '' R := Set.image_congr (fun x hx => limit_agree p n x (hsub hx))
      rw [he]
      exact (chain p n).pres.P R hsub
    · exact iff_of_false (fun h => hR (H_valid.support R h).1) (fun h =>
        hR ((H_valid.support _ h).1.of_finite_image (limit p).injective.injOn))

/-- Every finite partial isomorphism extends to a global automorphism. -/
theorem homogeneous (D : Finset ℕ) (f : Equiv.Perm ℕ) (h : Pres H H f D) :
    ∃ g : Equiv.Perm ℕ, Pres H H g Set.univ ∧ ∀ x∈D, g x=f x := by
  let p : PartialIso := ⟨D,f,h⟩
  exact ⟨limit p,limit_pres p,fun x hx => limit_agree p 0 x hx⟩

end PartialIso

#print axioms PartialIso.forth
#print axioms PartialIso.homogeneous
end
end HiddenClique
