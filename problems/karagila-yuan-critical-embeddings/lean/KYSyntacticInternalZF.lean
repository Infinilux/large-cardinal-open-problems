import KYSyntacticForcingModel
import KYGroundOrbitReplacement

/-! Internal sets, pairs, and definable induction in arbitrary first-order
ZF models. Neither the membership relation nor a named internal relation
is assumed externally well-founded. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open GroundOrbit (relabel realize_relabel)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 900000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

include M in
theorem ext (a b : A) (h : ∀ z, R z a ↔ R z b) : a=b :=
  (Axioms.realize_axExtensionality R).1 (M _ .extensionality) a b h

def sub (a b : A) : Prop := ∀ z, R z a → R z b

include M in
theorem upairExists (a b : A) : ∃ x, ∀ z, R z x ↔ z=a ∨ z=b :=
  (Axioms.realize_axPairing R).1 (M _ .pairing) a b

noncomputable def upair (a b : A) : A := (upairExists R M a b).choose

theorem mem_upair (a b z : A) : R z (upair R M a b) ↔ z=a ∨ z=b :=
  (upairExists R M a b).choose_spec z

noncomputable def single (a : A) : A := upair R M a a

theorem mem_single (a z : A) : R z (single R M a) ↔ z=a :=
  (mem_upair R M a a z).trans or_self_iff

noncomputable def pair (a b : A) : A :=
  upair R M (single R M a) (upair R M a b)

theorem pair_inj {a b c d : A} (h : pair R M a b=pair R M c d) : a=c ∧ b=d := by
  have ha : R (single R M a) (pair R M a b) := (mem_upair R M _ _ _).2 (.inl rfl)
  have hc := (mem_upair R M _ _ _).1 (h ▸ ha : R (single R M a) (pair R M c d))
  have hac : a=c := by
    rcases hc with he|he
    · exact ((mem_single R M c a).1 (he ▸ (mem_single R M a a).2 rfl))
    · exact ((mem_single R M a c).1 (he.symm ▸ (mem_upair R M c d c).2 (.inl rfl))).symm
  subst c
  refine ⟨rfl,?_⟩
  have hb : R (upair R M a b) (pair R M a b) := (mem_upair R M _ _ _).2 (.inr rfl)
  have hd : R (upair R M a d) (pair R M a d) := (mem_upair R M _ _ _).2 (.inr rfl)
  have h₁ := (mem_upair R M _ _ _).1 (h ▸ hb : R (upair R M a b) (pair R M a d))
  have h₂ := (mem_upair R M _ _ _).1 (h.symm ▸ hd : R (upair R M a d) (pair R M a b))
  have ha_or (x y : A) (he : upair R M a x=upair R M a y) : x=a ∨ x=y :=
    (mem_upair R M a y x).1 (he ▸ (mem_upair R M a x x).2 (.inr rfl))
  have sing (x : A) (he : upair R M a x=single R M a) : x=a :=
    (mem_single R M a x).1 (he ▸ (mem_upair R M a x x).2 (.inr rfl))
  rcases h₁ with h₁|h₁
  · have hba := sing b h₁
    rcases h₂ with h₂|h₂
    · exact hba.trans (sing d h₂).symm
    · exact hba.trans ((ha_or d b h₂).elim id (fun he => he.trans hba)).symm
  · rcases ha_or b d h₁ with he|he
    · exact he.trans ((ha_or d b h₁.symm).elim id (fun ht => ht.trans he)).symm
    · exact he

theorem realize_pairAt_any {n : ℕ} (z a b : Fin n) (ρ : Fin n → A) :
    realize R (pairAt z a b) ρ ↔ ρ z=pair R M (ρ a) (ρ b) := by
  simp only [pairAt,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,realize]
  change (∃ x y, (∀ v, R v x ↔ v=ρ a) ∧ (∀ v, R v y ↔ v=ρ a ∨ v=ρ b) ∧
    (∀ v, R v (ρ z) ↔ v=x ∨ v=y)) ↔ _
  constructor
  · rintro ⟨x,y,hx,hy,hz⟩
    have h₁ := ext R M x (single R M (ρ a)) (fun v => (hx v).trans (mem_single R M _ _).symm)
    have h₂ := ext R M y (upair R M (ρ a) (ρ b)) (fun v => (hy v).trans (mem_upair R M _ _ _).symm)
    subst x y
    exact ext R M _ _ (fun v => (hz v).trans (mem_upair R M _ _ _).symm)
  · rintro he
    exact ⟨single R M (ρ a),upair R M (ρ a) (ρ b),mem_single R M _,mem_upair R M _ _,
      fun v => he.symm ▸ mem_upair R M _ _ v⟩

theorem realize_pairMemAt_any {n : ℕ} (f a b : Fin n) (ρ : Fin n → A) :
    realize R (pairMemAt f a b) ρ ↔ R (pair R M (ρ a) (ρ b)) (ρ f) := by
  simp only [pairMemAt,realize,realize_pairAt_any R M]
  change (∃ z, R z (ρ f) ∧ z=pair R M (ρ a) (ρ b)) ↔ _
  exact ⟨fun ⟨z,h,he⟩ => he ▸ h,fun h => ⟨_,h,rfl⟩⟩

def subAt {n : ℕ} (a b : Fin n) : Formula n := Axioms.all (Axioms.imp (.mem 0 a.succ) (.mem 0 b.succ))

theorem realize_subAt {n : ℕ} (a b : Fin n) (ρ : Fin n → A) :
    realize R (subAt a b) ρ ↔ sub R (ρ a) (ρ b) := by
  simp only [subAt,sub,Axioms.realize_all,Axioms.realize_imp,realize]
  rfl

include M in
theorem powerExists (a : A) : ∃ x, ∀ z, R z x ↔ sub R z a :=
  (PowerNames.Pure.realize_axPower R).1 (M _ .power) a

noncomputable def power (a : A) : A := (powerExists R M a).choose

theorem mem_power (a z : A) : R z (power R M a) ↔ sub R z a :=
  (powerExists R M a).choose_spec z

include M in
theorem sUnionExists (a : A) : ∃ x, ∀ z, R z x ↔ ∃ y, R y a ∧ R z y :=
  (Axioms.realize_axUnion R).1 (M _ .union) a

noncomputable def sUnion (a : A) : A := (sUnionExists R M a).choose

theorem mem_sUnion (a z : A) : R z (sUnion R M a) ↔ ∃ y, R y a ∧ R z y :=
  (sUnionExists R M a).choose_spec z

noncomputable def union (a b : A) : A := sUnion R M (upair R M a b)

theorem mem_union (a b z : A) : R z (union R M a b) ↔ R z a ∨ R z b := by
  rw [union,mem_sUnion R M]
  simp only [mem_upair R M]
  constructor
  · rintro ⟨v,(rfl|rfl),hv⟩
    · exact .inl hv
    · exact .inr hv
  · rintro (ha|hb)
    · exact ⟨a,.inl rfl,ha⟩
    · exact ⟨b,.inr rfl,hb⟩

/-- A predicate on the external carrier presented by one standard finite
formula with an actual parameter tuple. No predicate for standardness. -/
structure Def (f : A → Prop) where
  n : ℕ
  formula : Formula (n+1)
  env : Fin n → A
  exact : ∀ x, realize R formula (extend x env) ↔ f x

include M in
theorem sepExists (a : A) {f : A → Prop} (h : Def R f) :
    ∃ x, ∀ z, R z x ↔ R z a ∧ f z := by
  have H := (realize_allClose R (axSeparation h.formula)).1 (M _ (.separation h.formula)) h.env
  obtain ⟨x,hx⟩ := (realize_axSeparation R _ h.env).1 H a
  exact ⟨x,fun z => (hx z).trans (Iff.rfl.and (h.exact z))⟩

noncomputable def sep (a : A) {f : A → Prop} (h : Def R f) : A := (sepExists R M a h).choose

theorem mem_sep (a : A) {f : A → Prop} (h : Def R f) (z : A) :
    R z (sep R M a h) ↔ R z a ∧ f z := (sepExists R M a h).choose_spec z

private def productEntry : Formula 3 :=
  .ex (.ex ((Formula.mem 1 3).and ((Formula.mem 0 4).and (pairAt 2 1 0))))

noncomputable def product (a b : A) : A :=
  sep R M (power R M (power R M (union R M a b)))
    (show Def R (fun z => ∃ x y, R x a ∧ R y b ∧ z=pair R M x y) from
      ⟨2,productEntry,extend a (extend b Fin.elim0),by
         intro z
         simp only [productEntry,realize,realize_pairAt_any R M]
         rfl⟩)

theorem mem_product (a b z : A) : R z (product R M a b) ↔
    ∃ x y, R x a ∧ R y b ∧ z=pair R M x y := by
  rw [product,mem_sep R M]
  refine ⟨And.right,?_⟩
  rintro ⟨x,y,hx,hy,rfl⟩
  refine ⟨(mem_power R M _ _).2 ?_,x,y,hx,hy,rfl⟩
  intro v hv
  have he := (mem_upair R M _ _ _).1 hv
  apply (mem_power R M _ _).2
  rintro w hw
  rcases he with rfl|rfl
  · have he := (mem_single R M _ _).1 hw
    exact he.symm ▸ (mem_union R M a b x).2 (.inl hx)
  · rcases (mem_upair R M _ _ _).1 hw with rfl|rfl
    · exact (mem_union R M a b _).2 (.inl hx)
    · exact (mem_union R M a b _).2 (.inr hy)

theorem pair_mem_product (a b x y : A) : R (pair R M x y) (product R M a b) ↔ R x a ∧ R y b := by
  rw [mem_product R M]
  exact ⟨fun ⟨x',y',hx,hy,he⟩ => by obtain ⟨rfl,rfl⟩ := pair_inj R M he; exact ⟨hx,hy⟩,
    fun ⟨hx,hy⟩ => ⟨x,y,hx,hy,rfl⟩⟩

/-- Minimal element condition for *internally present* subsets of q. It
is the satisfaction of the ordinary set-bounded well-foundedness
formula when the lower relation has a pure definition. -/
def SetWF (q : A) (lower : A → A → Prop) : Prop :=
  ∀ s, sub R s q → (∃ x, R x s) → ∃ x, R x s ∧ ∀ y, R y s → ¬ lower y x

include M in
theorem inductionOn_def {q : A} {lower : A → A → Prop}
    (hWF : SetWF R q lower) {f : A → Prop}
    (hBad : Def R (fun x => ¬ f x))
    (hStep : ∀ x, R x q → (∀ y, R y q → lower y x → f y) → f x) :
    ∀ x, R x q → f x := by
  intro x hx
  by_contra hf
  let b := sep R M q hBad
  have hb : R x b := (mem_sep R M q hBad x).2 ⟨hx,hf⟩
  have hsub : sub R b q := fun z hz => ((mem_sep R M q hBad z).1 hz).1
  obtain ⟨y,hy,hmin⟩ := hWF b hsub ⟨x,hb⟩
  apply ((mem_sep R M q hBad y).1 hy).2
  apply hStep y (hsub _ hy)
  intro z hz hl
  by_contra hn
  exact hmin z ((mem_sep R M q hBad z).2 ⟨hz,hn⟩) hl

#print axioms realize_pairMemAt_any
#print axioms pair_mem_product
#print axioms inductionOn_def
end KaragilaYuan.SyntacticForcingModel.InternalZF

