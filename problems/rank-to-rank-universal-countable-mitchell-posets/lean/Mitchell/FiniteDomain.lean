import Mitchell.OrdinalSeeds

/-!
# Finite-support domains of the bounded test code

This module checks the concrete domain identification in Appendix A.
Finite cardinality here means the usual cardinality of a set, not the
length of an arbitrary list with duplicates. For a finite seed a the
least ordinal ν with a ⊆ J(ν) is proved to exist below the common λ.
The literal [ν]^|a| domain, its image, and all of its test subsets are
bounded-rank objects. The ordinary finite-seed measure test is therefore
exactly the corresponding member of the previously constructed
bounded test code. This module does not assume a separate object with
unknown finite-support equivalence.
-/
namespace Mitchell
open V
universe u

namespace Formula

def rename {n k : Nat} (r : Fin n → Fin k) : Formula n → Formula k
  | .eq i j => .eq (r i) (r j)
  | .mem i j => .mem (r i) (r j)
  | .neg p => .neg (rename r p)
  | .conj p q => .conj (rename r p) (rename r q)
  | .ex p => .ex (rename (Fin.cases 0 (fun i => (r i).succ)) p)

theorem sat_rename (M : V.{u} → Prop) {n k : Nat} (r : Fin n → Fin k)
    (p : Formula n) (v : Env.{u} k) :
    Sat M (rename r p) v ↔ Sat M p (v ∘ r) := by
  induction p generalizing k with
  | eq | mem => exact Iff.rfl
  | neg p ih => exact not_congr (ih r v)
  | conj p q hp hq => exact and_congr (hp r v) (hq r v)
  | ex p ih =>
    simp only [rename,Sat]
    constructor <;> rintro ⟨x,hx,he⟩ <;> refine ⟨x,hx,?_⟩
    · have he' := (ih (Fin.cases 0 (fun i => (r i).succ)) (push x v)).mp he
      have henv : (push x v ∘ Fin.cases 0 (fun i => (r i).succ)) = push x (v ∘ r) := by
        funext i
        cases i using Fin.cases <;> rfl
      rwa [henv] at he'
    · apply (ih (Fin.cases 0 (fun i => (r i).succ)) (push x v)).mpr
      have henv : (push x v ∘ Fin.cases 0 (fun i => (r i).succ)) = push x (v ∘ r) := by
        funext i
        cases i using Fin.cases <;> rfl
      rwa [henv]

end Formula

theorem BD.rename {n k : Nat} {P : Env.{u} n → Prop} (hp : BD P) (r : Fin n → Fin k) :
    BD (fun v => P (v ∘ r)) := by
  obtain ⟨p,hp⟩ := hp
  exact ⟨p.rename r,fun M hM v hv =>
    (Formula.sat_rename M r p v).trans (hp M hM _ (fun i => hv (r i)))⟩

/-- An exact finite count, encoded by picking a point and then counting
everything different from that point. Quantification is bounded by a. -/
def exactCount : Nat → V.{u} → (V.{u} → Prop) → Prop
  | 0, a, P => ∀ x, x ∈ᵥ a → ¬ P x
  | n+1, a, P => ∃ x, x ∈ᵥ a ∧ P x ∧ exactCount n a (fun y => P y ∧ y ≠ x)

def finiteN (n : Nat) (a : V.{u}) := exactCount n a (fun _ => True)

theorem bd_exactCount (m : Nat) {k : Nat} {a : Env.{u} k → V.{u}}
    {P : Env.{u} k → V.{u} → Prop} (ha : Var a)
    (hp : BD (fun w => P (tail w) (w 0))) :
    BD (fun v => exactCount m (a v) (P v)) := by
  induction m generalizing k with
  | zero => exact BD.all ha hp.neg
  | succ m ih =>
    apply BD.some ha
    apply BD.and hp
    have hp' : BD (fun w : Env (k+2) =>
        P (tail (tail w)) (w 0) ∧ w 0 ≠ w (Fin.succ 0)) := by
      have he : BD (fun w : Env (k+2) => P (tail (tail w)) (w 0)) :=
        hp.rename (Fin.cases 0 (fun i => i.succ.succ))
      exact he.and (BD.eq Var.new Var.new.old).neg
    exact ih (a := fun w => a (tail w)) (P := fun w y => P (tail w) y ∧ y ≠ w 0) ha.old hp'

theorem bd_finiteN (m : Nat) {k : Nat} {a : Env.{u} k → V.{u}} (ha : Var a) :
    BD (fun v => finiteN m (a v)) := by
  have hp : BD (fun w : Env.{u} (k+1) => w 0 = w 0) := BD.eq Var.new Var.new
  exact (bd_exactCount m ha (P := fun _ _ => True)
    (hp.congr (fun _ => ⟨fun _ => trivial,fun _ => rfl⟩)))

theorem exactCount_iff_enumeration (m : Nat) (a : V.{u}) (P : V.{u} → Prop) :
    exactCount m a P ↔ ∃ f : Fin m → V.{u}, Function.Injective f ∧
      ∀ x, (x ∈ᵥ a ∧ P x) ↔ ∃ i, f i = x := by
  induction m generalizing P with
  | zero =>
    constructor
    · intro h
      exact ⟨Fin.elim0,fun i _ _ => Fin.elim0 i,fun x =>
        ⟨fun hx => False.elim (h x hx.1 hx.2),fun ⟨i,_⟩ => Fin.elim0 i⟩⟩
    · rintro ⟨f,_,hf⟩ x hx hp
      obtain ⟨i,_⟩ := (hf x).mp ⟨hx,hp⟩
      exact Fin.elim0 i
  | succ m ih =>
    constructor
    · rintro ⟨x,hxa,hxp,hrem⟩
      obtain ⟨f,hinj,he⟩ := (ih (fun y => P y ∧ y ≠ x)).mp hrem
      refine ⟨push x f,?_ ,?_⟩
      · intro i j h
        cases i using Fin.cases <;> cases j using Fin.cases
        · rfl
        · change x = f _ at h
          exact False.elim (((he _).mpr ⟨_,rfl⟩).2.2 h.symm)
        · change f _ = x at h
          exact False.elim (((he _).mpr ⟨_,rfl⟩).2.2 h)
        · exact congrArg Fin.succ (hinj h)
      · intro y
        constructor
        · intro hy
          by_cases e : y = x
          · exact ⟨0,e.symm⟩
          · obtain ⟨i,hi⟩ := (he y).mp ⟨hy.1,hy.2,e⟩
            exact ⟨i.succ,hi⟩
        · rintro ⟨i,rfl⟩
          cases i using Fin.cases
          · exact ⟨hxa,hxp⟩
          · rename_i j
            have h := (he (f j)).mpr ⟨j,rfl⟩
            exact ⟨h.1,h.2.1⟩
    · rintro ⟨f,hinj,h⟩
      have hx := (h (f 0)).mpr ⟨0,rfl⟩
      refine ⟨f 0,hx.1,hx.2,(ih _).mpr ⟨fun i => f i.succ,?_ ,?_⟩⟩
      · exact fun _ _ e => Fin.succ_inj.mp (hinj e)
      · intro y
        constructor
        · rintro ⟨ha,hp,hn⟩
          obtain ⟨i,hi⟩ := (h y).mp ⟨ha,hp⟩
          cases i using Fin.cases
          · exact False.elim (hn hi.symm)
          · exact ⟨_,hi⟩
        · rintro ⟨i,rfl⟩
          have h' := (h (f i.succ)).mpr ⟨i.succ,rfl⟩
          refine ⟨h'.1,h'.2,fun e => ?_⟩
          exact Fin.succ_ne_zero i (hinj e)

namespace Ladder
variable (A : Ladder.{u}) {j f : A.Carrier → A.Carrier}

theorem bridge_height_ordinal : Ordinal A.height := by
  have ht : Trans A.height := by
    intro x hx y hy
    obtain ⟨n,hn⟩ := (A.union _).mp hx
    exact (A.union _).mpr ⟨n,(A.limit _).trans _ hn _ hy⟩
  refine ⟨ht,?_ ,?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := (A.union _).mp hx
    exact (A.limit _).el_trans _ hn
  · intro x y hx hy
    obtain ⟨n,hn⟩ := (A.union _).mp hx
    obtain ⟨m,hm⟩ := (A.union _).mp hy
    exact ((A.limit n).member hn).compare ((A.limit m).member hm)

theorem small_subset {x ν : V.{u}} (hν : ν ∈ᵥ A.D) (hx : Sub x ν) : x ∈ᵥ A.D := by
  obtain ⟨n,hn⟩ := A.bounded hν
  exact mem_stage.mpr ⟨A.κ n,(A.union _).mpr ⟨_,A.next n⟩,fun t ht =>
    A.level_trans n _ hn _ (hx _ ht)⟩

private theorem finite_family_bounded (n : Nat) (g : Fin n → V.{u})
    (h : ∀ i, g i ∈ᵥ A.D) : ∃ k, ∀ i, g i ∈ᵥ A.level k := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih (fun i => g i.succ) (fun i => h i.succ)
    obtain ⟨l,hl⟩ := A.bounded (h 0)
    refine ⟨max k l,fun i => ?_⟩
    cases i using Fin.cases
    · exact A.mono (Nat.le_max_right ..) _ hl
    · exact A.mono (Nat.le_max_left ..) _ (hk _)

theorem finite_seed_small {a : V.{u}} {m : Nat}
    (hfinite : finiteN m a) (ha : Sub a A.height) : a ∈ᵥ A.D := by
  obtain ⟨g,_,hg⟩ := (exactCount_iff_enumeration m a _).mp hfinite
  obtain ⟨k,hk⟩ := A.finite_family_bounded m g (fun i =>
    A.bridge_height_ordinal.self_sub _ (ha _ ((hg _).mpr ⟨i,rfl⟩).1))
  refine mem_stage.mpr ⟨A.κ k,(A.union _).mpr ⟨_,A.next k⟩,fun x hx => ?_⟩
  obtain ⟨i,rfl⟩ := (hg x).mp ⟨hx,trivial⟩
  exact hk i

theorem seed_image_bound (hf : Good f) {a : V.{u}} {m : Nat}
    (hfinite : finiteN m a) (ha : Sub a A.height) :
    ∃ ν, ν ∈ᵥ A.height ∧ Sub a (J hf ν) := by
  obtain ⟨b,rfl⟩ := A.exists_inc (A.finite_seed_small hfinite ha)
  obtain ⟨n,hn⟩ := hf.cover b
  have hstage : J hf (A.level n) = stage (J hf (A.κ n)) :=
    (elementary_J hf).stage_eq (transitive hf) (A.limit n).toOrdinal (fun x hx => A.J_covers hf x
      (stage_mono ((A.bridge_height_ordinal).trans _ (by
        rw [← A.ordinal_fixed hf A.bridge_height_ordinal]
        exact ((elementary_J hf).mem (transitive hf) _ _).mpr
          ((A.union _).mpr ⟨_,A.next n⟩))) _ hx))
  have hb : A.inc b ∈ᵥ stage (J hf (A.κ n)) := by
    rw [← hstage, ← A.inc_level, A.J_inc]
    exact hn
  refine ⟨A.κ n,(A.union _).mpr ⟨_,A.next n⟩,fun x hx => ?_⟩
  have ho := (elementary_J hf).ord (transitive hf) (A.limit n).toOrdinal
  exact (ho.at_stage (A.bridge_height_ordinal.member (ha _ hx))).mp (stage_trans ho.trans _ hb _ hx)

def LeastSupport (hf : Good f) (a ν : V.{u}) : Prop :=
  ν ∈ᵥ A.height ∧ Sub a (J hf ν) ∧ ∀ μ, μ ∈ᵥ ν → ¬ Sub a (J hf μ)

theorem least_support_exists (hf : Good f) {a : V.{u}} {m : Nat}
    (hfinite : finiteN m a) (ha : Sub a A.height) :
    ∃ ν, A.LeastSupport hf a ν := by
  obtain ⟨ν,⟨hν,hs⟩,hmin⟩ := V.minimal (A.seed_image_bound hf hfinite ha)
  exact ⟨ν,hν,hs,fun μ hμ hc =>
    hmin μ hμ ⟨A.bridge_height_ordinal.trans _ hν _ hμ,hc⟩⟩

theorem least_support_unique (hf : Good f) {a ν μ : V.{u}}
    (hν : A.LeastSupport hf a ν) (hμ : A.LeastSupport hf a μ) : ν = μ := by
  rcases (A.bridge_height_ordinal.member hν.1).compare (A.bridge_height_ordinal.member hμ.1)
    with h | h | h
  · exact False.elim (hμ.2.2 ν h hν.2.1)
  · exact h
  · exact False.elim (hν.2.2 μ h hμ.2.1)

noncomputable def finiteDomain (m : Nat) (ν : V.{u}) : V.{u} :=
  subset A.D (fun i => Sub (item A.D i) ν ∧ finiteN m (item A.D i))

theorem finiteDomain_mem (m : Nat) {ν x : V.{u}} (hν : ν ∈ᵥ A.D) :
    x ∈ᵥ A.finiteDomain m ν ↔ Sub x ν ∧ finiteN m x := by
  rw [finiteDomain, subset, mem_collect]
  constructor
  · rintro ⟨i,rfl⟩
    exact i.property
  · intro h
    obtain ⟨i,hi⟩ := A.small_subset hν h.1
    change item A.D i = x at hi
    exact ⟨⟨i,hi.symm ▸ h⟩,hi⟩

theorem finiteDomain_small (m : Nat) {ν : V.{u}} (hν : ν ∈ᵥ A.D) :
    A.finiteDomain m ν ∈ᵥ A.D := by
  obtain ⟨k,hk⟩ := A.bounded hν
  have hν' := (A.union _).mpr ⟨_,A.next k⟩
  have hν'' := (A.union _).mpr ⟨_,A.next (k+1)⟩
  refine mem_stage.mpr ⟨A.κ (k+1),hν'',fun x hx => ?_⟩
  exact mem_stage.mpr ⟨A.κ k,A.next k,fun y hy =>
    A.level_trans k _ hk _ ((A.finiteDomain_mem m hν).mp hx |>.1 _ hy)⟩

private theorem bd_finiteDomainSpec (m : Nat) {n : Nat}
    {D H ν : Env.{u} n → V.{u}} (hD : Var D) (hH : Var H) (hν : Var ν) :
    BD (fun v => Sub (D v) (H v) ∧
      ∀ x, x ∈ᵥ H v → (x ∈ᵥ D v ↔ Sub x (ν v) ∧ finiteN m x)) := by
  apply BD.and (bd_sub hD hH)
  apply BD.all hH
  apply BD.iff (BD.mem .new hD.old)
  exact (bd_sub .new hν.old).and (bd_finiteN m .new)

theorem finiteDomain_image (hf : Good f) (m : Nat) {ν : V.{u}} (hν : ν ∈ᵥ A.height) :
    J hf (A.finiteDomain m ν) = A.finiteDomain m (J hf ν) := by
  let E : Env 3 := push (A.finiteDomain m ν) (push A.D (push ν Fin.elim0))
  have p := bd_finiteDomainSpec m (D := fun v : Env 3 => v 0) (H := fun v => v 1)
    (ν := fun v => v 2) ⟨0,fun _ => rfl⟩ ⟨1,fun _ => rfl⟩ ⟨2,fun _ => rfl⟩
  have e := BD.move (elementary_J hf) (transitive hf) p E
  have hνD := A.bridge_height_ordinal.self_sub ν hν
  have hs : Sub (A.finiteDomain m ν) A.D ∧
      ∀ x, x ∈ᵥ A.D → (x ∈ᵥ A.finiteDomain m ν ↔ Sub x ν ∧ finiteN m x) :=
    ⟨subset_sub A.D _, fun _ _ => A.finiteDomain_mem m hνD⟩
  have he := e.mpr hs
  change Sub (J hf (A.finiteDomain m ν)) (J hf A.D) ∧
    (∀ x, x ∈ᵥ J hf A.D → (x ∈ᵥ J hf (A.finiteDomain m ν) ↔
      Sub x (J hf ν) ∧ finiteN m x)) at he
  rw [A.J_height hf] at he
  have hJν : J hf ν ∈ᵥ A.D := by
    rw [← A.J_height hf]
    exact ((elementary_J hf).mem (transitive hf) _ _).mpr hνD
  apply V.ext
  intro x
  constructor
  · intro hx
    exact (A.finiteDomain_mem m hJν).mpr ((he.2 x (he.1 x hx)).mp hx)
  · intro hx
    exact (he.2 x (subset_sub A.D _ x hx)).mpr ((A.finiteDomain_mem m hJν).mp hx)

/-- A test in the actual [ν_a]^m seed domain is a test in the bounded
system. The subset and rank obligations are proved using the actual
domain; the image-domain condition holds by transfer. -/
theorem finite_support_test (hf : Good f) {a ν S : V.{u}} {m : Nat}
    (hfinite : finiteN m a) (ha : Sub a A.height) (hν : A.LeastSupport hf a ν)
    (hS : Sub S (A.finiteDomain m ν)) :
    a ∈ᵥ J hf (A.finiteDomain m ν) ∧
      (op a S ∈ᵥ derived A.height (J hf) ↔ a ∈ᵥ J hf S) := by
  have hνD := A.bridge_height_ordinal.self_sub ν hν.1
  have hJν : J hf ν ∈ᵥ A.D := by
    rw [← A.J_height hf]
    exact ((elementary_J hf).mem (transitive hf) _ _).mpr hνD
  refine ⟨?_ ,?_⟩
  · rw [A.finiteDomain_image hf m hν.1]
    exact (A.finiteDomain_mem m hJν).mpr ⟨hν.2.1,hfinite⟩
  · constructor
    · intro h
      obtain ⟨b,T,_,_,hh,he⟩ := mem_derived.mp h
      obtain ⟨rfl,rfl⟩ := op_inj he
      exact hh
    · intro h
      exact mem_derived.mpr ⟨a,S,A.finite_seed_small hfinite ha,
        A.small_subset (A.finiteDomain_small m hνD) hS,h,rfl⟩

end Ladder
end Mitchell

#print axioms Mitchell.Ladder.least_support_exists
#print axioms Mitchell.Ladder.finiteDomain_image
#print axioms Mitchell.Ladder.finite_support_test
