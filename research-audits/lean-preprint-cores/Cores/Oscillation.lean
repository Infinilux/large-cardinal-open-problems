import Cores.Tukey

/-!
# Oscillation on every point of a null set

Use the actual space of infinite bit strings. For an open U, the least
length at least n whose cylinder stays in U is locally constant. One
open approximation of the entire null set per length suffices: on a
cylinder of length k, an absolute error of 2^(-n-k-4) gives the desired
relative error. No Borel or closedness assumption on the null set is used.
-/

namespace RandomPart
namespace Coin
open Classical

abbrev X := Nat → Bool

def Cylinder (k : Nat) (x : X) : Event X := fun y => ∀ i, i < k → x i = y i

variable {x y z : X} {k l n : Nat} {A B H : Event X}
theorem refl (k : Nat) (x : X) : Cylinder k x x := fun _ _ => rfl
theorem symm (h : Cylinder k x y) : Cylinder k y x := fun i hi => (h i hi).symm
theorem trans (a : Cylinder k x y) (b : Cylinder k y z) :
    Cylinder k x z := fun i hi => (a i hi).trans (b i hi)
theorem restrict (a : Cylinder k x y) (b : l ≤ k) :
    Cylinder l x y := fun i hi => a i (Nat.lt_of_lt_of_le hi b)

def Open (A : Event X) := ∀ x, A x → ∃ k, ∀ y, Cylinder k x y → A y
def Null (μ : Probability X) (A : Event X) := μ.ae fun x => ¬ A x
abbrev NullSet (μ : Probability X) := {A : Event X // Null μ A}
abbrev Borel (μ : Probability X) := {A : Event X // μ.borel A}
def Included {μ : Probability X} (N M : NullSet μ) := ∀ x, N.val x → M.val x

/-- The error of the characteristic function relative to the indicated side. -/
def Error (A : Event X) (b : Bool) (k : Nat) (x : X) : Event X :=
  fun y => Cylinder k x y ∧ ¬(A y ↔ b = true)

def Osc (μ : Probability X) (A : Event X) (x : X) :=
  ∀ b n, ∃ k, n ≤ k ∧ μ.small (n+k) 1 (Error A b k x)

structure Regular (μ : Probability X) : Prop where
  measurable : ∀ A, Open A → μ.borel A
  cover : ∀ H, Null μ H → ∀ m, ∃ U, Open U ∧ (∀ x, H x → U x) ∧ μ.small m 1 U

def Fits (n : Nat) (U : Event X) (x : X) (k : Nat) :=
  n ≤ k ∧ ∀ y, Cylinder k x y → U y

theorem first_fits (o : Open A) (h : A x) (n : Nat) :
    ∃ k, First (Fits n A x) k := by
  obtain ⟨l,hl⟩ := o x h
  exact first_exists ⟨max n l, Nat.le_max_left ..,
    fun _ hy => hl _ (restrict hy (Nat.le_max_right ..))⟩

theorem same_length (h : First (Fits n A x) k) (e : Cylinder k x y) :
    First (Fits n A y) k := by
  refine ⟨⟨h.1.1,fun z g => h.1.2 z (trans e g)⟩,?_⟩
  intro i hi g
  exact h.2 i hi ⟨g.1,fun z r => g.2 z (trans (symm (restrict e (Nat.le_of_lt hi))) r)⟩

structure Cover (H : Event X) where
  u : Event X
  op : Open u
  contains : ∀ x, H x → u x

variable {μ : Probability X}
def layerSet (n : Nat) (A : Event X) (V : Nat → Event X) : Event X :=
  fun x => ∃ k, First (Fits n A x) k ∧ V k x


theorem layer_open {V : Nat → Event X} (o : ∀ i, Open (V i)) :
    Open (layerSet n A V) := by
  rintro x ⟨k,hk,h⟩
  obtain ⟨l,hl⟩ := o k x h
  exact ⟨max k l,fun y hy => ⟨k,same_length hk (restrict hy (Nat.le_max_left ..)),
    hl y (restrict hy (Nat.le_max_right ..))⟩⟩

noncomputable def step (R : Regular μ) (H0 : Null μ H) (n : Nat)
    (U : Cover H) : Cover H :=
  let V := fun k => (R.cover H H0 (n+k)).choose
  ⟨layerSet n U.u V,layer_open (fun k => (R.cover H H0 (n+k)).choose_spec.1),
   fun x hx => let p := first_fits U.op (U.contains x hx) n
               ⟨p.choose,p.choose_spec,(R.cover H H0 _).choose_spec.2.1 x hx⟩⟩

theorem step_sub (R : Regular μ) (H0 : Null μ H) (n : Nat) (U : Cover H)
    (x) (h : (step R H0 n U).u x) : U.u x := by
  obtain ⟨k,e,_⟩ := h
  exact e.1.2 x (refl k x)

theorem step_small (R : Regular μ) (H0 : Null μ H) (n : Nat) (U : Cover H)
    (h : First (Fits n U.u x) k) :
    μ.small (n+k) 1 (fun y => Cylinder k x y ∧ (step R H0 n U).u y) := by
  refine μ.mono _ _ _ _ _ (R.cover H H0 (n+k)).choose_spec.2.2 (Nat.le_refl _) ?_
  rintro y ⟨g,l,hl,hy⟩
  have eq := first_unique (same_length h g) hl
  subst l
  exact hy

noncomputable def covers (R : Regular μ) (H0 : Null μ H) : Nat → Cover H
  | 0 => ⟨fun _ => True, fun _ _ => ⟨0,fun _ _ => trivial⟩,fun _ _ => trivial⟩
  | n+1 => step R H0 n (covers R H0 n)

theorem nested (R : Regular μ) (H0 : Null μ H) {i j : Nat} (h : i ≤ j)
    (x : X) : (covers R H0 j).u x → (covers R H0 i).u x := by
  induction h with
  | refl => exact id
  | @step j _ ih =>
    rw [covers]
    exact fun h => ih (step_sub R H0 j _ x h)

noncomputable def striped (R : Regular μ) (H0 : Null μ H) : Event X :=
  fun x => ∃ n, n % 2 = 0 ∧ (covers R H0 n).u x ∧ ¬ (covers R H0 (n+1)).u x

theorem striped_borel (R : Regular μ) (H0 : Null μ H) : μ.borel (striped R H0) :=
  μ.count _ (fun n => μ.inter _ _ (μ.all _) (μ.inter _ _
    (R.measurable _ (covers R H0 n).op) (μ.neg _ (R.measurable _ (covers R H0 (n+1)).op))))

theorem parity (R : Regular μ) (H0 : Null μ H) (n : Nat)
    (h : (covers R H0 n).u x) (g : ¬ (covers R H0 (n+1)).u x) :
    striped R H0 x ↔ n % 2 = 0 := by
  refine ⟨?_,fun e => ⟨n,e,h,g⟩⟩
  rintro ⟨i,hi,p,q⟩
  rcases Nat.lt_trichotomy i n with lt|eq|gt
  · exact False.elim (q (nested R H0 lt x h))
  · exact eq ▸ hi
  · exact False.elim (g (nested R H0 gt x p))

theorem precision {a b : Nat} (e : a ≤ b) (h : μ.small b 1 A) :
    μ.small a 1 A := by
  induction e with
  | refl => exact h
  | @step n _ ih => exact ih (μ.halve n A h)

theorem oscillates (R : Regular μ) (H0 : Null μ H) (h : H x) :
    Osc μ (striped R H0) x := by
  intro b n
  have chooseParity : ∃ m : Nat, n ≤ m ∧ (m % 2 = 0 ↔ b = true) := by
    cases b
    · exact ⟨2*n+1, by omega, by simp⟩
    · exact ⟨2*n,by omega,by simp⟩
  obtain ⟨m,hn,par⟩ := chooseParity
  obtain ⟨k,hk⟩ := first_fits (covers R H0 m).op ((covers R H0 m).contains x h) m
  refine ⟨k,Nat.le_trans hn hk.1.1,precision (Nat.add_le_add_right hn k) ?_⟩
  apply μ.mono _ _ _ _ _ (step_small R H0 m _ hk) (Nat.le_refl _)
  rintro y ⟨hy,f⟩
  refine ⟨hy,?_⟩
  apply Classical.byContradiction
  intro no
  apply f
  exact (parity R H0 m (hk.1.2 y hy) (by rw [covers]; exact no)).trans par

theorem oscillation (R : Regular μ) (H0 : Null μ H) :
    ∃ c : Borel μ, ∀ x, H x → Osc μ c.val x :=
  ⟨⟨striped R H0,striped_borel R H0⟩,fun _ => oscillates R H0⟩

end Coin
end RandomPart
