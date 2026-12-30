import Mitchell.StageTransfer

/-! # Elementary embeddings are continuous at increasing ω-suprema -/
namespace Mitchell
open V
universe u

namespace V

noncomputable def zero : V.{u} := collect (fun i : PEmpty.{u+1} => nomatch i)

def Empty (z : V) := ∀ x, x ∈ᵥ z → x ∈ᵥ x

theorem empty_zero : Empty zero.{u} := by
  intro x hx
  obtain ⟨i,_⟩ := mem_collect.mp hx
  exact nomatch i

theorem empty_eq {z : V} (h : Empty z) : z = zero :=
  V.ext fun x => ⟨fun e => False.elim (V.irr x (h _ e)),
    fun e => False.elim (V.irr x (empty_zero _ e))⟩

noncomputable def numeral : Nat → V.{u}
  | 0 => zero
  | n+1 => V.succ (numeral n)

noncomputable def omegaSet : V.{u} :=
  collect (fun i : ULift.{u} Nat => numeral i.down)

theorem omega_mem {z : V} : z ∈ᵥ omegaSet ↔ ∃ i, numeral i = z := by
  rw [omegaSet,mem_collect]
  exact ⟨fun ⟨i,h⟩ => ⟨_,h⟩, fun ⟨i,h⟩ => ⟨⟨i⟩,h⟩⟩

theorem numeral_member (n) {z : V} (hz : z ∈ᵥ numeral n) : z ∈ᵥ omegaSet := by
  induction n with
  | zero => exact False.elim (V.irr _ (empty_zero _ hz))
  | succ n ih =>
    exact (mem_succ.mp hz).elim ih (fun e => omega_mem.mpr ⟨n, e.symm⟩)

theorem omega_trans : Trans omegaSet.{u} := by
  intro x hx y hy
  obtain ⟨n,rfl⟩ := omega_mem.mp hx
  exact numeral_member n hy

theorem numeral_inj : Function.Injective numeral.{u} := by
  have h (m n : Nat) (he : m < n) : numeral.{u} m ∈ᵥ numeral n := by
    induction he with
    | refl => exact mem_succ.mpr (.inr rfl)
    | step _ ih => exact mem_succ.mpr (.inl ih)
  intro i k e
  rcases Nat.lt_trichotomy i k with l|l|l
  · have t := h i k l
    rw [e] at t
    exact False.elim (V.irr _ t)
  · exact l
  · have t := h k i l
    rw [e] at t
    exact False.elim (V.irr _ t)

/-- A set-coded graph indexed by the finite ordinals. -/
noncomputable def seq (F : Nat → V.{u}) :=
  collect (fun i : ULift.{u} Nat => op (numeral i.down) (F i.down))

theorem seq_at (F : Nat → V.{u}) (i) : op (numeral i) (F i) ∈ᵥ seq F :=
  mem_collect.mpr ⟨⟨i⟩, rfl⟩

theorem seq_unique (F : Nat → V.{u}) (i) {y} (h : op (numeral i) y ∈ᵥ seq F) :
    F i = y := by
  obtain ⟨k,hk⟩ := mem_collect.mp h
  obtain ⟨e₁,e₂⟩ := op_inj hk
  rw [← numeral_inj e₁]
  exact e₂

noncomputable def sup (F : Nat → V.{u}) :=
  collect (fun i : Σ k : ULift.{u} Nat, idx (F k.down) => item _ i.2)

theorem mem_sup {F : Nat → V.{u}} {z} : z ∈ᵥ sup F ↔ ∃ i, z ∈ᵥ F i := by
  rw [sup, mem_collect]
  constructor
  · rintro ⟨⟨k,i⟩,rfl⟩
    exact ⟨_, item_mem (F k.down) i⟩
  · rintro ⟨k,i,rfl⟩
    exact ⟨⟨⟨k⟩,i⟩, rfl⟩

end V

theorem bd_empty {n} {x : Env.{u} n → V.{u}} (hx : Var x) :
    BD (fun v => V.Empty (x v)) := by
  unfold V.Empty
  apply BD.all hx
  exact BD.mem .new .new

theorem bd_succ : Binary.{u} (fun a b => V.succ a = b) := by
  intro n a b ha hb
  have h : BD (fun v => V.Sub (a v) (b v) ∧ a v ∈ᵥ b v ∧
      ∀ z, z ∈ᵥ b v → z ∈ᵥ a v ∨ z = a v) := by
    apply BD.and (bd_sub ha hb)
    apply BD.and (BD.mem ha hb)
    apply BD.all hb
    exact (BD.mem .new ha.old).or (BD.eq .new ha.old)
  apply h.congr
  intro v
  constructor
  · rintro ⟨hs,he,hz⟩
    exact V.ext (fun x => mem_succ.trans
      ⟨fun e => e.elim (hs x) (fun h' => h'.symm ▸ he), hz x⟩)
  · intro e
    rw [← e]
    exact ⟨fun _ h' => mem_succ.mpr (.inl h'), mem_succ.mpr (.inr rfl), fun _ => mem_succ.mp⟩

def ZeroOrSucc (B : V) : Prop :=
  ∀ x, x ∈ᵥ B → V.Empty x ∨ ∃ y, y ∈ᵥ x ∧ V.succ y = x

theorem bd_zeroOrSucc {n} {x : Env.{u} n → V.{u}} (hx : Var x) :
    BD (fun v => ZeroOrSucc (x v)) := by
  unfold ZeroOrSucc
  apply BD.all hx
  apply BD.or (bd_empty .new)
  apply BD.some Var.new
  exact bd_succ .new Var.new.old

def Spans (B G S : V) := ∀ z, z ∈ᵥ S →
  ∃ i, i ∈ᵥ B ∧ ∃ a, a ∈ᵥ S ∧ op i a ∈ᵥ G ∧ z ∈ᵥ a

theorem bd_spans : Ternary.{u} Spans := by
  intro _ _ _ _ hb hg hs
  unfold Spans
  apply BD.all hs
  apply BD.some hb.old
  apply BD.some hs.old.old
  exact (bd_edge Var.new.old .new hg.old.old.old).and (BD.mem Var.new.old.old .new)

theorem bd_function : Ternary.{u} (fun i a G => ∀ b, b ∈ᵥ G →
    ∀ w, w ∈ᵥ b → ∀ y, y ∈ᵥ w → op i y = b → y = a) := by
  intro _ _ _ _ hi ha hg
  apply BD.all hg
  apply BD.all Var.new
  apply BD.all Var.new
  exact (bd_op hi.old.old.old .new Var.new.old.old).imp (BD.eq .new ha.old.old.old)

namespace IsElementary
variable {j : V.{u} → V.{u}} {M : V.{u} → Prop} (hj : IsElementary j M) (hm : ClassTrans M)
include hj hm

theorem zero : j V.zero = V.zero := V.empty_eq
  ((Binary.move hj hm (R := fun a _ => V.Empty a) (fun ha _ => bd_empty ha) V.zero V.zero).mpr
    empty_zero)

theorem succ (x) : j (V.succ x) = V.succ (j x) := ((bd_succ.move hj hm x _).mpr rfl).symm

theorem numeral_eq (i : Nat) : j (numeral i) = numeral i := by
  induction i with
  | zero => exact hj.zero hm
  | succ i ih => rw [numeral,hj.succ hm,ih]

theorem omega : j omegaSet = omegaSet := by
  have h : ZeroOrSucc omegaSet.{u} := by
    intro x hx
    obtain ⟨n,rfl⟩ := omega_mem.mp hx
    cases n with
    | zero => exact .inl empty_zero
    | succ n => exact .inr ⟨numeral n, mem_succ.mpr (.inr rfl), rfl⟩
  have h' := (Binary.move hj hm (R := fun x _ => ZeroOrSucc x)
    (fun hx _ => bd_zeroOrSucc hx) omegaSet omegaSet).mpr h
  have ht := (Binary.move hj hm (R := fun x _ => V.Trans x)
    (fun hx _ => bd_trans hx) omegaSet omegaSet).mpr omega_trans
  apply V.ext
  intro z
  constructor
  · intro hz
    induction z using V.wf.induction with
    | h z ih =>
      rcases h' _ hz with e|⟨y,hy,e⟩
      · exact omega_mem.mpr ⟨0, (empty_eq e).symm⟩
      · obtain ⟨n,rfl⟩ := omega_mem.mp (ih y hy (ht _ hz _ hy))
        exact omega_mem.mpr ⟨n+1,e⟩
  · intro hz
    obtain ⟨n,rfl⟩ := omega_mem.mp hz
    rw [← hj.numeral_eq hm n]
    exact (hj.mem hm _ _).mpr (omega_mem.mpr ⟨n,rfl⟩)

theorem seq_eq (F : Nat → V.{u}) (i) {a} (h : V.op (numeral i) a ∈ᵥ j (seq F)) :
    a = j (F i) := by
  have he := bd_function.move hj hm (numeral i) (F i) (seq F)
  rw [hj.numeral_eq hm] at he
  exact he.mpr (fun _ hb _ _ _ _ eq => (seq_unique F i (eq.symm ▸ hb)).symm)
    _ h (duo (numeral i) a) (mem_duo.mpr (.inr rfl)) a (mem_duo.mpr (.inr rfl)) rfl

/-- A shift of an increasing ω-sequence fixes its union. -/
theorem fixes_sup (F : Nat → V.{u}) (hstep : ∀ n, F n ∈ᵥ F (n+1))
    (ht : ∀ n, V.Trans (F n)) (hs : ∀ n, j (F n) = F (n+1)) : j (V.sup F) = V.sup F := by
  have h : Spans omegaSet (seq F) (V.sup F) := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_sup.mp hz
    exact ⟨numeral i, omega_mem.mpr ⟨i,rfl⟩, F i, mem_sup.mpr ⟨_, hstep i⟩, seq_at F i, hi⟩
  have h' := (bd_spans.move hj hm _ _ _).mpr h
  rw [hj.omega hm] at h'
  apply V.ext
  intro z
  constructor
  · intro hz
    obtain ⟨_,hi,a,_,e,he⟩ := h' _ hz
    obtain ⟨i,rfl⟩ := omega_mem.mp hi
    rw [hj.seq_eq hm F i e, hs] at he
    exact mem_sup.mpr ⟨_,he⟩
  · intro hz
    obtain ⟨i,hi⟩ := mem_sup.mp hz
    have hsub : V.Sub (F i) (V.sup F) := fun _ e => mem_sup.mpr ⟨i,e⟩
    have e := (bd_sub.move hj hm _ _).mpr hsub
    rw [hs] at e
    exact e z (ht (i+1) _ (hstep i) _ hi)

end IsElementary
end Mitchell
