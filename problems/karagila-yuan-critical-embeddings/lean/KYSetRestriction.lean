import KYFactorZFSetBridge

/-! Relativization to the members of a designated set. This is the
elementarity step needed to restrict the class diagonal ultrapower
embedding to the rank object V_(κ+1); its target is all members of the
image rank object, not merely the pointwise image of the domain. -/

namespace KaragilaYuan.InternalLos

universe u v
def swap01 {n : Nat} : Fin (n+2) → Fin (n+2) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))

theorem extend_swap01 {A : Type u} (a b : A) (ρ : Fin n → A) :
    (fun i : Fin (n+2) => extend a (extend b ρ) (swap01 i)) =
      extend b (extend a ρ) := by
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i

/-- The extra free variable at position zero is the set to which
every quantifier is relativized. -/
def Formula.restrictTo : Formula n → Formula (n+1)
  | .eq i j => .eq i.succ j.succ
  | .mem i j => .mem i.succ j.succ
  | .not φ => .not φ.restrictTo
  | .and φ ψ => .and φ.restrictTo ψ.restrictTo
  | .ex φ => .ex (.and (.mem 0 1) (φ.restrictTo.rename swap01))

def RelMembers {A : Type u} (R : A → A → Prop) (d : A)
    (x y : {a // R a d}) : Prop := R x.1 y.1

theorem realize_restrictTo {A : Type u} (R : A → A → Prop) (d : A)
    {n} (φ : Formula n) (ρ : Fin n → {a // R a d}) :
    realize R φ.restrictTo (extend d (fun i => (ρ i).1)) ↔
      realize (RelMembers R d) φ ρ := by
  induction φ with
  | eq i j => exact ⟨Subtype.ext, congrArg Subtype.val⟩
  | mem i j => rfl
  | not φ ih => exact not_congr (ih ρ)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ ρ) (ihψ ρ)
  | ex φ ih =>
    simp only [Formula.restrictTo, realize, realize_rename, extend_swap01]
    constructor
    · rintro ⟨a,ha,hφ⟩
      refine ⟨⟨a,ha⟩,(ih (extend ⟨a,ha⟩ ρ)).1 ?_⟩
      simpa only [map_extend] using hφ
    · rintro ⟨⟨a,ha⟩,hφ⟩
      refine ⟨a,ha,?_⟩
      have he := (ih (extend ⟨a,ha⟩ ρ)).2 hφ
      simpa only [map_extend] using he

variable {A : Type u} {B : Type v} {R : A → A → Prop} {S : B → B → Prop}

def restrictedEmbedding (e : A → B)
    (elem : ∀ {n} (φ : Formula n) (ρ : Fin n → A),
      realize S φ (fun i => e (ρ i)) ↔ realize R φ ρ)
    (d : A) (x : {a // R a d}) : {b // S b (e d)} :=
  ⟨e x.1, (elem (.mem (0 : Fin 2) 1) (vec2 x.1 d)).2 x.2⟩

theorem restrictedEmbedding_elementary (e : A → B)
    (elem : ∀ {n} (φ : Formula n) (ρ : Fin n → A),
      realize S φ (fun i => e (ρ i)) ↔ realize R φ ρ)
    (d : A) {n} (φ : Formula n) (ρ : Fin n → {a // R a d}) :
    realize (RelMembers S (e d)) φ (fun i => restrictedEmbedding e elem d (ρ i)) ↔
      realize (RelMembers R d) φ ρ := by
  rw [← realize_restrictTo, ← realize_restrictTo]
  have h := elem φ.restrictTo (extend d (fun i => (ρ i).1))
  rw [map_extend] at h
  exact h

/-- If the class target has actual transitive ZF-set membership, the
target of the set restriction is the actual set of members of e(d).
It is transitive whenever e(d) is transitive. -/
theorem restrictedEmbedding_actualSet {A : Type u} {R : A → A → Prop}
    {T : Set ZFSet.{v}}
    (transT : ∀ {a b : ZFSet.{v}}, b ∈ T → a ∈ b → a ∈ T)
    (e : A → T)
    (elem : ∀ {n} (φ : Formula n) (ρ : Fin n → A),
      realize (fun a b : T => a.val ∈ b.val) φ (fun i => e (ρ i)) ↔ realize R φ ρ)
    (d : A) :
    ∃ r : {a // R a d} → {b : ZFSet.{v} // b ∈ (e d).val},
      (∀ x, (r x).val = (e x.val).val) ∧
      ∀ {n} (φ : Formula n) (ρ : Fin n → {a // R a d}),
        realize (fun a b => a.val ∈ b.val) φ (fun i => r (ρ i)) ↔
          realize (RelMembers R d) φ ρ := by
  let S := fun a b : T => a.val ∈ b.val
  let A' := {x : T // S x (e d)}
  let B' := {x : ZFSet.{v} // x ∈ (e d).val}
  let forget : A' → B' := fun x => ⟨x.val.val,x.2⟩
  have bij : Function.Bijective forget := by
    constructor
    · intro a b h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : B' => z.val) h))
    · rintro ⟨b,hb⟩
      exact ⟨⟨⟨b,transT (e d).2 hb⟩,hb⟩,rfl⟩
  let er := restrictedEmbedding e elem d
  refine ⟨forget ∘ er, (fun _ => rfl), ?_⟩
  intro n φ ρ
  exact (realize_of_bijective_mem_map forget bij
    (fun _ _ => Iff.rfl) φ (fun i => er (ρ i))).trans
      (restrictedEmbedding_elementary e elem d φ ρ)

#print axioms realize_restrictTo
#print axioms restrictedEmbedding_elementary
#print axioms restrictedEmbedding_actualSet

end KaragilaYuan.InternalLos
