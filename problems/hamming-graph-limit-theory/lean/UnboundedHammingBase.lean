import FixedDimensionLimit

/-!
# General finitary Hamming products

The underlying direction reservoir is reused from the fixed-alphabet
development, but each direction now has an independent alphabet.
Vertices store a finite support of nonzero (some) symbols.
-/
namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u v w u' v' w'

structure VariableFrame where
  dirs : Frame.{u,v}
  alphabet : dirs.D → Type w

structure VarVertex (F : VariableFrame.{u,v,w}) where
  comp : F.dirs.C
  coord : ∀ i : F.dirs.D, Option (F.alphabet i)
  support : Finset F.dirs.D
  mem_support : ∀ i, i∈support ↔ coord i≠none
  valid : ∀ i∈support, i∈F.dirs.allowed comp

variable {F : VariableFrame.{u,v,w}} {G : VariableFrame.{u',v',w'}}

@[ext] theorem VarVertex.ext' {x y : VarVertex F} (hc : x.comp=y.comp) (ha : x.coord=y.coord) :
    x=y := by
  have hs : x.support=y.support := by
    ext i
    rw [x.mem_support,y.mem_support,ha]
  cases x; cases y; cases hc; cases ha; cases hs; rfl

def varUnequal (x y : VarVertex F) : Finset F.dirs.D :=
  (x.support∪y.support).filter fun i => x.coord i≠y.coord i

@[simp] theorem mem_varUnequal {x y : VarVertex F} {i : F.dirs.D} :
    i∈varUnequal x y ↔ x.coord i≠y.coord i := by
  rw [varUnequal,Finset.mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  by_contra hn
  rw [Finset.mem_union,not_or] at hn
  exact h ((not_not.mp (fun h' => hn.1 ((x.mem_support i).mpr h'))).trans
    (not_not.mp (fun h' => hn.2 ((y.mem_support i).mpr h'))).symm)

theorem varUnequal_triangle_subset (x y z : VarVertex F) :
    varUnequal x z⊆varUnequal x y∪varUnequal y z := by
  intro d hd
  rw [Finset.mem_union,mem_varUnequal,mem_varUnequal]
  by_contra! h
  exact (mem_varUnequal.mp hd) (h.1.trans h.2)

def varDist (x y : VarVertex F) : ℕ := (varUnequal x y).card

def varClose (r : ℕ) (x y : VarVertex F) : Prop := x.comp=y.comp ∧ varDist x y≤r

theorem varDist_comm (x y : VarVertex F) : varDist x y=varDist y x := by
  unfold varDist
  congr 1
  ext i
  simp [ne_comm]

theorem varDist_zero (x y : VarVertex F) : varDist x y=0 ↔ x.coord=y.coord := by
  constructor
  · intro h
    funext i
    by_contra hn
    have hm := mem_varUnequal.mpr hn
    rw [show varUnequal x y=∅ from Finset.card_eq_zero.mp h] at hm
    exact Finset.notMem_empty i hm
  · intro h
    apply Finset.card_eq_zero.mpr
    ext i
    simp [h]

theorem varDist_self (x : VarVertex F) : varDist x x=0 := (varDist_zero x x).mpr rfl

theorem varDist_triangle (x y z : VarVertex F) : varDist x z ≤ varDist x y+varDist y z :=
  (Finset.card_le_card (varUnequal_triangle_subset x y z)).trans (Finset.card_union_le _ _)

theorem varClose_symm {r : ℕ} {x y : VarVertex F} (h : varClose r x y) : varClose r y x :=
  ⟨h.1.symm,(varDist_comm y x).trans_le h.2⟩

theorem varClose_comm {r : ℕ} {x y : VarVertex F} : varClose r x y ↔ varClose r y x :=
  ⟨varClose_symm,varClose_symm⟩

theorem varClose_refl (r : ℕ) (x : VarVertex F) : varClose r x x :=
  ⟨rfl,by simp [varDist_self]⟩

theorem varClose_mono {r s : ℕ} {x y : VarVertex F} (h : varClose r x y) (hrs : r≤s) :
    varClose s x y := ⟨h.1,h.2.trans hrs⟩

theorem varClose_triangle {r s : ℕ} {x y z : VarVertex F}
    (hx : varClose r x y) (hy : varClose s y z) : varClose (r+s) x z :=
  ⟨hx.1.trans hy.1,(varDist_triangle x y z).trans (Nat.add_le_add hx.2 hy.2)⟩

theorem varClose_zero (x y : VarVertex F) : varClose 0 x y ↔ x=y := by
  exact ⟨fun h => VarVertex.ext' h.1 ((varDist_zero _ _).mp (Nat.eq_zero_of_le_zero h.2)),
    fun h => h.symm ▸ varClose_refl _ y⟩

def varHamming (F : VariableFrame.{u,v,w}) : SimpleGraph (VarVertex F) where
  Adj x y := x.comp=y.comp ∧ varDist x y=1
  symm := ⟨fun x y h => ⟨h.1.symm,(varDist_comm y x).trans h.2⟩⟩
  loopless := ⟨fun x h => by have h' := h.2; rw [varDist_self] at h'; contradiction⟩

theorem varAdj_close (x y : VarVertex F) :
    (varHamming F).Adj x y ↔ varClose 1 x y ∧ ¬varClose 0 x y := by
  constructor
  · intro h
    exact ⟨⟨h.1,h.2.le⟩,fun hh => by have h₁:=h.2; have h₂:=hh.2; omega⟩
  · rintro ⟨h,hn⟩
    exact ⟨h.1,by have h₁:=h.2; have h₂ : ¬varDist x y≤0 := fun hh => hn ⟨h.1,hh⟩; omega⟩

theorem var_diff_allowed {x y : VarVertex F} (hc : x.comp=y.comp) {i : F.dirs.D}
    (hi : i∈varUnequal x y) : i∈F.dirs.allowed x.comp := by
  have h := (Finset.mem_filter.mp hi).1
  rcases Finset.mem_union.mp h with h|h
  · exact x.valid i h
  · exact hc.symm ▸ y.valid i h

/-- Build a vertex from coordinates known to vanish outside a finite
set of admissible directions. -/
def varOnFinset (c : F.dirs.C) (S : Finset F.dirs.D)
    (f : ∀ i, Option (F.alphabet i))
    (hs : ∀ i, f i≠none → i∈S)
    (hc : ∀ i∈S, i∈F.dirs.allowed c) : VarVertex F :=
  ⟨c,f,S.filter (fun i => f i≠none),
    fun i => ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨hs i h,h⟩⟩,
    fun i hi => hc i (Finset.mem_filter.mp hi).1⟩

def varZero (F : VariableFrame.{u,v,w}) (c : F.dirs.C) : VarVertex F :=
  ⟨c,fun _ => none,∅,by simp,by simp⟩

/-- Enough distinct values in each coordinate, including the zero value. -/
def EnoughValues (F : VariableFrame.{u,v,w}) (N : ℕ) : Prop :=
  ∀ i, ∀ S : Finset (Option (F.alphabet i)), S.card<N → ∃ z, z∉S

theorem EnoughValues.mono {N M : ℕ} (h : EnoughValues F N) (hm : M≤N) : EnoughValues F M :=
  fun i S hs => h i S (hs.trans_le hm)

theorem enoughValues_of_infinite (h : ∀ i, Infinite (F.alphabet i)) (N : ℕ) :
    EnoughValues F N := by
  intro i S _
  have : Infinite (F.alphabet i) := h i
  exact Infinite.exists_notMem_finset S

/-- Direction patches from the fixed alphabet development only use the
component labels of their anchors. Zero-vector anchors therefore
supply the same already checked finite partial bijections here. -/
def dirAnchor (x : VarVertex F) : Vertex ℤ F.dirs := ⟨x.comp,0,by simp⟩

abbrev VarPatch (x : VarVertex F) (y : VarVertex G) := Patch (dirAnchor x) (dirAnchor y)

namespace VarPatch
variable {x : VarVertex F} {y : VarVertex G} (P : VarPatch x y)

/-- Only the component labels matter to a direction patch. -/
def reanchor {a : VarVertex F} {b : VarVertex G} (ha : a.comp=x.comp) (hb : b.comp=y.comp) :
    VarPatch a b where
  left := P.left
  right := P.right
  toFun := P.toFun
  invFun := P.invFun
  left_allowed := fun d hd => by
    change d ∈ F.dirs.allowed a.comp
    exact ha.symm ▸ P.left_allowed d hd
  right_allowed := fun d hd => by
    change d ∈ G.dirs.allowed b.comp
    exact hb.symm ▸ P.right_allowed d hd
  left_inv := P.left_inv
  right_inv := P.right_inv

/-- Finite subset cardinalities are preserved by the patch's
partial bijection, for any two matched subdomains. -/
theorem matched_card {U : Finset F.dirs.D} {V : Finset G.dirs.D}
    (hU : U⊆P.left) (hV : V⊆P.right)
    (h : ∀ d∈P.left,d∈U ↔ P.toFun d∈V) : U.card=V.card := by
  have hf (d : F.dirs.D) (hd : d∈U) : P.toFun d∈V := (h d (hU hd)).mp hd
  have hg (e : G.dirs.D) (he : e∈V) : P.invFun e∈U := by
    apply (h _ (P.right_inv _ (hV he)).1).mpr
    rw [(P.right_inv _ (hV he)).2]
    exact he
  let E : ↑U ≃ ↑V :=
    ⟨fun d => ⟨P.toFun d.1,hf _ d.2⟩,fun e => ⟨P.invFun e.1,hg _ e.2⟩,
      fun d => Subtype.ext (P.left_inv _ (hU d.2)).2,
      fun e => Subtype.ext (P.right_inv _ (hV e.2)).2⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr E

end VarPatch

/-- Far vertices can be made in any component with sufficiently many
directions: allocate r+1 distinct differing coordinates to each old
point. Two possible symbols in each direction suffice. -/
theorem var_exists_far [Nonempty G.dirs.C] {n r N : ℕ} (b : Fin n→VarVertex G)
    (hG : Enough G.dirs N) (hV : EnoughValues G 2) (hcap : n*(r+1)≤N) :
    ∃ y : VarVertex G, ∀ j, ¬varClose r (b j) y := by
  obtain ⟨c⟩ := ‹Nonempty G.dirs.C›
  obtain ⟨S,hS,hSa⟩ := enough_finset hG hcap c
  let E : (Fin n×Fin (r+1)) ≃ ↑S :=
    Fintype.equivOfCardEq (by simp [hS])
  have hv (i : G.dirs.D) (j : Fin n) : ∃ v : Option (G.alphabet i), v≠(b j).coord i := by
    obtain ⟨v,hv⟩ := hV i {(b j).coord i} (by simp)
    exact ⟨v,by simpa using hv⟩
  choose value hvalue using hv
  let f (i : G.dirs.D) : Option (G.alphabet i) :=
    if hi : i∈S then value i (E.symm ⟨i,hi⟩).1 else none
  let y : VarVertex G := varOnFinset c S f (fun i hi => by by_contra hn; exact hi (by simp [f,hn])) hSa
  refine ⟨y,fun j h => ?_⟩
  have hd (l : Fin (r+1)) : (E (j,l)).1∈varUnequal (b j) y := by
    rw [mem_varUnequal]
    let i := E (j,l)
    change (b j).coord i.1≠f i.1
    have he : E.symm i=(j,l) := E.symm_apply_apply _
    change (b j).coord i.1 ≠ (if hi : i.1∈S then value i.1 (E.symm ⟨i.1,hi⟩).1 else none)
    rw [dite_eq_left i.2]
    change (b j).coord i.1≠value i.1 (E.symm i).1
    rw [he]
    exact Ne.symm (hvalue i.1 j)
  let g : Fin (r+1)→↑(varUnequal (b j) y) := fun l => ⟨(E (j,l)).1,hd l⟩
  have hinj : Injective g := by
    intro l m h
    have he : (E (j,l)).1=(E (j,m)).1 := congrArg (fun i : ↑(varUnequal (b j) y) => i.1) h
    exact congrArg Prod.snd (E.injective (Subtype.ext he))
  have hc' := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin,Fintype.card_coe] at hc'
  have hb := h.2
  change (varUnequal (b j) y).card≤r at hb
  omega

#print axioms var_exists_far
end
end HammingLimit
