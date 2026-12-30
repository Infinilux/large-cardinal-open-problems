import ForcedCycles

namespace Granular
attribute [local instance] Classical.propDecidable

-- The CE exterior basis is indexed by vertex and central-edge masks.
structure WedgeMonomial (n : Nat) where
  verts : Bits n
  edges : Bits n

def wedgeDegree {n : Nat} (w : WedgeMonomial n) : Nat := edgeDegree w.verts+edgeDegree w.edges

def wedgeWeight {n : Nat} (w : WedgeMonomial n) : Fin n→Nat := cycleWeight w.edges w.verts

def residualVerts {n : Nat} (mu : Fin n→Nat) (e : Bits n) : Bits n :=
  fun i => decide (mu i=bitNat (e (cyclePrev i))+bitNat (e i)+1)

def weightMonomial {n : Nat} (mu : Fin n→Nat) (e : Bits n) : WedgeMonomial n :=
  ⟨residualVerts mu e,e⟩

theorem residual_weight {n : Nat} (mu : Fin n→Nat) (e : Bits n)
    (h : WeightValid (cycleConstraints mu) e) :
    ∀ i, wedgeWeight (weightMonomial mu e) i=mu i := by
  intro i
  have hh := h ⟨cyclePrev i,i,mu i⟩ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  obtain ⟨b,hb⟩ := (residual_iff _ _).mp hh
  change mu i=bitNat (e (cyclePrev i))+bitNat (e i)+bitNat b at hb
  unfold wedgeWeight weightMonomial cycleWeight residualVerts
  change bitNat (e (cyclePrev i))+bitNat (e i)+bitNat (decide (mu i=bitNat (e (cyclePrev i))+bitNat (e i)+1))=mu i
  cases b with
  | false =>
    change mu i=bitNat (e (cyclePrev i))+bitNat (e i)+0 at hb
    have hn : ¬mu i=bitNat (e (cyclePrev i))+bitNat (e i)+1 := by omega
    rw [show decide (mu i=bitNat (e (cyclePrev i))+bitNat (e i)+1)=false from decide_eq_false hn]
    exact hb.symm
  | true =>
    change mu i=bitNat (e (cyclePrev i))+bitNat (e i)+1 at hb
    rw [show decide (mu i=bitNat (e (cyclePrev i))+bitNat (e i)+1)=true from decide_eq_true hb]
    exact hb.symm

theorem weightMonomial_unique {n : Nat} (mu : Fin n→Nat) (w : WedgeMonomial n)
    (h : ∀ i, wedgeWeight w i=mu i) : weightMonomial mu w.edges=w := by
  have he := (cycle_valid_iff mu w.edges).mpr ⟨w.verts,h⟩
  have hr := residual_weight mu w.edges he
  have hv := cycle_vertex_unique mu w.edges _ _ hr h
  cases w; simp only [weightMonomial] at hv ⊢
  rw [hv]

def sumNat {X : Type} (f : X→Nat) : List X→Nat
  | [] => 0
  | a::L => f a+sumNat f L

theorem sumNat_congr {X : Type} {f g : X→Nat} (L : List X) (h : ∀ i∈L, f i=g i) :
    sumNat f L=sumNat g L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [sumNat,h a (by simp),ih (fun i hi => h i (by simp [hi]))]

theorem sumNat_add {X : Type} (f g : X→Nat) (L : List X) :
    sumNat (fun i => f i+g i) L=sumNat f L+sumNat g L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [sumNat,ih]; omega

theorem sumNat_bits {n : Nat} (s : Bits n) (L : List (Fin n)) :
    sumNat (fun i => bitNat (s i)) L=onesOn s L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [sumNat,onesOn,ih]

def totalWeight {n : Nat} (mu : Fin n → Nat) : Nat := sumNat mu (List.finRange n)

theorem unrotate_prev {n : Nat} (s : Bits (n+1)) (i : Fin (n+1)) :
    unrotate s i=s (cyclePrev i) := by
  unfold unrotate prependBit cyclePrev
  split
  · rfl
  · rfl

theorem weight_degree_identity {n : Nat} (mu : Fin (n+1)→Nat) (w : WedgeMonomial (n+1))
    (h : ∀ i, wedgeWeight w i=mu i) :
    totalWeight mu=wedgeDegree w+edgeDegree w.edges := by
  unfold totalWeight wedgeDegree edgeDegree
  rw [sumNat_congr _ (fun i _ => (h i).symm)]
  change sumNat (fun i => bitNat (w.edges (cyclePrev i))+bitNat (w.edges i)+bitNat (w.verts i)) _=_
  rw [sumNat_add,sumNat_add]
  have hh : sumNat (fun i => bitNat (w.edges (cyclePrev i))) (List.finRange (n+1))=
      edgeDegree w.edges := by
    rw [sumNat_congr (g := fun i => bitNat (unrotate w.edges i)) _ (fun i _ => by rw [unrotate_prev]),
        sumNat_bits]
    exact unrotate_degree _
  rw [hh,sumNat_bits,sumNat_bits]; unfold edgeDegree; omega

theorem residual_degree {n : Nat} (mu : Fin (n+1)→Nat) (e : Bits (n+1))
    (h : WeightValid (cycleConstraints mu) e) :
    wedgeDegree (weightMonomial mu e)+edgeDegree e=totalWeight mu :=
  (weight_degree_identity mu _ (residual_weight mu e h)).symm

-- Each y_i represents the central bracket [x_i,x_{i+1}], while
-- [x_{n-1},x_0]=y_{n-1}. The reverse operation on a target removes
-- selected y_i and restores both vertices.
def predecessor {n : Nat} (w : WedgeMonomial (n+1)) (i : Fin (n+1)) :
    WedgeMonomial (n+1) :=
  ⟨setBit (setBit w.verts i true) (nextIndex i) true,clear w.edges i⟩

def CanPrecede {n : Nat} (w : WedgeMonomial (n+1)) (i : Fin (n+1)) : Prop :=
  w.edges i=true ∧ w.verts i=false ∧ w.verts (nextIndex i)=false

theorem next_ne_self {n : Nat} (hn : 1≤n) (i : Fin (n+1)) : nextIndex i≠i := by
  unfold nextIndex
  split
  · intro h; have he := congrArg Fin.val h; change i.val+1=i.val at he; omega
  · intro h; have he := congrArg Fin.val h; change 0=i.val at he; omega

theorem cyclePrev_next {n : Nat} (i : Fin (n+1)) : cyclePrev (nextIndex i)=i := prev_next i

theorem next_cyclePrev {n : Nat} (i : Fin (n+1)) : nextIndex (cyclePrev i)=i := next_prev i

theorem predecessor_weight {n : Nat} (hn : 1≤n) (w : WedgeMonomial (n+1)) (i : Fin (n+1))
    (h : CanPrecede w i) : ∀ j, wedgeWeight (predecessor w i) j=wedgeWeight w j := by
  intro j
  change bitNat (clear w.edges i (cyclePrev j))+bitNat (clear w.edges i j)+
    bitNat (setBit (setBit w.verts i true) (nextIndex i) true j)=_
  change _=bitNat (w.edges (cyclePrev j))+bitNat (w.edges j)+bitNat (w.verts j)
  have hne := next_ne_self hn i
  by_cases he : j=i
  · subst j
    have hp : cyclePrev i≠i := by intro e; have hh := next_cyclePrev i; rw [e] at hh; exact hne hh
    rw [clear_other _ hp,clear_same,set_other _ hne.symm,set_same,h.1,h.2.1]
    simp [bitNat]
  · by_cases hej : j=nextIndex i
    · subst j
      rw [cyclePrev_next,clear_same,clear_other _ hne,set_same,h.1,h.2.2]
      simp [bitNat]; omega
    · have hp : cyclePrev j≠i := by intro hh; have hp := next_cyclePrev j; rw [hh] at hp; exact hej hp.symm
      rw [clear_other _ hp,clear_other _ he,set_other _ hej,set_other _ he]

theorem valid_predecessor_iff {n : Nat} (hn : 1≤n) (mu : Fin (n+1)→Nat)
    {e : Bits (n+1)} (h : WeightValid (cycleConstraints mu) e) {i : Fin (n+1)}
    (hi : e i=true) :
    WeightValid (cycleConstraints mu) (clear e i) ↔ CanPrecede (weightMonomial mu e) i := by
  constructor
  · intro hl
    have hUpper := residual_weight mu e h
    have hLower := residual_weight mu (clear e i) hl
    have hne := next_ne_self hn i
    have hp : cyclePrev i≠i := by intro e; have hh := next_cyclePrev i; rw [e] at hh; exact hne hh
    have hu := hUpper i
    have hd := hLower i
    change bitNat (e (cyclePrev i))+bitNat (e i)+bitNat (residualVerts mu e i)=mu i at hu
    change bitNat (clear e i (cyclePrev i))+bitNat (clear e i i)+bitNat (residualVerts mu (clear e i) i)=mu i at hd
    rw [clear_other _ hp,clear_same] at hd
    rw [hi] at hu
    have h1 : residualVerts mu e i=false := by
      have hb := bitNat_le_one (residualVerts mu (clear e i) i)
      by_cases he : residualVerts mu e i=false
      · exact he
      · have he1 : residualVerts mu e i=true := by cases h : residualVerts mu e i <;> simp_all
        rw [he1] at hu
        change bitNat (e (cyclePrev i))+1+1=mu i at hu
        change bitNat (e (cyclePrev i))+0+bitNat (residualVerts mu (clear e i) i)=mu i at hd
        omega
    have hu' := hUpper (nextIndex i)
    have hd' := hLower (nextIndex i)
    change bitNat (e (cyclePrev (nextIndex i)))+bitNat (e (nextIndex i))+bitNat (residualVerts mu e (nextIndex i))=mu (nextIndex i) at hu'
    change bitNat (clear e i (cyclePrev (nextIndex i)))+bitNat (clear e i (nextIndex i))+
      bitNat (residualVerts mu (clear e i) (nextIndex i))=mu (nextIndex i) at hd'
    rw [cyclePrev_next,hi] at hu'
    rw [cyclePrev_next,clear_same,clear_other _ hne] at hd'
    have h2 : residualVerts mu e (nextIndex i)=false := by
      have hb := bitNat_le_one (residualVerts mu (clear e i) (nextIndex i))
      by_cases he : residualVerts mu e (nextIndex i)=false
      · exact he
      · have he1 : residualVerts mu e (nextIndex i)=true := by cases h : residualVerts mu e (nextIndex i) <;> simp_all
        rw [he1] at hu'
        change 1+bitNat (e (nextIndex i))+1=mu (nextIndex i) at hu'
        change 0+bitNat (e (nextIndex i))+bitNat (residualVerts mu (clear e i) (nextIndex i))=mu (nextIndex i) at hd'
        omega
    exact ⟨hi,h1,h2⟩
  · intro hp
    have hW := predecessor_weight hn (weightMonomial mu e) i hp
    have hOld := residual_weight mu e h
    exact (cycle_valid_iff mu (clear e i)).mpr
      ⟨(predecessor (weightMonomial mu e) i).verts,fun j => (hW j).trans (hOld j)⟩

theorem predecessor_eq {n : Nat} (hn : 1≤n) (mu : Fin (n+1)→Nat)
    {e : Bits (n+1)} (h : WeightValid (cycleConstraints mu) e) {i : Fin (n+1)}
    (hp : CanPrecede (weightMonomial mu e) i) :
    predecessor (weightMonomial mu e) i=weightMonomial mu (clear e i) :=
  (weightMonomial_unique mu _ (fun j => (predecessor_weight hn _ i hp j).trans (residual_weight mu e h j))).symm

#print axioms weight_degree_identity
#print axioms valid_predecessor_iff
end Granular
