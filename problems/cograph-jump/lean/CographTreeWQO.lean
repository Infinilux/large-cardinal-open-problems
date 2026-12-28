import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Basic

open Function Set
open scoped Classical
namespace CographJump
noncomputable section

/-- A labeled binary cotree. An internal bit specifies disjoint union
or complete join. A leaf label records a distinguished root (or none). -/
inductive CT (C : Type)
  | leaf (c : C)
  | node (b : Bool) (l r : CT C)
  deriving DecidableEq

namespace CT
variable {C : Type}

def size : CT C → ℕ
  | .leaf _ => 1
  | .node _ l r => size l + size r + 1

/-- Root-label-preserving ordered homeomorphic embedding. This is
stronger than the induced graph embedding that will be used. -/
inductive Emb : CT C → CT C → Prop
  | leaf (c : C) : Emb (.leaf c) (.leaf c)
  | node {b : Bool} {l r l' r' : CT C} :
      Emb l l' → Emb r r' → Emb (.node b l r) (.node b l' r')
  | left {t l r : CT C} {b : Bool} : Emb t l → Emb t (.node b l r)
  | right {t l r : CT C} {b : Bool} : Emb t r → Emb t (.node b l r)

theorem emb_refl (t : CT C) : Emb t t := by
  induction t with
  | leaf c => exact Emb.leaf c
  | node b l r hl hr => exact Emb.node hl hr

theorem emb_trans {a b c : CT C} (h₁ : Emb a b) (h₂ : Emb b c) : Emb a c := by
  induction h₂ generalizing a with
  | leaf c => exact h₁
  | left h ih => exact Emb.left (ih h₁)
  | right h ih => exact Emb.right (ih h₁)
  | node hl hr il ir =>
    cases h₁ with
    | node h h' => exact Emb.node (il h) (ir h')
    | left h => exact Emb.left (il h)
    | right h => exact Emb.right (ir h)

instance : IsPreorder (CT C) Emb where
  refl := emb_refl
  trans _ _ _ := emb_trans

abbrev Bad (f : ℕ → CT C) : Prop := ∀ i j, i < j → ¬ Emb (f i) (f j)

def GoodPrefix (p : List (CT C)) : Prop :=
  ∃ f : ℕ→CT C, Bad f ∧ ∀ i (hi : i < p.length), f i=p[i]

abbrev Prefix (C : Type) := {p : List (CT C) // GoodPrefix p}

def Candidate (p : Prefix C) (t : CT C) : Prop :=
  ∃ f : ℕ→CT C, Bad f ∧ (∀ i (hi : i < p.val.length), f i=p.val[i]) ∧ f p.val.length=t

theorem exists_candidate (p : Prefix C) : ∃ k, ∃ t : CT C, Candidate p t ∧ t.size=k := by
  obtain ⟨f,hf,hp⟩ := p.property
  exact ⟨(f p.val.length).size,f p.val.length,⟨f,hf,hp,rfl⟩,rfl⟩

def next (p : Prefix C) : CT C := (Nat.find_spec (exists_candidate p)).choose

theorem next_candidate (p : Prefix C) : Candidate p (next p) :=
  (Nat.find_spec (exists_candidate p)).choose_spec.1

theorem next_min (p : Prefix C) (t : CT C) (ht : Candidate p t) : (next p).size ≤ t.size := by
  rw [next,(Nat.find_spec (exists_candidate p)).choose_spec.2]
  exact Nat.find_min' (exists_candidate p) ⟨t,ht,rfl⟩

abbrev step (p : Prefix C) : Prefix C :=
  ⟨p.val ++ [next p], by
    obtain ⟨f,hf,hp,hN⟩ := next_candidate p
    refine ⟨f,hf,?_⟩
    intro i hi
    by_cases h : i<p.val.length
    · simpa only [List.getElem_append_left h] using hp i h
    · have he : i=p.val.length := by simp only [List.length_append,List.length_singleton] at hi; omega
      subst i
      simpa using hN⟩

abbrev pref (f : ℕ→CT C) (hf : Bad f) : ℕ→Prefix C :=
  Nat.rec ⟨[],⟨f,hf,fun i hi => by simp at hi⟩⟩ (fun _ p => step p)

theorem prefix_length (f : ℕ→CT C) (hf : Bad f) (n : ℕ) : (pref f hf n).val.length=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((pref f hf n).val ++ [next (pref f hf n)]).length=n+1
    simp [ih]

def minimalBad (f : ℕ→CT C) (hf : Bad f) (n : ℕ) : CT C := next (pref f hf n)

theorem prefix_elem (f : ℕ→CT C) (hf : Bad f) (n i : ℕ) (hi : i<(pref f hf n).val.length) :
    (pref f hf n).val[i]=minimalBad f hf i := by
  induction n with
  | zero => simp [pref] at hi
  | succ n ih =>
    by_cases h : i<n
    · have h' : i<(pref f hf n).val.length := by rwa [prefix_length]
      change ((pref f hf n).val ++ [next (pref f hf n)])[i]=_
      exact (List.getElem_append_left h').trans (ih h')
    · have he : i=n := by rw [prefix_length] at hi; omega
      subst i
      change ((pref f hf n).val ++ [next (pref f hf n)])[n]=_
      have hL := prefix_length f hf n
      have hh := @List.getElem_append_right (CT C) (pref f hf n).val [next (pref f hf n)] n hL.le (by simp [hL])
      simpa only [hL,Nat.sub_self,List.getElem_cons_zero,minimalBad] using hh

theorem minimal_bad (f : ℕ→CT C) (hf : Bad f) : Bad (minimalBad f hf) := by
  intro i j hij
  obtain ⟨g,hg,hp⟩ := (pref f hf (j+1)).property
  have hi : i<(pref f hf (j+1)).val.length := by rw [prefix_length]; omega
  have hj : j<(pref f hf (j+1)).val.length := by rw [prefix_length]; omega
  rw [←prefix_elem f hf (j+1) i hi,←prefix_elem f hf (j+1) j hj,←hp i hi,←hp j hj]
  exact hg i j hij

theorem minimal_prop (f : ℕ→CT C) (hf : Bad f) (n : ℕ)
    (g : ℕ→CT C) (hg : Bad g) (hpre : ∀ i<n, g i=minimalBad f hf i) :
    (minimalBad f hf n).size ≤ (g n).size := by
  apply next_min
  refine ⟨g,hg,?_,?_⟩
  · intro i hi
    rw [prefix_elem f hf n i hi]
    apply hpre
    rwa [prefix_length] at hi
  · rw [prefix_length]

/-- Every sequence of immediate subtrees of a minimal bad sequence
must have a comparable pair. -/
def Child (x y : CT C) : Prop :=
  ∃ b l r, y=.node b l r ∧ (x=l ∨ x=r)

theorem child_lt {x y : CT C} (h : Child x y) : x.size<y.size := by
  obtain ⟨b,l,r,rfl,rfl|rfl⟩ := h <;> simp only [size] <;> omega

theorem child_emb {x y : CT C} (h : Child x y) : Emb x y := by
  obtain ⟨b,l,r,rfl,rfl|rfl⟩ := h
  · exact Emb.left (emb_refl _)
  · exact Emb.right (emb_refl _)

def Children (s : ℕ→CT C) := {x : CT C // ∃ j, Child x (s j)}

instance (s : ℕ→CT C) : IsPreorder (Children s) (fun x y => Emb x.val y.val) where
  refl _x := emb_refl _
  trans _ _ _ := emb_trans

theorem children_wqo (f : ℕ→CT C) (hf : Bad f) :
    WellQuasiOrdered (fun x y : Children (minimalBad f hf) => Emb x.val y.val) := by
  intro t
  by_contra! hbad
  let s := minimalBad f hf
  let idx (n : ℕ) := (t n).property.choose
  have hidx (n : ℕ) : Child (t n).val (s (idx n)) := (t n).property.choose_spec
  have hex : ∃ k, ∃ n, idx n=k := ⟨idx 0,0,rfl⟩
  let j := Nat.find hex
  obtain ⟨k,hk⟩ := Nat.find_spec hex
  have hmin (n : ℕ) : j≤idx n := Nat.find_min' hex ⟨n,rfl⟩
  let u (i : ℕ) : CT C := if i<j then s i else (t (k+(i-j))).val
  have hu : Bad u := by
    intro a b hab h
    by_cases hb : b<j
    · have ha : a<j := lt_trans hab hb
      simp only [u,ite_eq_left ha,ite_eq_left hb] at h
      exact minimal_bad f hf a b hab h
    · by_cases ha : a<j
      · simp only [u,ite_eq_left ha,ite_eq_right hb] at h
        have hj : a<idx (k+(b-j)) := lt_of_lt_of_le ha (hmin _)
        exact minimal_bad f hf _ _ hj (emb_trans h (child_emb (hidx _)))
      · simp only [u,ite_eq_right ha,ite_eq_right hb] at h
        exact hbad _ _ (by omega) h
  have hpre : ∀ i<j, u i=s i := fun i hi => ite_eq_left hi
  have hjchild : Child (u j) (s j) := by
    simpa only [u,lt_irrefl,ite_false,Nat.sub_self,Nat.add_zero,hk] using hidx k
  exact (not_le_of_gt (child_lt hjchild)) (minimal_prop f hf j u hu hpre)

/-- For finite leaf labels, the cotree embedding relation is a genuine
well-quasi-order. This minimal bad sequence proof is independent of a
black-box Kruskal theorem. -/
theorem tree_wqo [Finite C] : WellQuasiOrdered (Emb : CT C→CT C→Prop) := by
  intro f
  by_contra! h
  let s := minimalBad f h
  have hs := minimal_bad f h
  have hc := children_wqo f h
  -- Recurrence of a fixed root kind (finite many leaf labels and two node labels).
  let kind (t : CT C) : C ⊕ Bool := match t with
    | .leaf c => .inl c
    | .node b _ _ => .inr b
  have : IsPreorder (C ⊕ Bool) (· = ·) := { refl := fun _ => rfl, trans := fun _ _ _ => Eq.trans }
  let _ : Fintype C := Fintype.ofFinite C
  have hw : WellQuasiOrdered (fun a b : C ⊕ Bool => a=b) := Finite.wellQuasiOrdered _
  obtain ⟨g,hg⟩ := hw.exists_monotone_subseq (kind ∘ s)
  have he (i : ℕ) : kind (s (g i))=kind (s (g 0)) := (hg 0 i (Nat.zero_le i)).symm
  generalize hkind : kind (s (g 0)) = a
  cases a with
  | inl c =>
    have hh (i : ℕ) : s (g i)=.leaf c := by
      have hi := (he i).trans hkind
      cases ht : s (g i) <;> simp [kind,ht] at hi
      case leaf c' => exact congrArg CT.leaf hi
    exact hs _ _ (g.strictMono Nat.zero_lt_one) (by change Emb (s (g 0)) (s (g 1)); rw [hh 0,hh 1]; exact Emb.leaf c)
  | inr b =>
    have hh (i : ℕ) : ∃ l r, s (g i)=.node b l r := by
      have hi := (he i).trans hkind
      cases ht : s (g i) <;> simp [kind,ht] at hi
      case node b' l r => exact ⟨l,r,by rw [hi]⟩
    let l (i : ℕ) : Children s := ⟨(hh i).choose, g i,b,(hh i).choose,(hh i).choose_spec.choose,(hh i).choose_spec.choose_spec,Or.inl rfl⟩
    let r (i : ℕ) : Children s := ⟨(hh i).choose_spec.choose,g i,b,(hh i).choose,(hh i).choose_spec.choose,(hh i).choose_spec.choose_spec,Or.inr rfl⟩
    obtain ⟨i,j,hij,hl,hr⟩ := hc.prod hc (fun i => (l i,r i))
    have hi : s (g i)=.node b (l i).val (r i).val := (hh i).choose_spec.choose_spec
    have hj : s (g j)=.node b (l j).val (r j).val := (hh j).choose_spec.choose_spec
    exact hs _ _ (g.strictMono hij) (by change Emb (s (g i)) (s (g j)); rw [hi,hj]; exact Emb.node hl hr)

#print axioms tree_wqo
end CT
end
end CographJump
