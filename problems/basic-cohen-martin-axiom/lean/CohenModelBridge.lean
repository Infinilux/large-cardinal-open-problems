import CohenSupport
import Mathlib.Data.Set.Finite.Basic

namespace BasicCohenMA
open Set Function

/-- Exact generic-filter reading of a finite condition. The matrix is
the union of the actual directed, weaker-closed filter. -/
structure MatrixFilter (G : ℕ → ℕ → Bool) (H : Set Condition) : Prop where
  nonempty : H.Nonempty
  fits : ∀ p∈H, Fits G p
  realizes : ∀ i k, ∃ p∈H, (i,k,G i k)∈p.val
  weakerClosed : ∀ p∈H, ∀ q : Condition, q.val ⊆ p.val → q∈H
  directed : ∀ p∈H, ∀ q∈H, ∃ r∈H, p.val⊆r.val ∧ q.val⊆r.val

theorem fits_iff_member {G : ℕ → ℕ → Bool} {H : Set Condition} (h : MatrixFilter G H)
    (p : Condition) : Fits G p ↔ p∈H := by
  classical
  constructor
  · intro hp
    have all : ∀ s : Finset Entry, (∀ a∈s,G a.1 a.2.1=a.2.2) →
        ∃ q∈H,s⊆q.val := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨q,hq⟩ := h.nonempty
        exact ⟨q,hq,Finset.empty_subset _⟩
      | insert a s ha ih =>
        intro hs
        obtain ⟨q,hq,hsub⟩ := ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))
        obtain ⟨r,hr,har⟩ := h.realizes a.1 a.2.1
        have e := hs a (Finset.mem_insert_self a s)
        have ae : (a.1,a.2.1,G a.1 a.2.1)=a := by cases a; simp [e]
        obtain ⟨t,ht,hqt,hrt⟩ := h.directed q hq r hr
        exact ⟨t,ht,fun x hx => (Finset.mem_insert.mp hx).elim
          (fun h' => h'.symm ▸ hrt (ae ▸ har)) (fun h' => hqt (hsub h'))⟩
    obtain ⟨q,hq,hsub⟩ := all p.val hp
    exact h.weakerClosed q hq p hsub
  · exact h.fits p

/-- The usual truth lemma supplies this view of a supported symmetric
name in the actual generic extension, prior to rewriting filter membership
as compatibility with the union matrix. -/
structure ActualNameView (H : Set Condition) (B : Set ℕ) where
  supp : Finset ℕ
  forceMem : Condition → ℕ → Prop
  truth : ∀ i, i∈B ↔ ∃ p∈H, forceMem p i
  symmetry : ∀ (π : Equiv.Perm ℕ), (∀ i∈supp,π i=i) →
    ∀ p i, forceMem p i → forceMem (move π p) (π i)

def actual_to_supported {G : ℕ → ℕ → Bool} {H : Set Condition} {B : Set ℕ}
    (h : MatrixFilter G H) (name : ActualNameView H B) : SupportedNameView G B where
  supp := name.supp
  forceMem := name.forceMem
  read := fun i => (name.truth i).trans (exists_congr fun p =>
    and_congr (fits_iff_member h p).symm Iff.rfl)
  equivariant := name.symmetry

/-- Only these explicitly ground-definable dense tests need to be met.
The actual Cohen generic is guaranteed to meet them by the generic
filter theorem; prefix_dense and distinct_dense prove density. -/
structure GroundTests (H : Set Condition) : Prop where
  prefixes : ∀ n (s : Fin n → Bool) E, ∃ p∈H, PrefixDemand s E p
  distincts : ∀ i j, i≠j → ∃ p∈H, DistinctDemand i j p

theorem tests_of_actual {G : ℕ → ℕ → Bool} {H : Set Condition}
    (h : MatrixFilter G H) (ht : GroundTests H) : MeetsTests G :=
  ⟨fun n s E => by
    obtain ⟨p,hp,hd⟩ := ht.prefixes n s E
    exact ⟨p,h.fits p hp,hd⟩,fun i j ne => by
    obtain ⟨p,hp,hd⟩ := ht.distincts i j ne
    exact ⟨p,h.fits p hp,hd⟩⟩

def real (G : ℕ → ℕ → Bool) (i : ℕ) : Set ℕ := {k | G i k=true}
def CohenRows (G : ℕ → ℕ → Bool) : Set (Set ℕ) := Set.range (real G)

theorem real_injective {G : ℕ → ℕ → Bool} (h : MeetsTests G) : Injective (real G) := by
  intro i j eq
  apply h.injective
  funext k
  have e : G i k=true ↔ G j k=true := Set.ext_iff.mp eq k
  cases hi : G i k <;> cases hj : G j k <;> simp_all

def PrefixSet (a : Set ℕ) (n : ℕ) (s : Set ℕ) : Prop :=
  ∀ k, k∈s ↔ k∈a ∧ k<n

noncomputable def word (n : ℕ) (s : Set ℕ) (k : Fin n) : Bool :=
  @decide (k.val∈s) (Classical.propDecidable _)

theorem prefix_set_iff {G : ℕ → ℕ → Bool} {i n : ℕ} {s : Set ℕ}
    (hs : s⊆{k | k<n}) :
    PrefixSet (real G i) n s ↔ Prefix G i (word n s) := by
  classical
  constructor
  · intro hp k
    have eq := hp k.val
    have e : k.val∈s ↔ G i k.val=true := by simpa [real,k.isLt] using eq
    change G i k.val=word n s k
    by_cases hk : k.val∈s
    · exact (e.mp hk).trans (by simp [word,hk])
    · have hf : G i k.val=false := by
        cases he : G i k.val
        · rfl
        · exact (hk (e.mpr he)).elim
      exact hf.trans (by simp [word,hk])
  · intro h k
    constructor
    · intro hk
      have kn : k<n := hs hk
      have eq := h ⟨k,kn⟩
      exact ⟨eq.trans (by simp [word,hk]),kn⟩
    · rintro ⟨hk,kn⟩
      have eq := h ⟨k,kn⟩
      by_contra hn
      have hw : word n s ⟨k,kn⟩=false := by simp [word,hn]
      rw [hw] at eq
      exact Bool.noConfusion (hk.symm.trans eq)

def InfiniteCylinders (A : Set (Set ℕ)) : Prop :=
  ∀ n (s : Set ℕ), s⊆{k | k<n} → ∀ F : Set (Set ℕ), F.Finite →
    ∃ a∈A, a∉F ∧ PrefixSet a n s

theorem cohen_infinite_cylinders {G : ℕ → ℕ → Bool} (h : MeetsTests G) :
    InfiniteCylinders (CohenRows G) := by
  classical
  intro n s hs F hF
  have f : (real G ⁻¹' F).Finite := hF.preimage (real_injective h).injOn
  obtain ⟨j,hj,hprefix⟩ := h.freshPrefix (word n s) f.toFinset
  exact ⟨real G j,⟨j,rfl⟩,fun ha => hj (f.mem_toFinset.mpr ha),(prefix_set_iff hs).mpr hprefix⟩

def SplitsRows (A B : Set (Set ℕ)) : Prop :=
  ∀ n (s : Set ℕ), s⊆{k | k<n} →
    (∃ a∈B, PrefixSet a n s) ∧ (∃ a∈A, a∉B ∧ PrefixSet a n s)

theorem row_split_to_index {G : ℕ → ℕ → Bool} {B : Set (Set ℕ)}
    (hB : B⊆CohenRows G) (h : SplitsRows (CohenRows G) B) :
    DenseSplit G (real G ⁻¹' B) := by
  intro n s
  let T : Set ℕ := {k | ∃ hk : k<n,s ⟨k,hk⟩=true}
  have tsub : T⊆{k | k<n} := fun k ⟨hk,_⟩ => hk
  have eq : word n T=s := by
    funext k
    cases h : s k <;> simp [word,T,h,k.isLt]
  obtain ⟨⟨a,ha,hap⟩,b,hb,hnb,hbp⟩ := h n T tsub
  obtain ⟨i,rfl⟩ := hB ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨⟨i,ha,eq ▸ (prefix_set_iff tsub).mp hap⟩,
    j,hnb,eq ▸ (prefix_set_iff tsub).mp hbp⟩

/-- Exact external sufficient facts for the native ZF bridge. 'Allowed'
is the collection of subsets of the Cohen rows belonging to the
symmetric model. The actual symmetric-name theorem gives an
ActualNameView for each such set. This theorem does not assume the
nonresolvability that it proves. -/
theorem basicCohen_rows {G : ℕ → ℕ → Bool} {H : Set Condition}
    (actual : MatrixFilter G H) (tests : GroundTests H)
    (Allowed : Set (Set (Set ℕ)))
    (names : ∀ B∈Allowed, B⊆CohenRows G → Nonempty (ActualNameView H (real G ⁻¹' B))) :
    InfiniteCylinders (CohenRows G) ∧
      ∀ B∈Allowed, B⊆CohenRows G → ¬ SplitsRows (CohenRows G) B := by
  refine ⟨cohen_infinite_cylinders (tests_of_actual actual tests),fun B hB sub hs => ?_⟩
  obtain ⟨name⟩ := names B hB sub
  exact support_no_denseSplit (actual_to_supported actual name) (row_split_to_index sub hs)

#print axioms fits_iff_member
#print axioms basicCohen_rows
#print axioms cohen_infinite_cylinders
#print axioms row_split_to_index

end BasicCohenMA
