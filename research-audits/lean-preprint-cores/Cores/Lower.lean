import Cores.Missing
namespace Modal
open Form Classical
variable {r : Prop} (M : Model r)

def Chain := ∀ x y, x = y ∨ M.R x y ∨ M.R y x

/-- A last falsifier in the original chain witnesses the same false
box at every retained point at which it was false. -/
theorem last_point (total : Chain M) (root : M.W) (a : Form) :
    ∃ z, ∀ x, ¬ holds M (box a) x → M.R x z ∧ ¬holds M a z := by
  by_cases h : ∃ z, ¬holds M a z
  · obtain ⟨z,hz,last⟩ := maximal M _ h
    refine ⟨z,fun x hx => ⟨?_,hz⟩⟩
    have bad : ∃ y, M.R x y ∧ ¬holds M a y := by
      apply Classical.byContradiction
      intro none
      exact hx (fun y e => Classical.byContradiction (fun hy => none ⟨y,e,hy⟩))
    obtain ⟨y,e,hy⟩ := bad
    rcases total y z with eq|lt|gt
    · exact eq ▸ e
    · exact M.trans e lt
    · exact last y gt hy ▸ e
  · exact ⟨root,fun x hx => False.elim (hx (fun y _ =>
      Classical.byContradiction (fun hy => h ⟨y,hy⟩)))⟩

noncomputable def restrictM (l : List M.W) : Model r where
  W := {x // x ∈ l}
  worlds := l.attach
  full x := List.mem_attach _ x
  R x y := M.R x.val y.val
  self x := M.self x.val
  trans := M.trans
  anti h h' := Subtype.ext (M.anti h h')
  val x := M.val x.val

theorem prune (total : Chain M) (root : M.W) (I : Form) :
    ∃ l : List M.W, root ∈ l ∧ l.length ≤ 1 + (boxes (uniq (parts I))).length ∧
    ∀ x : {x // x ∈ l}, holds (restrictM M l) I x ↔ holds M I x.val := by
  let z := fun a => (last_point M total root a).choose
  let l := root :: (boxes (uniq (parts I))).map z
  have aux (a) (ha : a ∈ parts I) (x : {x // x ∈ l}) :
      holds (restrictM M l) a x ↔ holds M a x.val := by
    induction a generalizing x with
    | bot | atom => exact Iff.rfl
    | neg a ih => exact not_congr (ih (nested (by simp [parts,self_part]) ha) x)
    | conj a b ih ig =>
      exact and_congr (ih (nested (by simp [parts,self_part]) ha) x)
        (ig (nested (by simp [parts,self_part]) ha) x)
    | box a ih =>
      have prev := ih (nested (by simp [parts,self_part]) ha)
      constructor
      · intro h
        apply Classical.byContradiction
        intro bad
        have hz : z a ∈ l := List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨a,box_mem.mpr (mem_unique.mpr ha),rfl⟩)
        obtain ⟨e,fail⟩ := (last_point M total root a).choose_spec x.val bad
        exact fail ((prev ⟨z a,hz⟩).mp (h _ e))
      · intro h y e
        exact (prev y).mpr (h _ e)
  exact ⟨l,List.mem_cons_self ..,by simp [l,Nat.add_comm],aux _ (self_part _)⟩

/-- Color the successive points by all n-bit patterns. -/
def rainbow (n : Nat) (r : Prop) : Model r where
  W := Fin (palette n).length
  worlds := List.ofFn (id : Fin (palette n).length → _)
  full i := List.mem_ofFn.mpr ⟨i,rfl⟩
  R x y := x.val < y.val ∨ (x = y ∧ r)
  trans := by
    intro x y z h k
    rcases h with h|⟨rfl,_⟩
    · rcases k with k|⟨rfl,_⟩
      · exact .inl (Nat.lt_trans h k)
      · exact .inl h
    · exact k
  anti := by
    intro x y h k
    rcases h with h|⟨e,_⟩
    · rcases k with k|⟨e,_⟩
      · omega
      · exact e.symm
    · exact e
  self := by intro x; simp
  val x i := (palette n).get x (i/2)

theorem total_rainbow (n r) : Chain (rainbow n r) := by
  intro x y
  change x = y ∨ (Fin.val x < Fin.val y ∨ _) ∨ (Fin.val y < Fin.val x ∨ _)
  rcases Nat.lt_trichotomy (Fin.val x) (Fin.val y) with h|h|h
  · exact .inr (.inl (.inl h))
  · exact .inl (Fin.ext h)
  · exact .inr (.inr (.inl h))

def origin (n) : Fin (palette n).length := ⟨0,by rw [palette_length]; exact Nat.two_pow_pos _⟩

theorem all_seen (n) (r : Prop) : ¬ Missing (rainbow n r) (origin n) n := by
  rintro ⟨c,hc,bad⟩
  obtain ⟨i,rfl⟩ := List.get_of_mem hc
  apply bad i
  · by_cases h : i.val = 0
    · exact .inl (Fin.ext h.symm)
    · exact .inr (.inl (Nat.pos_of_ne_zero h))
  · intro j _
    change (palette n).get i (p j/2) ↔ (palette n).get i j
    rw [show p j/2 = j by unfold p; omega]

theorem count_colors {n} {x} (h : ¬ Missing M x n) : 2^n ≤ M.worlds.length := by
  let color := fun y i => i < n ∧ M.val y (p i)
  have sub : palette n ⊆ M.worlds.map color := by
    intro c hc
    have existsY : ∃ y, cone M x y ∧ HasColor M y n c := by
      apply Classical.byContradiction
      intro bad
      exact h ⟨c,hc,fun y hy he => bad ⟨y,hy,he⟩⟩
    obtain ⟨y,_,he⟩ := existsY
    refine List.mem_map.mpr ⟨y,M.full _,?_⟩
    funext i
    apply propext
    by_cases hi : i < n
    · exact ⟨fun p => (he i hi).mp p.2,fun p => ⟨hi,(he i hi).mpr p⟩⟩
    · exact iff_of_false (fun p => hi p.1) (outside hc i (by omega))
  have e := (palette_nodup n).length_le_of_subset sub
  rwa [palette_length,List.length_map] at e

theorem lower_boxes {I : Form} {n} (h : Uniform r (linear n) (retained n) I) :
    2^n ≤ 1 + (boxes (uniq (parts I))).length := by
  let R := rainbow n r
  have neg : ¬holds R I (origin n) := fun hi => all_seen n r ((equivalent R h _).mp hi)
  obtain ⟨l,hr,hl,transfer⟩ := prune R (total_rainbow n r) (origin n) I
  have neg' : ¬ Missing (restrictM R l) ⟨origin n,hr⟩ n :=
    fun hm => neg ((transfer ⟨_,hr⟩).mp ((equivalent _ h _).mpr hm))
  have bound := count_colors _ neg'
  change 2^n ≤ l.attach.length at bound
  rw [List.length_attach] at bound
  exact Nat.le_trans bound hl

theorem lower (r : Prop) (n : Nat) :
    ∃ φ K, dag φ ≤ 60*n+12 ∧ (∀ p, p ∈ K → Sig φ p) ∧
    ∀ I, Uniform r φ K I → 2^n - 1 ≤ dag I := by
  refine ⟨linear n,retained n,linear_size n,retained_present n,fun I h => ?_⟩
  have le : (boxes (uniq (parts I))).length ≤ dag I := List.length_filterMap_le _ _
  have := lower_boxes h
  omega

/-- The tight order is for DAG size in the finite-frame semantics. -/
theorem tight (r : Prop) :
    (∀ φ K, (∀ p, p ∈ K → Sig φ p) →
      ∃ I, Uniform r φ K I ∧ dag I ≤ 2^(20*dag φ+60)) ∧
    (∀ n : Nat, ∃ φ K, dag φ ≤ 60*n+12 ∧ (∀ p, p ∈ K → Sig φ p) ∧
      ∀ I, Uniform r φ K I → 2^n-1 ≤ dag I) :=
  ⟨upper r,lower r⟩
end Modal
