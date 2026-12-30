import LieWeight

namespace Granular
attribute [local instance] Classical.propDecidable

theorem before_adjacent_on {n : Nat} (s : Bits n) {i j : Fin n}
    (hij : j.val=i.val+1) (hi : s i=true) (L : List (Fin n)) (hL : L.Nodup) :
    countBeforeOn s j L=countBeforeOn s i L+(if i∈L then 1 else 0) := by
  induction L with
  | nil => simp [countBeforeOn]
  | cons a L ih =>
    obtain ⟨ha,hL'⟩ := List.nodup_cons.mp hL
    have hh := ih hL'
    by_cases h : a=i
    · subst a
      simp only [countBeforeOn,show i<j by omega,hi,true_and,ite_true,
        Fin.lt_irrefl,false_and,ite_false,List.mem_cons,true_or,ha,hh]
      simp; omega
    · have hlt : a<j ↔ a<i := by
        have hn : a.val≠i.val := fun h' => h (Fin.ext h')
        change a.val<j.val ↔ a.val<i.val
        omega
      simp only [countBeforeOn,hh,List.mem_cons,Ne.symm h,false_or]
      simp [hlt,Nat.add_assoc]

theorem before_adjacent {n : Nat} (s : Bits n) {i j : Fin n}
    (hij : j.val=i.val+1) (hi : s i=true) :
    beforeCount s j=beforeCount s i+1 := by
  unfold beforeCount
  rw [before_adjacent_on s hij hi _ (List.nodup_finRange n)]
  simp [List.mem_finRange]

theorem rank_two_selected {n : Nat} (s : Bits n) {i j : Fin n}
    (hi : s i=true) (hj : s j=true) (hne : i≠j) : 2≤edgeDegree s := by
  have h1 := degree_clear s i hi
  have h2 := degree_clear (clear s i) j (by rwa [clear_other _ hne.symm])
  omega

theorem predecessor_vertices_true {n : Nat} (hn : 1≤n) (w : WedgeMonomial (n+1)) (i : Fin (n+1)) :
    (predecessor w i).verts i=true ∧ (predecessor w i).verts (nextIndex i)=true := by
  exact ⟨by change setBit (setBit w.verts i true) (nextIndex i) true i=true
            rw [set_other _ (next_ne_self hn i).symm,set_same],
    set_same _ _ _⟩

-- CE sign for the ordered wedge with all vertex generators first,
-- all central edge generators second. Vertex positions are one-based.
-- Multiplying the wrapped bracket [x_0,x_last] by -1 gives the cyclic
-- orientation of the edge generator.
def ceExponent {n : Nat} (w : WedgeMonomial (n+1)) (i : Fin (n+1)) : Nat :=
  let v := (predecessor w i).verts
  (beforeCount v i+1)+(beforeCount v (nextIndex i)+1)+1+
    (edgeDegree v-2)+beforeCount w.edges i+(if i=Fin.last n then 1 else 0)

def edgeSign {n : Nat} (mu : Fin (n+1)→Nat) (i : Fin (n+1)) : Nat :=
  if i=Fin.last n then 1 else totalWeight mu

theorem ce_sign_normalized {K : Type} [Coeff K] {n : Nat} (hn : 1≤n)
    (mu : Fin (n+1)→Nat) (e : Bits (n+1)) (i : Fin (n+1))
    (hV : WeightValid (cycleConstraints mu) e)
    (hp : CanPrecede (weightMonomial mu e) i) (x : K) :
    signAct (ceExponent (weightMonomial mu e) i) x=
      signAct (beforeCount e i+edgeSign mu i) x := by
  let w := weightMonomial mu e
  let v := (predecessor w i).verts
  have hv1 := (predecessor_vertices_true hn w i).1
  have hv2 := (predecessor_vertices_true hn w i).2
  have h2 : 2≤edgeDegree v := rank_two_selected v hv1 hv2 (next_ne_self hn i).symm
  have hW : ∀ j, wedgeWeight (predecessor w i) j=mu j :=
    fun j => (predecessor_weight hn w i hp j).trans (residual_weight mu e hV j)
  have hr := weight_degree_identity mu _ hW
  change totalWeight mu=(edgeDegree v+edgeDegree (clear e i))+edgeDegree (clear e i) at hr
  unfold ceExponent edgeSign
  change signAct ((beforeCount v i+1)+(beforeCount v (nextIndex i)+1)+1+
    (edgeDegree v-2)+beforeCount e i+(if i=Fin.last n then 1 else 0)) x=_
  by_cases hi : i=Fin.last n
  · subst i
    have he : nextIndex (Fin.last n)=zeroIndex n := by unfold nextIndex; rw [dite_eq_right (by simp)]; rfl
    rw [he,before_zeroIndex,before_last_eq,ite_eq_left rfl]
    have hd := strip_degree v
    have hv : v (Fin.last n)=true := hv1
    rw [hv] at hd
    change edgeDegree v=edgeDegree (stripLast v)+1 at hd
    unfold signAct
    have hh : ((edgeDegree (stripLast v)+1)+(0+1)+1+
      (edgeDegree v-2)+beforeCount e (Fin.last n)+1)%2=(beforeCount e (Fin.last n)+1)%2 := by omega
    rw [hh]; simp
  · rw [ite_eq_right hi]
    have hlt : i.val<n := by
      have hh := i.isLt
      have hn' : i.val≠n := fun h => hi (Fin.ext h)
      omega
    have hNext : (nextIndex i).val=i.val+1 := by unfold nextIndex; rw [dite_eq_left hlt]
    rw [before_adjacent v hNext hv1]
    unfold signAct
    have hh : ((beforeCount v i+1)+(beforeCount v i+1+1)+1+
      (edgeDegree v-2)+beforeCount e i+0)%2=(beforeCount e i+totalWeight mu)%2 := by omega
    rw [hh]; simp [hi]

def rescaleOn {n : Nat} (mu : Fin (n+1)→Nat) (e : Bits (n+1)) : List (Fin (n+1))→Nat
  | [] => 0
  | i::L => (if e i then edgeSign mu i else 0)+rescaleOn mu e L

def rescale {n : Nat} (mu : Fin (n+1)→Nat) (e : Bits (n+1)) : Nat :=
  rescaleOn mu e (List.finRange (n+1))

theorem rescale_missing {n : Nat} (mu : Fin (n+1)→Nat) (e : Bits (n+1))
    (i : Fin (n+1)) (L : List (Fin (n+1))) (h : i∉L) :
    rescaleOn mu (clear e i) L=rescaleOn mu e L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hn : a≠i := fun he => h (List.mem_cons.mpr (Or.inl he.symm))
    simp only [rescaleOn,clear_other _ hn,ih (fun h' => h (List.mem_cons.mpr (Or.inr h')))]

theorem rescale_clear_on {n : Nat} (mu : Fin (n+1)→Nat) (e : Bits (n+1))
    (i : Fin (n+1)) (L : List (Fin (n+1))) (hL : L.Nodup) (hm : i∈L) (hi : e i=true) :
    rescaleOn mu e L=rescaleOn mu (clear e i) L+edgeSign mu i := by
  induction L with
  | nil => simp at hm
  | cons a L ih =>
    obtain ⟨ha,hL'⟩ := List.nodup_cons.mp hL
    rcases List.mem_cons.mp hm with he | hm
    · subst a
      rw [rescaleOn,rescaleOn,clear_same,rescale_missing mu e i L ha]
      simp [hi]; omega
    · have hn : a≠i := fun he => ha (he.symm ▸ hm)
      simp only [rescaleOn,clear_other _ hn,ih hL' hm]
      omega

theorem rescale_clear {n : Nat} (mu : Fin (n+1)→Nat) (e : Bits (n+1))
    (i : Fin (n+1)) (hi : e i=true) :
    rescale mu e=rescale mu (clear e i)+edgeSign mu i :=
  rescale_clear_on mu e i _ (List.nodup_finRange _) (List.mem_finRange i) hi

#print axioms ce_sign_normalized
end Granular
