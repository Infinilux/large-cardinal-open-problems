import AffineCuts

namespace AffineWidth

variable {n r s : Nat} {G : Graph (Fin n)} {k : Nat}

def Full (B : Cut (Vertex n r s)) (v : Fin n) (p : Fin r) (b : Bool) : Prop :=
  ∀ j : Fin s,B ⟨v,p,j⟩=b

def Split (B : Cut (Vertex n r s)) (v : Fin n) (p : Fin r) : Prop :=
  (∃ j : Fin s,B ⟨v,p,j⟩=true) ∧ (∃ j : Fin s,B ⟨v,p,j⟩=false)

noncomputable def fullPackets (B : Cut (Vertex n r s)) (v : Fin n) (b : Bool) : List (Fin r) := by
  classical
  exact (List.finRange r).filter fun p => decide (Full B v p b)

noncomputable def splitPackets (B : Cut (Vertex n r s)) (v : Fin n) : List (Fin r) := by
  classical
  exact (List.finRange r).filter fun p => decide (Split B v p)

theorem mem_fullPackets {B : Cut (Vertex n r s)} {v : Fin n} {b : Bool} {p : Fin r} :
    p∈fullPackets B v b ↔ Full B v p b := by
  classical
  simp only [fullPackets,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]

theorem mem_splitPackets {B : Cut (Vertex n r s)} {v : Fin n} {p : Fin r} :
    p∈splitPackets B v ↔ Split B v p := by
  classical
  simp only [splitPackets,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]

theorem full_nodup (B : Cut (Vertex n r s)) (v : Fin n) (b : Bool) :
    (fullPackets B v b).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange _)

theorem split_nodup (B : Cut (Vertex n r s)) (v : Fin n) :
    (splitPackets B v).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange _)

theorem no_adj_across_packets (v : Fin n) {p q : Fin r} (hp : p≠q) (j t : Fin s) :
    ¬(cloudGraph G k).adj ⟨v,p,j⟩ ⟨v,q,t⟩ := by
  intro h
  rcases h with h|h
  · exact hp h.2.1
  · exact (layerGraph G k j).loopless v h.2

/-- A split packet supplies a crossing clique edge, and different
packets of one cloud never interfere even under the sim restriction. -/
theorem split_packet_bound (G : Graph (Fin n)) (k : Nat) (B : Cut (Vertex n r s))
    (v : Fin n) (m : Mode) :
    (splitPackets B v).length≤cloudValue G k B m := by
  classical
  by_cases hs : s=0
  · subst s
    have he : splitPackets B v=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      obtain ⟨j,_⟩ := (mem_splitPackets.mp hp).1
      exact Fin.elim0 j
    rw [he]
    exact Nat.zero_le _
  · let z : Fin s := ⟨0,by omega⟩
    let edgeOf : Fin r → Edge (Vertex n r s) := fun p =>
      if h : Split B v p then
        (⟨v,p,Classical.choose h.1⟩,⟨v,p,Classical.choose h.2⟩)
      else (⟨v,p,z⟩,⟨v,p,z⟩)
    have he (p : Fin r) (hp : p∈splitPackets B v) :
        Cross (cloudGraph G k) B (edgeOf p) := by
      have h := mem_splitPackets.mp hp
      unfold edgeOf
      rw [dite_eq_left h]
      have h1 := Classical.choose_spec h.1
      have h2 := Classical.choose_spec h.2
      refine ⟨h1,h2,.inl ⟨rfl,rfl,?_⟩⟩
      intro hh
      change Classical.choose h.1=Classical.choose h.2 at hh
      rw [hh,h2] at h1
      contradiction
    have hc (p q : Fin r) (hp : p∈splitPackets B v) (hq : q∈splitPackets B v) (hne : p≠q) :
        Compatible (cloudGraph G k) m (edgeOf p) (edgeOf q) := by
      unfold edgeOf
      rw [dite_eq_left (mem_splitPackets.mp hp),dite_eq_left (mem_splitPackets.mp hq)]
      exact ⟨no_adj_across_packets v hne _ _,no_adj_across_packets v (Ne.symm hne) _ _,
        fun _ => no_adj_across_packets v hne _ _,fun _ => no_adj_across_packets v hne _ _⟩
    have hmatch : Matching (cloudGraph G k) B m ((splitPackets B v).map edgeOf) := by
      refine ⟨?_,pairwise_map_on edgeOf _ (split_nodup B v) (fun p hp q hq hn => hc p q hp hq hn)⟩
      intro e hm
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
      exact he p hp
    have h := (cloudValue_optimal G k B m).2 _ hmatch
    rwa [List.length_map] at h

def packetSideCount (B : Cut (Vertex n r s)) (v : Fin n) (p : Fin r) (b : Bool) : Nat :=
  ((List.finRange s).filter fun j => B ⟨v,p,j⟩ == b).length

def cloudSideCount (B : Cut (Vertex n r s)) (v : Fin n) (b : Bool) : Nat :=
  ((List.finRange r).map fun p => packetSideCount B v p b).sum

theorem packet_side_bound (B : Cut (Vertex n r s)) (v : Fin n) (p : Fin r) (b : Bool) :
    packetSideCount B v p b≤s := by
  have h := List.length_filter_le (fun j : Fin s => B ⟨v,p,j⟩ == b) (List.finRange s)
  simpa [packetSideCount] using h

theorem packet_empty_or_classified (B : Cut (Vertex n r s)) (v : Fin n) (p : Fin r) (b : Bool)
    (hne : ¬ Full B v p b) (hns : ¬ Split B v p) : packetSideCount B v p b=0 := by
  classical
  have ho : ∃ j : Fin s,B ⟨v,p,j⟩≠b := by
    by_cases he : ∃ j : Fin s,B ⟨v,p,j⟩≠b
    · exact he
    · exfalso; apply hne
      intro j
      by_cases hh : B ⟨v,p,j⟩=b
      · exact hh
      · exact False.elim (he ⟨j,hh⟩)
  obtain ⟨j,hj⟩ := ho
  have hz : ∀ t : Fin s,B ⟨v,p,t⟩≠b := by
    intro t ht
    apply hns
    cases b
    · have hh : B ⟨v,p,j⟩=true := by cases h : B ⟨v,p,j⟩ <;> simp_all
      exact ⟨⟨j,hh⟩,t,ht⟩
    · have hh : B ⟨v,p,j⟩=false := by cases h : B ⟨v,p,j⟩ <;> simp_all
      exact ⟨⟨t,ht⟩,j,hh⟩
  unfold packetSideCount
  have he : ((List.finRange s).filter fun j => B ⟨v,p,j⟩ == b)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    exact hz t (beq_iff_eq.mp (List.mem_filter.mp ht).2)
  rw [he]
  rfl

theorem sum_indicator_filter {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] (q : Nat) :
    (l.map (fun a => if P a then q else 0)).sum=(l.filter (fun a => decide (P a))).length*q := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a
    · simp [h,ih,Nat.add_mul,Nat.add_comm]
    · simp [h,ih]

/-- Coarse but sufficient counting: vertices on one side lie only
in full packets of that side or split packets. -/
theorem cloud_side_bound (B : Cut (Vertex n r s)) (v : Fin n) (b : Bool) :
    cloudSideCount B v b≤s*((fullPackets B v b).length+(splitPackets B v).length) := by
  classical
  have h : ∀ p : Fin r,packetSideCount B v p b≤
      (if Full B v p b then s else 0)+(if Split B v p then s else 0) := by
    intro p
    by_cases hf : Full B v p b
    · simp [hf]; have hh := packet_side_bound B v p b; omega
    · by_cases hs : Split B v p
      · simpa [hf,hs] using packet_side_bound B v p b
      · rw [packet_empty_or_classified B v p b hf hs]; simp
  unfold cloudSideCount
  have hh := sum_map_le (List.finRange r) _ _ (fun p _ => h p)
  rw [sum_map_add,sum_indicator_filter,sum_indicator_filter] at hh
  change _≤(fullPackets B v b).length*s+(splitPackets B v).length*s at hh
  rw [Nat.mul_add,Nat.mul_comm s (fullPackets B v b).length,Nat.mul_comm s (splitPackets B v).length]
  exact hh

/-- A side with at least s(w+s) vertices and at most w split packets
has at least s wholly available packets. -/
theorem enough_full (G : Graph (Fin n)) (k : Nat) (B : Cut (Vertex n r s))
    (m : Mode) (v : Fin n) (b : Bool) (hs : 0<s) {w : Nat}
    (hw : cloudValue G k B m≤w) (h : s*(w+s)≤cloudSideCount B v b) :
    s≤(fullPackets B v b).length := by
  have hh := Nat.le_trans h (cloud_side_bound B v b)
  have he := Nat.le_of_mul_le_mul_left hh hs
  have hb := Nat.le_trans (split_packet_bound G k B v m) hw
  omega

theorem get_of_nodup_inj {α : Type} {l : List α} (h : l.Nodup)
    {i j : Nat} {hi : i<l.length} {hj : j<l.length}
    (he : l[i]=l[j]) : i=j := by
  have hp := List.pairwise_iff_getElem.mp h
  by_cases hlt : i<j
  · exact False.elim (hp i j hi hj hlt he)
  · by_cases hlt' : j<i
    · exact False.elim (hp j i hj hi hlt' he.symm)
    · omega

/-- The distinct full packets required in the lifting lemma are
actually chosen from the finite enumerated packet sets. -/
noncomputable def choice_of_full (A : Cut (Fin n)) (B : Cut (Vertex n r s))
    (h : ∀ v,s≤(fullPackets B v (A v)).length) : PacketChoice A B where
  packet v j := (fullPackets B v (A v))[j.val]'(Nat.lt_of_lt_of_le j.isLt (h v))
  distinct v _j _t hn he := hn (Fin.ext (get_of_nodup_inj (full_nodup B v (A v)) he))
  side _v _j t := (mem_fullPackets.mp (List.getElem_mem _)) t

/-- The explicit polynomial-size packet count from the manuscript
gives the required availability from a one-third cloud-side bound. -/
theorem manuscript_packet_bound (G : Graph (Fin n)) (k : Nat)
    (B : Cut (Vertex n r s)) (A : Cut (Fin n)) (m : Mode)
    (hs : 0<s) (hr : r=6*(s*n+s))
    (hw : cloudValue G k B m≤s*n)
    (h : ∀ v,s*r≤3*cloudSideCount B v (A v)) :
    Nonempty (PacketChoice A B) := by
  have he (v : Fin n) : s*(s*n+s)≤cloudSideCount B v (A v) := by
    have hh := h v
    have hp : s*r=6*(s*(s*n+s)) := by rw [hr,← Nat.mul_assoc,Nat.mul_comm s 6,Nat.mul_assoc]
    rw [hp] at hh
    omega
  exact ⟨choice_of_full A B (fun v => enough_full G k B m v (A v) hs hw (he v))⟩

#print axioms split_packet_bound
#print axioms manuscript_packet_bound
end AffineWidth
