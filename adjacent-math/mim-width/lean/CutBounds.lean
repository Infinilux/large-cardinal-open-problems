import PacketBounds

namespace AffineWidth

variable {n r s : Nat} {G : Graph (Fin n)} {k : Nat}

theorem layer_left_bound {B : Cut (Vertex n r s)} {m : Mode}
    {M : List (Edge (Vertex n r s))}
    (h : Matching (cloudGraph G k) B m M)
    (hd : ∀ e∈M,∀ f∈M,Compatible (cloudGraph G k) m e f → e.1.layer≠f.1.layer) :
    M.length≤s := by
  have hn := pairwise_map_on (fun e : Edge (Vertex n r s) => e.1.layer) M h.2 hd
  have hs : M.map (fun e => e.1.layer) ⊆ List.finRange s := fun a _ => List.mem_finRange a
  have hn' : (M.map (fun e => e.1.layer)).Nodup := hn
  have hh := hn'.length_le_of_subset hs
  simpa using hh

theorem vertex_ext {a b : Vertex n r s} (h1 : a.cloud=b.cloud)
    (h2 : a.packet=b.packet) (h3 : a.layer=b.layer) : a=b := by
  cases a; cases b; simp_all

/-- A cut isolating part of one packet has at most s edges, since
the left endpoints themselves lie in one packet of size s. -/
theorem isolate_packet {B : Cut (Vertex n r s)} {m : Mode}
    (v : Fin n) (p : Fin r)
    (hB : ∀ x,B x=true → x.cloud=v ∧ x.packet=p) :
    cloudValue G k B m≤s := by
  obtain ⟨M,hM,hLen⟩ := (cloudValue_optimal G k B m).1
  rw [← hLen]
  apply layer_left_bound hM
  intro e he f hf hc hsame
  have he' := hB e.1 (hM.1 e he).1
  have hf' := hB f.1 (hM.1 f hf).1
  have heq : e.1=f.1 := vertex_ext (he'.1.trans hf'.1.symm) (he'.2.trans hf'.2.symm) hsame
  exact hc.1 (heq.symm ▸ (hM.1 f hf).2.2)

/-- If every left-side vertex is in one cloud and its entire packet
is on the left, all crossing edges are horizontal. -/
theorem isolate_packets_horizontal {B : Cut (Vertex n r s)} {v : Fin n}
    (hB : ∀ x,B x=true → x.cloud=v ∧ Full B v x.packet true)
    {e : Edge (Vertex n r s)} (he : Cross (cloudGraph G k) B e) :
    e.1.layer=e.2.layer ∧ (layerGraph G k e.1.layer).adj e.1.cloud e.2.cloud := by
  rcases he.2.2 with h|h
  · have hf := hB e.1 he.1
    have h1 := hf.2 e.2.layer
    have hh : (⟨v,e.1.packet,e.2.layer⟩ : Vertex n r s)=e.2 :=
      vertex_ext (hf.1.symm.trans h.1) h.2.1 rfl
    rw [hh,he.2.1] at h1
    contradiction
  · exact h

/-- A cut isolating whole packets from one cloud has at most one
matched edge per layer, because each layer has identical cross
neighbourhoods within a cloud. -/
theorem isolate_packets {B : Cut (Vertex n r s)} {m : Mode} (v : Fin n)
    (hB : ∀ x,B x=true → x.cloud=v ∧ Full B v x.packet true) :
    cloudValue G k B m≤s := by
  obtain ⟨M,hM,hLen⟩ := (cloudValue_optimal G k B m).1
  rw [← hLen]
  apply layer_left_bound hM
  intro e he f hf hc hsame
  have hf' := isolate_packets_horizontal hB (hM.1 f hf)
  have hcloud := (hB e.1 (hM.1 e he).1).1.trans (hB f.1 (hM.1 f hf).1).1.symm
  apply hc.1
  exact .inr ⟨hsame.trans hf'.1,by rw [hsame,hcloud]; exact hf'.2⟩

inductive Kind where | mim | omim | Omim | sim
  deriving DecidableEq, Repr

noncomputable def measure (G : Graph (Fin n)) (A : Cut (Fin n)) : Kind → Nat
  | .mim => value G A mim
  | .omim => min (value G A upperLeft) (value G A upperRight)
  | .Omim => max (value G A upperLeft) (value G A upperRight)
  | .sim => value G A sim

noncomputable def cloudMeasure (G : Graph (Fin n)) (k : Nat) (B : Cut (Vertex n r s)) : Kind → Nat
  | .mim => cloudValue G k B mim
  | .omim => min (cloudValue G k B upperLeft) (cloudValue G k B upperRight)
  | .Omim => max (cloudValue G k B upperLeft) (cloudValue G k B upperRight)
  | .sim => cloudValue G k B sim

theorem affine_min (k l a b : Nat) : min (k*a+l) (k*b+l)=k*min a b+l := by
  by_cases h : a≤b
  · rw [Nat.min_eq_left h,Nat.min_eq_left (Nat.add_le_add_right (Nat.mul_le_mul_left k h) l)]
  · have hb : b≤a := by omega
    rw [Nat.min_eq_right hb,Nat.min_eq_right (Nat.add_le_add_right (Nat.mul_le_mul_left k hb) l)]

theorem affine_max (k l a b : Nat) : max (k*a+l) (k*b+l)=k*max a b+l := by
  by_cases h : a≤b
  · rw [Nat.max_eq_right h,Nat.max_eq_right (Nat.add_le_add_right (Nat.mul_le_mul_left k h) l)]
  · have hb : b≤a := by omega
    rw [Nat.max_eq_left hb,Nat.max_eq_left (Nat.add_le_add_right (Nat.mul_le_mul_left k hb) l)]

/-- Exact equality simultaneously for all four ordinary source
cut measures, including min/max of the one-sided measures. -/
theorem whole_measure_affine {A : Cut (Fin n)} (h : NontrivialCut A)
    (k l : Nat) (hr : k+l≤r) (t : Kind) :
    cloudMeasure G k (wholeCut (r:=r) (s:=k+l) A) t=k*measure G A t+l := by
  cases t
  · exact whole_cut_affine h k l hr
  · simp only [cloudMeasure,measure,whole_cut_affine h k l hr,affine_min]
  · simp only [cloudMeasure,measure,whole_cut_affine h k l hr,affine_max]
  · exact whole_cut_affine h k l hr

theorem lift_measure_bound {A : Cut (Fin n)} (h : NontrivialCut A)
    (k l : Nat) {B : Cut (Vertex n r (k+l))} (P : PacketChoice A B) (t : Kind) :
    k*measure G A t+l≤cloudMeasure G k B t := by
  cases t
  · exact lift_affine_bound h k l P
  · simp only [measure,cloudMeasure,← affine_min]
    exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (lift_affine_bound h k l P),
      Nat.le_trans (Nat.min_le_right _ _) (lift_affine_bound h k l P)⟩
  · simp only [measure,cloudMeasure,← affine_max]
    exact Nat.max_le.mpr ⟨Nat.le_trans (lift_affine_bound h k l P) (Nat.le_max_left _ _),
      Nat.le_trans (lift_affine_bound h k l P) (Nat.le_max_right _ _)⟩
  · exact lift_affine_bound h k l P

theorem split_measure_bound (G : Graph (Fin n)) (k : Nat) (B : Cut (Vertex n r s))
    (v : Fin n) (t : Kind) :
    (splitPackets B v).length≤cloudMeasure G k B t := by
  cases t
  · exact split_packet_bound G k B v _
  · exact Nat.le_min.mpr ⟨split_packet_bound G k B v _,split_packet_bound G k B v _⟩
  · exact Nat.le_trans (split_packet_bound G k B v upperLeft) (Nat.le_max_left _ _)
  · exact split_packet_bound G k B v _

theorem isolate_packet_measure {B : Cut (Vertex n r s)} (v : Fin n) (p : Fin r)
    (hB : ∀ x,B x=true → x.cloud=v ∧ x.packet=p) (t : Kind) :
    cloudMeasure G k B t≤s := by
  cases t
  · exact isolate_packet v p hB
  · exact Nat.le_trans (Nat.min_le_left _ _) (isolate_packet v p hB)
  · exact Nat.max_le.mpr ⟨isolate_packet v p hB,isolate_packet v p hB⟩
  · exact isolate_packet v p hB

theorem isolate_packets_measure {B : Cut (Vertex n r s)} (v : Fin n)
    (hB : ∀ x,B x=true → x.cloud=v ∧ Full B v x.packet true) (t : Kind) :
    cloudMeasure G k B t≤s := by
  cases t
  · exact isolate_packets v hB
  · exact Nat.le_trans (Nat.min_le_left _ _) (isolate_packets v hB)
  · exact Nat.max_le.mpr ⟨isolate_packets v hB,isolate_packets v hB⟩
  · exact isolate_packets v hB

/-- The paper's one-third size condition gives the lower affine
inequality even for omim/Omim, using the common split-packet bound. -/
theorem representative_cut_bound {A : Cut (Fin n)} (h : NontrivialCut A)
    (k l : Nat) {B : Cut (Vertex n r (k+l))} (t : Kind)
    (hs : 0<k+l) (hr : r=6*((k+l)*n+(k+l)))
    (hw : cloudMeasure G k B t≤(k+l)*n)
    (hsize : ∀ v,(k+l)*r≤3*cloudSideCount B v (A v)) :
    k*measure G A t+l≤cloudMeasure G k B t := by
  have hf (v : Fin n) : k+l≤(fullPackets B v (A v)).length := by
    have hcount := cloud_side_bound B v (A v)
    have hh := hsize v
    have hp : (k+l)*r=6*((k+l)*((k+l)*n+(k+l))) := by
      rw [hr,← Nat.mul_assoc,Nat.mul_comm (k+l) 6,Nat.mul_assoc]
    rw [hp] at hh
    have h1 : (k+l)*((k+l)*n+(k+l))≤cloudSideCount B v (A v) := by omega
    have h2 := Nat.le_of_mul_le_mul_left (Nat.le_trans h1 hcount) hs
    have h3 := Nat.le_trans (split_measure_bound G k B v t) hw
    omega
  exact lift_measure_bound h k l (choice_of_full A B hf) t

#print axioms whole_measure_affine
#print axioms representative_cut_bound
#print axioms isolate_packets_measure
end AffineWidth
