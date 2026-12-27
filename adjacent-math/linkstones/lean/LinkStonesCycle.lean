import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Fin.Basic

namespace LinkStonesCycle
set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- At a nonempty played position U is the unoccupied part. A legal move
selects at least one vertex, all of whose selected vertices were already
adjacent to an occupied vertex. -/
def Legal (G : SimpleGraph V) (U M : Finset V) : Prop :=
  M.Nonempty ∧ M ⊆ U ∧ ∀ x ∈ M, ∃ y ∉ U, G.Adj x y

theorem smaller {G : SimpleGraph V} {U M : Finset V} (h : Legal G U M) :
    (U \ M).card < U.card := by
  obtain ⟨x,hx⟩ := h.1
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
  intro he
  have h' : x ∈ U \ M := he.symm ▸ h.2.1 hx
  exact (Finset.mem_sdiff.mp h').2 hx

/-- Well-founded normal-play semantics for the exact legal moves. -/
def Win (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∃ M : Finset V, ∃ _h : Legal G U M, ¬ Win G (U \ M)
termination_by U.card
decreasing_by exact smaller _h

theorem win_iff {G : SimpleGraph V} {U : Finset V} :
    Win G U ↔ ∃ M, Legal G U M ∧ ¬ Win G (U \ M) := by
  rw [Win]
  simp only [exists_prop]

private theorem map_mem (e : Equiv.Perm V) (S : Finset V) (x : V) :
    e x ∈ S.map e.toEmbedding ↔ x ∈ S := by simp

private theorem map_diff (e : Equiv.Perm V) (U M : Finset V) :
    (U \ M).map e.toEmbedding = U.map e.toEmbedding \ M.map e.toEmbedding := by
  ext z
  obtain ⟨x,rfl⟩ := e.surjective z
  simp only [map_mem,Finset.mem_sdiff]

private theorem legal_map (G : SimpleGraph V) (e : Equiv.Perm V)
    (he : ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y) (U M : Finset V) :
    Legal G (U.map e.toEmbedding) (M.map e.toEmbedding) ↔ Legal G U M := by
  constructor
  · rintro ⟨⟨z,hz⟩,hsub,hm⟩
    obtain ⟨x,rfl⟩ := e.surjective z
    refine ⟨⟨x,(map_mem e M x).mp hz⟩, ?_, ?_⟩
    · intro y hy
      exact (map_mem e U y).mp (hsub ((map_mem e M y).mpr hy))
    · intro y hy
      obtain ⟨w,hw,hwy⟩ := hm (e y) ((map_mem e M y).mpr hy)
      obtain ⟨v,rfl⟩ := e.surjective w
      exact ⟨v,fun h => hw ((map_mem e U v).mpr h),(he _ _).mp hwy⟩
  · rintro ⟨⟨x,hx⟩,hsub,hm⟩
    refine ⟨⟨e x,(map_mem e M x).mpr hx⟩, ?_, ?_⟩
    · intro w hw
      obtain ⟨y,rfl⟩ := e.surjective w
      exact (map_mem e U y).mpr (hsub ((map_mem e M y).mp hw))
    · intro w hw
      obtain ⟨y,rfl⟩ := e.surjective w
      obtain ⟨v,hv,he'⟩ := hm y ((map_mem e M y).mp hw)
      exact ⟨e v,fun h => hv ((map_mem e U v).mp h),(he _ _).mpr he'⟩

private theorem map_back (e : Equiv.Perm V) (S : Finset V) :
    (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
  ext x
  simp

theorem win_map (G : SimpleGraph V) (e : Equiv.Perm V)
    (he : ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y) (U : Finset V) :
    Win G (U.map e.toEmbedding) ↔ Win G U := by
  induction hU : U.card using Nat.strongRecOn generalizing U with
  | ind n ih =>
    rw [win_iff,win_iff]
    constructor
    · rintro ⟨N,hN,hw⟩
      let M := N.map e.symm.toEmbedding
      have hM' : M.map e.toEmbedding=N := map_back e N
      rw [← hM'] at hN hw
      have hM := (legal_map G e he U M).mp hN
      have hcard : (U \ M).card < n := by rw [← hU]; exact smaller hM
      have hh := ih (U \ M).card hcard (U \ M) rfl
      exact ⟨M,hM,fun h => hw (map_diff e U M ▸ hh.mpr h)⟩
    · rintro ⟨M,hM,hw⟩
      have hcard : (U \ M).card < n := by rw [← hU]; exact smaller hM
      have hh := ih (U \ M).card hcard (U \ M) rfl
      refine ⟨M.map e.toEmbedding,(legal_map G e he U M).mpr hM,?_⟩
      exact fun h => hw (hh.mp ((map_diff e U M).symm ▸ h))

abbrev Cv (n : Nat) := Fin (n+3)

def cycleGraph (n : Nat) : SimpleGraph (Cv n) where
  Adj a b := a+1=b ∨ b+1=a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro a h
    have ha : a + (1 : Cv n) ≠ a := by
      intro ha
      have hh : (1 : Cv n) = 0 := add_left_cancel (ha.trans (add_zero a).symm)
      have hv := congrArg (fun z : Cv n => z.val) hh
      simp at hv
    exact h.elim ha ha⟩

def rotate (a : Cv n) : Equiv.Perm (Cv n) where
  toFun x := x+a
  invFun x := x-a
  left_inv x := add_sub_cancel_right x a
  right_inv x := sub_add_cancel x a

theorem rotate_adj (a x y : Cv n) :
    (cycleGraph n).Adj (rotate a x) (rotate a y) ↔ (cycleGraph n).Adj x y := by
  change ((x+a)+1=y+a ∨ (y+a)+1=x+a) ↔ (x+1=y ∨ y+1=x)
  rw [add_right_comm x a 1,add_right_comm y a 1,add_right_cancel_iff,add_right_cancel_iff]


def arc (n l h : Nat) : Finset (Cv n) :=
  Finset.univ.filter fun x => l ≤ x.val ∧ x.val < h

@[simp] theorem mem_arc (n l h : Nat) (x : Cv n) :
    x ∈ arc n l h ↔ l ≤ x.val ∧ x.val < h := by simp [arc]

private theorem cycle_step (x : Cv n) : (x+1).val = (x.val+1)%(n+3) := by
  rw [Fin.val_add]
  rfl

private theorem black_iff {n l h : Nat} (hl : 1 ≤ l) (hh : h ≤ n+3)
    {x : Cv n} (hx : x∈arc n l h) :
    (∃ y ∉ arc n l h, (cycleGraph n).Adj x y) ↔ x.val=l ∨ x.val+1=h := by
  obtain ⟨hxl,hxh⟩ := (mem_arc n l h x).mp hx
  constructor
  · rintro ⟨y,hy,hadj⟩
    have hn : ¬ (l ≤ y.val ∧ y.val<h) := fun hw => hy ((mem_arc _ _ _ _).mpr hw)
    rcases hadj with hadj | hadj
    · have yval : y.val = (x.val+1)%(n+3) := by rw [← hadj,cycle_step]
      right
      by_cases hw : x.val+1 < n+3
      · rw [Nat.mod_eq_of_lt hw] at yval
        omega
      · have := x.isLt
        omega
    · have xval : x.val = (y.val+1)%(n+3) := by rw [← hadj,cycle_step]
      left
      by_cases hw : y.val+1 < n+3
      · rw [Nat.mod_eq_of_lt hw] at xval
        omega
      · have hylt := y.isLt
        have hv : y.val+1=n+3 := by omega
        rw [hv,Nat.mod_self] at xval
        omega
  · rintro (hleft | hright)
    · let y : Cv n := ⟨l-1,by omega⟩
      refine ⟨y,?_,.inr ?_⟩
      · intro hy
        have hb := ((mem_arc _ _ _ _).mp hy).1
        change l≤l-1 at hb
        omega
      · apply Fin.ext
        have hm : l-1+1 < n+3 := by omega
        rw [cycle_step]
        change (l-1+1)%(n+3)=x.val
        rw [Nat.mod_eq_of_lt hm]
        omega
    · refine ⟨x+1,?_,.inl rfl⟩
      intro hy
      have hb := (mem_arc _ _ _ _).mp hy
      rw [cycle_step,hright] at hb
      by_cases hsmall : h < n+3
      · rw [Nat.mod_eq_of_lt hsmall] at hb
        omega
      · have hv : h=n+3 := by omega
        rw [hv,Nat.mod_self] at hb
        omega

private theorem arc_remove_left {n l h : Nat} (hfit : h≤n+3) (hne : l<h) :
    arc n l h \ {⟨l,by omega⟩} = arc n (l+1) h := by
  ext x
  simp only [Finset.mem_sdiff,mem_arc,Finset.mem_singleton,Fin.ext_iff]
  omega

private theorem arc_remove_right {n l h : Nat} (hfit : h≤n+3) (hne : l<h) :
    arc n l h \ {⟨h-1,by omega⟩} = arc n l (h-1) := by
  ext x
  simp only [Finset.mem_sdiff,mem_arc,Finset.mem_singleton,Fin.ext_iff]
  omega

private theorem arc_remove_ends {n l h : Nat} (hfit : h≤n+3) (hne : l+1<h) :
    arc n l h \ {⟨l,by omega⟩,⟨h-1,by omega⟩} = arc n (l+1) (h-1) := by
  ext x
  simp only [Finset.mem_sdiff,mem_arc,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
  omega

private theorem legal_left {n l h : Nat} (hl : 1≤l) (hf : h≤n+3) (hne : l<h) :
    Legal (cycleGraph n) (arc n l h) {⟨l,by omega⟩} := by
  let a : Cv n := ⟨l,by omega⟩
  have ha : a∈arc n l h := (mem_arc _ _ _ _).mpr ⟨le_rfl,hne⟩
  change Legal (cycleGraph n) (arc n l h) {a}
  refine ⟨⟨a,by simp⟩,?_,?_⟩
  · intro x hx
    have hx' := Finset.mem_singleton.mp hx
    exact hx'.symm ▸ ha
  · intro x hx
    have hx' := Finset.mem_singleton.mp hx
    subst x
    exact (black_iff hl hf ha).mpr (.inl rfl)

private theorem legal_ends {n l h : Nat} (hl : 1≤l) (hf : h≤n+3) (hne : l+1<h) :
    Legal (cycleGraph n) (arc n l h) {⟨l,by omega⟩,⟨h-1,by omega⟩} := by
  let a : Cv n := ⟨l,by omega⟩
  let b : Cv n := ⟨h-1,by omega⟩
  have ha : a∈arc n l h := (mem_arc _ _ _ _).mpr (show l≤l ∧ l<h by omega)
  have hb : b∈arc n l h := (mem_arc _ _ _ _).mpr
    (show l ≤ h-1 ∧ h-1<h by omega)
  change Legal (cycleGraph n) (arc n l h) {a,b}
  refine ⟨⟨a,by simp⟩,?_,?_⟩
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    exact hx.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with e|e
    · subst x
      exact (black_iff hl hf ha).mpr (.inl rfl)
    · subst x
      exact (black_iff hl hf hb).mpr (.inr (show h-1+1=h by omega))

private theorem endpoint_choices {n l h : Nat} (hl : 1≤l) (hf : h≤n+3)
    (M : Finset (Cv n)) (hm : Legal (cycleGraph n) (arc n l h) M) :
    ∃ l' h', 1≤l' ∧ l'≤h' ∧ h'≤n+3 ∧
      arc n l h \ M = arc n l' h' ∧
      ((1≤h-l ∧ h'-l'=h-l-1) ∨ (2≤h-l ∧ h'-l'=h-l-2)) := by
  obtain ⟨m,hmem⟩ := hm.1
  have hh : l<h := by have := (mem_arc _ _ _ _).mp (hm.2.1 hmem); omega
  let a : Cv n := ⟨l,by omega⟩
  let b : Cv n := ⟨h-1,by omega⟩
  have ends (x : Cv n) (hx : x∈M) : x=a ∨ x=b := by
    rcases (black_iff hl hf (hm.2.1 hx)).mp (hm.2.2 _ hx) with w|w
    · exact .inl (Fin.ext w)
    · exact .inr (Fin.ext (show x.val=h-1 by omega))
  by_cases ha : a∈M
  · by_cases hb : b∈M
    · by_cases he : a=b
      · have hM : M={a} := by
          ext x
          simp only [Finset.mem_singleton]
          exact ⟨fun hx => (ends x hx).elim id (fun q => q.trans he.symm),
            fun e => e.symm ▸ ha⟩
        exact ⟨l+1,h,by omega,by omega,hf,hM.symm ▸ arc_remove_left hf hh,.inl ⟨by omega,by omega⟩⟩
      · have hne : l+1<h := by
          by_contra e
          apply he
          apply Fin.ext
          change l=h-1
          omega
        have hM : M={a,b} := by
          ext x
          simp only [Finset.mem_insert,Finset.mem_singleton]
          exact ⟨ends x,fun h => h.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)⟩
        exact ⟨l+1,h-1,by omega,by omega,by omega,hM.symm ▸ arc_remove_ends hf hne,
          .inr ⟨by omega,by omega⟩⟩
    · have hM : M={a} := by
        ext x
        simp only [Finset.mem_singleton]
        refine ⟨?_,fun e => e.symm ▸ ha⟩
        intro hx
        rcases ends x hx with e|e
        · exact e
        · exact (hb (e ▸ hx)).elim
      exact ⟨l+1,h,by omega,by omega,hf,hM.symm ▸ arc_remove_left hf hh,.inl ⟨by omega,by omega⟩⟩
  · have hb : b∈M := by
      rcases ends m hmem with e|e
      · exact (ha (e ▸ hmem)).elim
      · exact e ▸ hmem
    have hM : M={b} := by
      ext x
      simp only [Finset.mem_singleton]
      refine ⟨?_,fun e => e.symm ▸ hb⟩
      intro hx
      rcases ends x hx with e|e
      · exact (ha (e ▸ hx)).elim
      · exact e
    exact ⟨l,h-1,hl,by omega,by omega,hM.symm ▸ arc_remove_right hf hh,.inl ⟨by omega,by omega⟩⟩


/-- Every actual unoccupied arc has the subtraction-game outcome. -/
theorem arc_win_iff {n l h : Nat} (hl : 1≤l) (hlh : l≤h) (hf : h≤n+3) :
    Win (cycleGraph n) (arc n l h) ↔ (h-l)%3 ≠ 0 := by
  have aux (m : Nat) : ∀ L H, 1≤L → L≤H → H≤n+3 → H-L=m →
      (Win (cycleGraph n) (arc n L H) ↔ m%3 ≠0) := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro L H hL hLH hH heq
      rw [win_iff]
      constructor
      · rintro ⟨M,hM,hW⟩ hz
        obtain ⟨L',H',hL',hLH',hH',hEq,hchange⟩ := endpoint_choices hL hH M hM
        have hlt : H'-L'<m := by rcases hchange with h|h <;> omega
        have hmod : (H'-L')%3≠0 := by rcases hchange with h|h <;> omega
        have hw := (ih (H'-L') hlt L' H' hL' hLH' hH' rfl).mpr hmod
        exact hW (hEq.symm ▸ hw)
      · intro hnz
        by_cases hm : m%3=1
        · have hne : L<H := by omega
          have hlt : H-(L+1)<m := by omega
          have hmod : (H-(L+1))%3=0 := by omega
          refine ⟨{⟨L,by omega⟩},legal_left hL hH hne,?_⟩
          rw [arc_remove_left hH hne]
          exact fun hw => (ih (H-(L+1)) hlt (L+1) H (by omega) (by omega) hH rfl).mp hw hmod
        · have hne : L+1<H := by omega
          have hlt : H-1-(L+1)<m := by omega
          have hmod : (H-1-(L+1))%3=0 := by omega
          refine ⟨{⟨L,by omega⟩,⟨H-1,by omega⟩},legal_ends hL hH hne,?_⟩
          rw [arc_remove_ends hH hne]
          exact fun hw =>
            (ih (H-1-(L+1)) hlt (L+1) (H-1) (by omega) (by omega) (by omega) rfl).mp hw hmod
  exact aux _ l h hl hlh hf rfl

theorem arc_card (n l h : Nat) (hf : h≤n+3) :
    (arc n l h).card = h-l := by
  let e : Fin (h-l) ↪ Cv n := ⟨fun t => ⟨l+t.val,by have := t.isLt; omega⟩,by
    intro t s h
    have hx := congrArg (fun x : Cv n => x.val) h
    change l+t.val=l+s.val at hx
    exact Fin.ext (by omega)⟩
  have he : arc n l h = (Finset.univ : Finset (Fin (h-l))).map e := by
    ext x
    rw [mem_arc,Finset.mem_map]
    constructor
    · rintro ⟨hl,hh⟩
      exact ⟨⟨x.val-l,by omega⟩,Finset.mem_univ _,Fin.ext (by change l+(x.val-l)=x.val; omega)⟩
    · rintro ⟨t,_,rfl⟩
      change l≤l+t.val ∧ l+t.val<h
      have ht := t.isLt
      omega
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem first_arc (a : Cv n) :
    (arc n 1 (n+3)).map (rotate a).toEmbedding = Finset.univ \ {a} := by
  ext x
  obtain ⟨y,rfl⟩ := (rotate a).surjective x
  simp only [map_mem,mem_arc,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_singleton]
  have hz : rotate a 0=a := by simp [rotate]
  have heq : rotate a y = a ↔ y=0 := by
    constructor
    · intro h
      exact (rotate a).injective (h.trans hz.symm)
    · intro h
      rw [h]
      exact hz
  rw [heq]
  constructor
  · intro h he
    subst y
    simp at h
  · intro h
    refine ⟨?_,y.isLt⟩
    have hy : y.val ≠ 0 := fun hh => h (Fin.ext hh)
    omega

/-- Actual reachable unoccupied positions, starting with the specified
first move rule. -/
inductive AfterOpening (n : Nat) : Finset (Cv n) → Prop
  | start (a : Cv n) : AfterOpening n (Finset.univ \ {a})
  | step {U M} : AfterOpening n U → Legal (cycleGraph n) U M → AfterOpening n (U \ M)

theorem reachable_is_arc {n : Nat} {U : Finset (Cv n)} (h : AfterOpening n U) :
    ∃ a l h, 1≤l ∧ l≤h ∧ h≤n+3 ∧ U = (arc n l h).map (rotate a).toEmbedding := by
  induction h with
  | start a => exact ⟨a,1,n+3,by omega,by omega,le_rfl,(first_arc a).symm⟩
  | @step U M hu hm ih =>
    obtain ⟨a,l,h,hl,hlh,hf,hU⟩ := ih
    let e := rotate a
    let N := M.map e.symm.toEmbedding
    have hN : N.map e.toEmbedding=M := map_back e M
    have hm' : Legal (cycleGraph n) (arc n l h) N := by
      apply (legal_map _ e (rotate_adj a) _ _).mp
      rwa [← hU,hN]
    obtain ⟨l',h',hl',hlh',hf',hs,_⟩ := endpoint_choices hl hf N hm'
    refine ⟨a,l',h',hl',hlh',hf',?_⟩
    rw [← hs,map_diff,← hU,hN]

/-- Complete winning/losing classification for every reachable position
after the opening on an arbitrary cycle graph. -/
theorem reachable_win_iff {n : Nat} {U : Finset (Cv n)} (h : AfterOpening n U) :
    Win (cycleGraph n) U ↔ U.card%3 ≠ 0 := by
  obtain ⟨a,l,h,hl,hlh,hf,hU⟩ := reachable_is_arc h
  rw [hU,Finset.card_map,arc_card _ _ _ hf,win_map _ _ (rotate_adj a)]
  exact arc_win_iff hl hlh hf

def FirstWins (n : Nat) : Prop :=
  ∃ a : Cv n, ¬ Win (cycleGraph n) (Finset.univ \ {a})

/-- A cycle of order n+3 is a first-player win exactly at order 1 mod 3. -/
theorem first_wins_iff (n : Nat) : FirstWins n ↔ (n+3)%3=1 := by
  have hw (a : Cv n) : Win (cycleGraph n) (Finset.univ \ {a}) ↔ (n+2)%3≠0 := by
    rw [← first_arc a,win_map _ _ (rotate_adj a),arc_win_iff (by omega) (by omega) le_rfl]
    omega
  constructor
  · rintro ⟨a,ha⟩
    by_contra hn
    apply ha
    apply (hw a).mpr
    omega
  · intro h
    refine ⟨0,fun hd => ?_⟩
    exact (hw 0).mp hd (by omega)

#print axioms reachable_win_iff
#print axioms first_wins_iff

end LinkStonesCycle
