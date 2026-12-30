import Cores.ClubTree

/-! # Branch obstruction and countable distributivity -/
namespace Cano.Stationary
open Std Classical
noncomputable section
universe u
variable {I : Type u} [LE I] [LT I] [IsLinearOrder I] [LawfulOrderLT I]
variable {U : Stationary I}

def Level (U : Stationary I) (i : I) (p : U.Node) := p.len = U.next i

theorem limit_long {i} (lim : ¬IsStep U.toOrdinalBase i)
    (s : ∀ j, j < i → U.Node) (hs : ∀ j h, Level U j (s j h)) {p : U.Node}
    (hp : ∀ j h, Ext p (s j h)) : i < p.len := by
  have le : i ≤ p.len := by
    apply not_lt.mp
    intro lt
    have h := (hp _ lt).1
    rw [hs p.len lt] at h
    exact not_lt_of_ge h (U.lt_next p.len)
  exact lt_of_le_of_ne le (fun eq => lim (eq.symm ▸ p.step))

theorem limit_node {i} (lim : ¬IsStep U.toOrdinalBase i)
    (s : ∀ j, j < i → U.Node) (hs : ∀ j h, Level U j (s j h)) (p : U.Node)
    (hp : ∀ j h, Ext p (s j h)) :
    ∃ q, Level U i q ∧ ∀ r, (∀ j h, Ext r (s j h)) → Ext r q := by
  have lt := limit_long lim s hs hp
  have step : IsStep U.toOrdinalBase (U.next i) := .inr ⟨_,rfl⟩
  have le := (U.succ _ _).mpr lt
  refine ⟨cut p _ step le,rfl,?_⟩
  intro r hr
  have lt' := limit_long lim s hs hr
  have eq (j) (hj : j < i) : r.data j = p.data j := by
    have hj' : j < (s j hj).len := by rw [hs j hj]; exact U.lt_next j
    exact ((hr j hj).2 _ hj').trans ((hp j hj).2 _ hj').symm
  refine ⟨(U.succ _ _).mpr lt',?_⟩
  intro x hx
  apply Eq.trans _ ((cut_ext p step le).2 x hx)
  rcases le_iff_lt_or_eq.mp (U.lt_next_iff.mp hx) with lo|e
  · exact eq x lo
  · subst x; exact forced_limit eq lim (r.valid i lt') (p.valid i lt)

theorem no_branch (U : Stationary I) :
    ¬∃ f : I → U.Node, (∀ i, Level U i (f i)) ∧ ∀ i j, i < j → Ext (f j) (f i) := by
  rintro ⟨p,hp,path⟩
  let f := fun i => ((p i).data i).1
  have lo (i) : i < (p i).len := by rw [hp i]; exact U.lt_next _
  have inc (i j) (lt : i < j) : f i < f j := by
    have h := ((p j).valid j (lo j)).2.1 i lt
    rwa [(path i j lt).2 i (lo i)] at h
  have infl (i) : i ≤ f i := by
    induction i using U.wf.induction with
    | h i ih =>
      apply not_lt.mp
      intro lt
      exact not_lt_of_ge (ih _ lt) (inc _ _ lt)
  obtain ⟨δ,out,lim,closed⟩ := U.cost f
  apply out
  have v := (p δ).valid δ (lo δ)
  have le : f δ ≤ δ := by
    apply not_lt.mp
    intro gt
    obtain ⟨j,hj,hi⟩ := (v.2.2.2 lim).2 _ gt
    rw [(path j δ hj).2 j (lo j)] at hi
    exact not_lt_of_ge (le_of_lt (closed j hj)) hi
  have mem : U.S (f δ) := v.1
  rwa [le_antisymm le (infl δ)] at mem

theorem append_exists (U : Stationary I) {s : Nat → U.Node}
    (inc : ∀ n, Ext (s (n+1)) (s n)) {δ}
    (ds : U.S δ) (under : ∀ n i, i < (s n).len → ((s n).data i).1 < δ)
    (cof : ∀ a, a < δ → ∃ n i, i < (s n).len ∧ a < ((s n).data i).1)
    (pos : ∃ a, a < δ) :
    ∃ t, ∀ n, Ext t (s n) := by
  have path (n m : Nat) (h : n ≤ m) : Ext (s m) (s n) := by
    induction h with
    | refl => exact reflexive _
    | step _ ih => exact transitive (inc _) ih
  have later (n) : ∃ m, (s n).len < (s m).len := by
    rcases (s n).step with z|⟨j,e⟩
    · obtain ⟨a,ha⟩ := pos
      obtain ⟨m,i,hi,_⟩ := cof _ ha
      exact ⟨m,by rw [z];exact lt_of_le_of_lt (U.bot _) hi⟩
    have h : j < (s n).len := by rw [e];exact U.lt_next _
    obtain ⟨m,i,hi,gt⟩ := cof _ (under n j h)
    refine ⟨m,not_le.mp ?_⟩
    intro small
    have sub := shorter (path m (max n m) (Nat.le_max_right ..))
      (path n (max n m) (Nat.le_max_left ..)) small
    rw [←sub.2 i hi] at gt
    have le : i ≤ j := U.lt_next_iff.mp (by rw [←e];exact lt_of_lt_of_le hi small)
    rcases le_iff_lt_or_eq.mp le with lt|rfl
    · exact not_lt_of_ge (le_of_lt (((s n).valid j h).2.1 _ lt)) gt
    · exact lt_irrefl gt
  obtain ⟨a,ha⟩ := U.bound (fun n => (s n).len)
  obtain ⟨l,upper,min⟩ := U.minimum (fun l => ∀ n, (s n).len ≤ l)
    ⟨a,fun n => le_of_lt (ha n)⟩
  have cover (i) (hi : i < l) : ∃ n, i < (s n).len := by
    apply Classical.byContradiction
    intro hn
    exact min i hi (fun n => not_lt.mp (fun lt => hn ⟨n,lt⟩))
  have strict (n) : (s n).len < l := by
    obtain ⟨m,hm⟩ := later n
    exact lt_of_lt_of_le hm (upper m)
  have limit : ¬IsStep U.toOrdinalBase l := by
    rintro (e|⟨j,e⟩)
    · exact not_lt_of_ge (U.bot _) (show (s 0).len < U.zero by rw [←e];exact strict 0)
    obtain ⟨n,hn⟩ := cover j (by rw [e];exact U.lt_next _)
    exact not_lt_of_ge (U.lt_next_iff.mp (by rw [←e];exact strict n)) hn
  let u : I → U.Entry := fun i =>
    if h : i < l then (s (cover i h).choose).data i else U.blank
  have agree (n i) (h : i < (s n).len) : u i = (s n).data i := by
    have hi := lt_of_lt_of_le h (upper n)
    let m := (cover i hi).choose
    have hm : i < (s m).len := (cover i hi).choose_spec
    simp only [u,dite_eq_left hi]
    exact ((path m (max n m) (Nat.le_max_right ..)).2 _ hm).symm.trans
      ((path n (max n m) (Nat.le_max_left ..)).2 _ h)
  have valid (i) (h : i < l) : U.EntryOK u i (u i) := by
    obtain ⟨n,hn⟩ := cover i h
    exact transfer (fun j hj => (agree n j (lt_trans hj hn)).symm) (agree n i hn).symm
      ((s n).valid i hn)
  have endOK : U.EntryOK u l (δ,fun _ => false) := by
    refine ⟨ds,?_,fun bad => False.elim (limit bad),fun _ => ⟨rfl,?_⟩⟩
    · intro j hj
      obtain ⟨n,h⟩ := cover j hj
      rw [agree n _ h]
      exact under n j h
    · intro b hb
      obtain ⟨n,i,h,gt⟩ := cof b hb
      exact ⟨i,lt_of_lt_of_le h (upper n),by rw [agree _ _ h];exact gt⟩
  refine ⟨close u l valid _ endOK,fun n => ⟨le_trans (upper n) (le_of_lt (U.lt_next l)),?_⟩⟩
  intro i hi
  exact (ite_eq_left (lt_of_lt_of_le hi (upper n))).trans (agree n i hi)

end
end Cano.Stationary

namespace Cano.Stationary
open Std Classical
noncomputable section
universe u
variable {I : Type u} [LE I] [LT I] [IsLinearOrder I] [LawfulOrderLT I]
variable {U : Stationary I}

/-- The countable model can be replaced by the explicit hull of
finite plays. Each extension function is fixed before choosing δ. -/
theorem hull (p : U.Node) (D : Nat → U.Node → Prop)
    (dense : ∀ n q, ∃ t, Ext t q ∧ D n t) :
    ∃ (Good : U.Node → Prop) (Above : Nat → U.Node → Prop), Good p ∧
      (∀ n s, Good s → ∃ t, Good t ∧ Ext t s ∧ D n t ∧ Above n t) ∧
      (∀ s : Nat → U.Node, (∀ n, Good (s n)) → (∀ n, Ext (s (n+1)) (s n)) →
        (∀ n, Above n (s (n+1))) → ∃ t, ∀ n, Ext t (s n)) := by
  have move (q : U.Node) (n : Nat) (b : I) :
      ∃ t, Ext t q ∧ D n t ∧ ∃ i, i < t.len ∧ b < (t.data i).1 := by
    obtain ⟨z,hz⟩ := U.large b
    obtain ⟨t,ht,hit⟩ := dense n (child q z)
    have hi : q.len < (child q z).len := U.lt_next _
    refine ⟨t,transitive ht (child_ext ..),hit,q.len,lt_of_lt_of_le hi ht.1,?_⟩
    rw [ht.2 q.len hi,last_child]
    exact lt_trans hz (U.newHeight _ _ _).2.2
  let run : List (Nat × I) → U.Node :=
    List.rec p (fun x _ s => (move s x.1 x.2).choose)
  let top := fun (s : U.Node) => U.high s.data s.len
  obtain ⟨δ,ds,lim,closed⟩ := U.stat (fun l => top (run l))
  have pos := lt_of_le_of_ne (U.bot δ) (Ne.symm (U.nonzero lim))
  obtain ⟨e,inj⟩ := U.count δ
  let point := fun n => if h : ∃ a, e a = n then h.choose else
    (⟨U.zero,pos⟩ : {a : I // a < δ})
  have onto (a : {a : I // a < δ}) : point (e a) = a := by
    have h : ∃ b, e b = e a := ⟨a,rfl⟩
    simp only [point,dite_eq_left h,inj h.choose_spec]
  let Good := fun s => ∃ l : List (Nat × I), (∀ x, x ∈ l → x.2 < δ) ∧ s = run l
  let Above := fun n (s : U.Node) => ∃ i, i < s.len ∧ (point n).val < (s.data i).1
  refine ⟨Good,Above,⟨[],by simp,rfl⟩,?_,?_⟩
  · rintro n _ ⟨l,hl,rfl⟩
    refine ⟨_,⟨(n,(point n).val)::l,?_,rfl⟩,(move (run l) n (point n).val).choose_spec⟩
    intro x hx
    rcases List.mem_cons.mp hx with eq|h
    · subst x; exact (point n).property
    · exact hl x h
  · intro s hs inc high
    apply append_exists U inc ds _ _ ⟨_,pos⟩
    · intro n i hi
      obtain ⟨l,hl,eq⟩ := hs n
      have bound : top (s n) < δ := by rw [eq];exact closed l hl
      exact lt_of_le_of_lt (high_bound _ i hi) bound
    · intro a ha
      let y : {a : I // a < δ} := ⟨a,ha⟩
      obtain ⟨i,hi,gt⟩ := high (e y)
      rw [onto y] at gt
      exact ⟨_,i,hi,gt⟩
end
end Cano.Stationary
