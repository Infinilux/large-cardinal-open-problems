import AscentUpperResources

namespace SimultaneousPatterns

def choiceCode (s : Split) : ChoiceCode := codeChoice s.1 s.2.1

def legal : List Bool → List Split → Prop
  | _, [] => True
  | s, (l,a,r)::cs =>
    s = l ++ a :: r ∧ legal (updateBits l a r) cs

def traceEnd : List Bool → List Split → List Bool
  | s, [] => s
  | _, (l,a,r)::cs => traceEnd (updateBits l a r) cs

theorem legal_LabelRun (s : List Bool) (cs : List Split) (h : legal s cs) :
    LabelRun s cs (traceEnd s cs) := by
  induction cs generalizing s with
  | nil => exact LabelRun.nil _
  | cons x xs ih =>
    rcases x with ⟨l,a,r⟩
    obtain ⟨he,hn⟩ := h
    subst s
    exact LabelRun.cons (ih _ hn)

theorem legal_codes_injective (s : List Bool) (cs ds : List Split)
    (hc : legal s cs) (hd : legal s ds)
    (he : cs.map choiceCode = ds.map choiceCode) : cs = ds := by
  induction cs generalizing s ds with
  | nil =>
    cases ds <;> simp at *
  | cons x xs ih =>
    cases ds with
    | nil => simp at he
    | cons y ys =>
      rcases x with ⟨l,a,r⟩
      rcases y with ⟨u,b,v⟩
      obtain ⟨hx,hxr⟩ := hc
      obtain ⟨hy,hyr⟩ := hd
      obtain ⟨hq,ht⟩ := List.cons.inj he
      have hxy := codeChoice_injective_at_label (hx.symm.trans hy) hq
      cases hxy
      rw [ih (updateBits l a r) ys hxr hyr ht]

def traces : Nat → List Bool → List (List Split)
  | 0, _ => [[]]
  | n+1, s =>
    (cuts s).flatMap (fun (l,a,r) =>
      (traces n (updateBits l a r)).map ((l,a,r) :: ·))

theorem traces_length (n : Nat) (s : List Bool) : (traces n s).length = walks step n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [traces, List.length_flatMap,walks,step,List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨l,a,r⟩ _
    simpa using ih (updateBits l a r)

theorem traces_legal (n : Nat) (s : List Bool) (cs : List Split) (h : cs ∈ traces n s) :
    legal s cs ∧ cs.length = n := by
  induction n generalizing s cs with
  | zero =>
    simp only [traces,List.mem_singleton] at h
    subst cs
    exact ⟨trivial,rfl⟩
  | succ n ih =>
    simp only [traces,List.mem_flatMap] at h
    obtain ⟨⟨l,a,r⟩,hm,hr⟩ := h
    obtain ⟨cs',hm',rfl⟩ := List.mem_map.mp hr
    obtain ⟨hx,hq⟩ := ih _ _ hm'
    exact ⟨⟨mem_cuts.mp hm,hx⟩, congrArg (·+1) hq⟩

theorem cuts_indices (s : List Bool) : (cuts s).map (·.1.length) = List.range s.length := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons,List.range_succ_eq_map,← ih]
    simp only [cuts,List.map_cons,List.map_map]
    rfl

theorem ListNodup_of_map {α β : Type} (f : α → β) {s : List α} (h : (s.map f).Nodup) :
    s.Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at h
  exact List.nodup_iff_pairwise_ne.mpr (h.imp (fun h e => h (congrArg f e)))

theorem cuts_nodup (s : List Bool) : (cuts s).Nodup :=
  ListNodup_of_map (·.1.length) (by rw [cuts_indices]; exact List.nodup_range)

theorem nodup_tagged_flatMap {α : Type} {vs : List α} {f : α → List (List α)}
    (hl : vs.Nodup) (hf : ∀ v, (f v).Nodup) :
    (vs.flatMap fun v => (f v).map (v :: ·)).Nodup := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have ⟨hn,ht⟩ := List.nodup_cons.mp hl
    simp only [List.flatMap_cons, List.nodup_iff_pairwise_ne, List.pairwise_append]
    refine ⟨?_, List.nodup_iff_pairwise_ne.mp (ih ht), ?_⟩
    · apply List.pairwise_map.mpr
      exact (List.nodup_iff_pairwise_ne.mp (hf v)).imp (fun h he => h (List.cons.inj he).2)
    · intro a ha b hb he
      obtain ⟨a',_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨w,hw,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨b',_,rfl⟩ := List.mem_map.mp hb
      exact hn ((List.cons.inj he).1.symm ▸ hw)

theorem traces_nodup (n : Nat) (s : List Bool) : (traces n s).Nodup := by
  induction n generalizing s with
  | zero => simp [traces]
  | succ n ih =>
    exact nodup_tagged_flatMap (cuts_nodup s)
      (fun u => ih (updateBits u.1 u.2.1 u.2.2))

theorem list_pairwise_of_custom {α : Type} {l : List α} {R S : α → α → Prop}
    (hr : l.Pairwise R) (hs : ∀ x ∈ l, ∀ y ∈ l, R x y → S x y) :
    l.Pairwise S := by
  induction hr with
  | nil => exact List.Pairwise.nil
  | @cons x xs h hr ih =>
    apply List.pairwise_cons.mpr
    exact ⟨fun y hy => hs x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy) (h y hy),
      ih (fun a ha b hb => hs a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩

def scripts (n : Nat) (s : List Bool) : List (List ChoiceCode) :=
  (traces n s).map (List.map choiceCode)

theorem scripts_length (n : Nat) (s : List Bool) : (scripts n s).length = walks step n s :=
  (List.length_map ..).trans (traces_length n s)

theorem scripts_nodup (n : Nat) (s : List Bool) : (scripts n s).Nodup := by
  unfold scripts
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply list_pairwise_of_custom (List.nodup_iff_pairwise_ne.mp (traces_nodup n s))
  intro x hx y hy hn he
  exact hn (legal_codes_injective s x y (traces_legal n s x hx).1 (traces_legal n s y hy).1 he)

structure ScriptPacket where
  shape : List Nat
  descents : List Nat
  erased : List Nat
  skipped : List Nat
  deriving DecidableEq

def packet : List ChoiceCode → ScriptPacket
  | [] => ⟨[],[],[],[]⟩
  | k::ks =>
    let q := packet ks
    match k with
    | .stay => ⟨0::q.shape,q.descents,q.erased,q.skipped⟩
    | .descend i => ⟨1::q.shape,i::q.descents,q.erased,q.skipped⟩
    | .riseSeen t => ⟨2::q.shape,q.descents,t::q.erased,q.skipped⟩
    | .riseUnseen t z => ⟨3::q.shape,q.descents,t::q.erased,z::q.skipped⟩

theorem packet_ext {p q : ScriptPacket} (h₁ : p.shape = q.shape) (h₂ : p.descents = q.descents)
    (h₃ : p.erased = q.erased) (h₄ : p.skipped = q.skipped) : p = q := by
  cases p; cases q
  simp_all

theorem packet_injective (xs ys : List ChoiceCode) (h : packet xs = packet ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases y <;> simp [packet] at h
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> simp [packet] at h
    | cons y ys =>
      cases x <;> cases y <;> simp [packet] at h
      · exact congrArg (ChoiceCode.stay :: ·) (ih _ (packet_ext h.1 h.2.1 h.2.2.1 h.2.2.2))
      · simp only [List.cons.injEq]
        exact ⟨congrArg ChoiceCode.descend h.2.1.1,
          ih _ (packet_ext h.1 h.2.1.2 h.2.2.1 h.2.2.2)⟩
      · simp only [List.cons.injEq]
        exact ⟨congrArg ChoiceCode.riseSeen h.2.2.1.1,
          ih _ (packet_ext h.1 h.2.1 h.2.2.1.2 h.2.2.2)⟩
      · simp only [List.cons.injEq]
        refine ⟨?_,ih _ (packet_ext h.1 h.2.1 h.2.2.1.2 h.2.2.2.2)⟩
        rw [h.2.2.1.1,h.2.2.2.1]


theorem packet_stats (cs : List Split) :
    let p := packet (cs.map choiceCode)
    let q := totalResources cs
    p.shape.length = cs.length ∧
      (∀ d ∈ p.shape, d < 4) ∧
      p.descents.length = q.descents ∧
      p.erased.length = q.risesToSeen + q.risesToUnseen ∧
      p.erased.sum = q.erasedExcess ∧
      p.skipped.length = q.risesToUnseen ∧
      p.skipped.sum = q.skippedZeros := by
  induction cs with
  | nil => simp [packet,totalResources]
  | cons c cs ih =>
    rcases c with ⟨l,a,r⟩
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := ih
    have hhead (a : Nat) (ha : a < 4) (d : Nat)
        (hd : d = a ∨ d ∈ (packet (cs.map choiceCode)).shape) : d < 4 := by
      rcases hd with rfl | hm
      · exact ha
      · exact h2 _ hm
    cases hr : l.any id <;> cases a <;>
      simp only [List.map_cons,choiceCode,codeChoice,hr,
        Bool.false_eq_true,ite_false,ite_true,packet,totalResources,resources,
        StepResources.add,List.length_cons,List.sum_cons,Nat.zero_add,List.mem_cons]
    all_goals
      exact ⟨by omega,
        hhead _ (by decide),
        by omega,by omega,by omega,by omega,by omega⟩

theorem packet_descent_bound (s : List Bool) (cs : List Split) (h : legal s cs) :
    ∀ d ∈ (packet (cs.map choiceCode)).descents, d < s.length := by
  induction cs generalizing s with
  | nil => simp [packet]
  | cons c cs ih =>
    rcases c with ⟨l,a,r⟩
    obtain ⟨rfl,ht⟩ := h
    have hx := ih _ ht
    have hle := step_size_bound _ _ (@cut_step l r a)
    cases ha : l.any id <;> cases a <;>
      simp only [List.map_cons,choiceCode,codeChoice,ha,
        Bool.false_eq_true,ite_false,ite_true,packet,List.mem_cons]
    · intro d hh
      rcases hh with rfl | hm
      · simp only [List.length_append,List.length_cons]
        omega
      · exact Nat.lt_of_lt_of_le (hx _ hm) hle
    all_goals
      intro d hd
      exact Nat.lt_of_lt_of_le (hx _ hd) hle

/-- Every compressed script has one lossless packet, with exactly the
length/sum/entry constraints needed for the sharp counting argument. -/
theorem script_packet_budget (n : Nat) (s : List Bool) (xs : List ChoiceCode)
    (h : xs ∈ scripts n s) :
    let p := packet xs
    let D := p.descents.length
    let B := p.skipped.length
    let E := p.erased.length - B
    p.shape.length = n ∧ (∀ d ∈ p.shape, d < 4) ∧
      (∀ d ∈ p.descents, d < s.length) ∧
      p.erased.sum ≤ s.length ∧ p.skipped.sum ≤ s.length * (D+1) ∧
      D ≤ E + 2*s.length ∧ D+B+E ≤ n := by
  obtain ⟨cs,hc,rfl⟩ := List.mem_map.mp h
  obtain ⟨hl,hn⟩ := traces_legal n s cs hc
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := packet_stats cs
  let q := totalResources cs
  let p := packet (cs.map choiceCode)
  let t := traceEnd s cs
  have hz := legal_LabelRun s cs hl
  obtain ⟨ha,hb,hd,he⟩ := run_resources hz
  change t.length + q.erasedExcess = s.length at ha
  change ones t + q.risesToSeen + q.erasedExcess = ones s + q.descents at hb
  change leadingZeros s + q.skippedZeros ≤ leadingZeros t + s.length*q.descents at hd
  change q.descents + q.risesToSeen + q.risesToUnseen ≤ cs.length at he
  have ht : ones t ≤ t.length := by have := ones_plus_nzeros t; omega
  have hlead := leading_le_len t
  change p.shape.length = n ∧ (∀ d ∈ p.shape, d < 4) ∧
      (∀ d ∈ p.descents, d < s.length) ∧
      p.erased.sum ≤ s.length ∧ p.skipped.sum ≤ s.length*(p.descents.length+1) ∧
      p.descents.length ≤ (p.erased.length-p.skipped.length)+2*s.length ∧
      p.descents.length+p.skipped.length+(p.erased.length-p.skipped.length) ≤ n
  change p.shape.length = cs.length at h1
  change p.descents.length = q.descents at h3
  change p.erased.length = q.risesToSeen+q.risesToUnseen at h4
  change p.erased.sum = q.erasedExcess at h5
  change p.skipped.length = q.risesToUnseen at h6
  change p.skipped.sum = q.skippedZeros at h7
  rw [h1,hn,h3,h4,h5,h6,h7,Nat.mul_add,Nat.mul_one]
  exact ⟨rfl,h2,packet_descent_bound _ _ hl,by omega,by omega,by omega,by omega⟩


theorem packet_shape_counts (xs : List ChoiceCode) :
    let p := packet xs
    p.shape.count 1 = p.descents.length ∧
    p.shape.count 2 = p.erased.length - p.skipped.length ∧
    p.shape.count 3 = p.skipped.length := by
  induction xs with
  | nil => simp [packet]
  | cons x xs ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    have hh : (packet xs).skipped.length ≤ (packet xs).erased.length := by
      induction xs with
      | nil => simp [packet]
      | cons x xs ih => cases x <;> simp [packet] at * <;> omega
    cases x <;> simp [packet] <;> omega

theorem script_packet_descent_strong (n : Nat) (s : List Bool) (xs : List ChoiceCode)
    (h : xs ∈ scripts n s) :
    let p := packet xs
    p.descents.length ≤ p.erased.length-p.skipped.length+s.length := by
  obtain ⟨cs,hc,rfl⟩ := List.mem_map.mp h
  obtain ⟨hl,_⟩ := traces_legal n s cs hc
  obtain ⟨_,_,h3,h4,_,h6,_⟩ := packet_stats cs
  let q := totalResources cs
  let t := traceEnd s cs
  obtain ⟨ha,hb,_,_⟩ := run_resources (legal_LabelRun s cs hl)
  change t.length + q.erasedExcess = s.length at ha
  change ones t + q.risesToSeen + q.erasedExcess = ones s + q.descents at hb
  have ht : ones t ≤ t.length := by have := ones_plus_nzeros t; omega
  dsimp only []
  rw [h3,h4,h6]
  change q.descents ≤ q.risesToSeen + q.risesToUnseen - q.risesToUnseen + s.length
  omega

end SimultaneousPatterns

#print axioms SimultaneousPatterns.script_packet_budget
#print axioms SimultaneousPatterns.packet_injective
