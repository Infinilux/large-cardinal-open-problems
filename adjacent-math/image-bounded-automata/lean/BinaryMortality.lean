import SharpMortality

namespace ClockMortality

variable (X : Params)

inductive BinState where
  | old : State X → BinState
  | half : Bool → State X → BinState

def decode : Bool → Bool → Letter
  | false, false => .advance
  | false, true => .test
  | true, _ => .reset

def code : Letter → List Bool
  | .advance => [false,false]
  | .test => [false,true]
  | .reset => [true,false]

def encode : List Letter → List Bool
  | [] => []
  | a::w => code a ++ encode w

def parse : List Bool → List Letter × Option Bool
  | [] => ([],none)
  | [a] => ([],some a)
  | a::b::w => let r := parse w; (decode a b :: r.1,r.2)

theorem encode_length (w : List Letter) : (encode w).length = 2*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [encode,List.length_append,ih,List.length_cons]
    have h : (code a).length = 2 := by cases a <;> rfl
    omega

theorem parse_length (w : List Bool) :
    w.length = 2*(parse w).1.length + (parse w).2.toList.length := by
  induction w using parse.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a b w h =>
    simp only [parse,List.length_cons]
    omega

def binStep (b : Bool) : BinState X → BinState X → Prop
  | .old q, r => r = .half b q
  | .half a q, .old r => step X (decode a b) q r
  | .half _ _, .half _ _ => False

def BinImg (b : Bool) (s : BinState X → Prop) : BinState X → Prop :=
  fun q => ∃ u, s u ∧ binStep X b u q

def BinRun : List Bool → (BinState X → Prop) → BinState X → Prop
  | [], s => s
  | b::w, s => BinRun w (BinImg X b s)

def BinMortal (w : List Bool) : Prop := ∀ q, ¬ BinRun X w (fun _ => True) q

def liftOld (s : State X → Prop) : BinState X → Prop
  | .old q => s q
  | .half _ _ => False

def liftHalf (b : Bool) (s : State X → Prop) : BinState X → Prop
  | .old _ => False
  | .half a q => a = b ∧ s q

theorem bin_append (w v : List Bool) (s : BinState X → Prop) :
    BinRun X (w ++ v) s = BinRun X v (BinRun X w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => exact ih _

theorem bin_mono {s t : BinState X → Prop} (h : ∀ q, s q → t q) (w : List Bool) :
    ∀ q, BinRun X w s q → BinRun X w t q := by
  induction w generalizing s t with
  | nil => exact h
  | cons a w ih =>
    apply ih
    rintro q ⟨v,hv,hq⟩
    exact ⟨v,h v hv,hq⟩

theorem img_lift_old (b : Bool) (s : State X → Prop) :
    BinImg X b (liftOld X s) = liftHalf X b s := by
  funext q
  apply propext
  constructor
  · rintro ⟨a,ha,hs⟩
    cases a with
    | old v =>
      have he : q = BinState.half b v := hs
      subst q
      exact ⟨rfl,ha⟩
    | half a v => exact False.elim ha
  · intro h
    cases q with
    | old q => exact False.elim h
    | half a q =>
      obtain ⟨he,hq⟩ := h
      subst a
      exact ⟨.old q,hq,rfl⟩

theorem img_lift_half (a b : Bool) (s : State X → Prop) :
    BinImg X b (liftHalf X a s) = liftOld X (Img X (decode a b) s) := by
  funext q
  apply propext
  constructor
  · rintro ⟨p,hp,hs⟩
    cases p with
    | old p => exact False.elim hp
    | half d p =>
      obtain ⟨he,hv⟩ := hp
      subst d
      cases q with
      | half a q => exact False.elim hs
      | old q => exact ⟨p,hv,hs⟩
  · intro h
    cases q with
    | half d q => exact False.elim h
    | old q =>
      obtain ⟨p,hv,hs⟩ := h
      exact ⟨.half a p,⟨rfl,hv⟩,hs⟩

theorem bin_encode (w : List Letter) (s : State X → Prop) :
    BinRun X (encode w) (liftOld X s) = liftOld X (Run X w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    cases a <;>
      simp only [encode,code,List.cons_append,List.nil_append,BinRun, img_lift_old,
        img_lift_half,decode,Run,ih]

def liftTail (o : Option Bool) (s : State X → Prop) : BinState X → Prop :=
  match o with
  | none => liftOld X s
  | some b => liftHalf X b s

theorem bin_parse (w : List Bool) (s : State X → Prop) :
    BinRun X w (liftOld X s) = liftTail X (parse w).2 (Run X (parse w).1 s) := by
  induction w using parse.induct generalizing s with
  | case1 => rfl
  | case2 a => simpa only [BinRun,parse,liftTail,Run] using img_lift_old X a s
  | case3 a b w ih =>
    simp only [BinRun,parse,img_lift_old,img_lift_half,Run]
    exact ih _

theorem bin_mortality_lower {w : List Bool} (hm : BinMortal X w) :
    2*(M X*(P X+1)) ≤ w.length := by
  have hh (q : BinState X) :
      ¬ BinRun X w (liftOld X (fun _ => True)) q := by
    intro h
    exact hm q (bin_mono X (fun _ _ => True.intro) w q h)
  have hp : Mortal X (parse w).1 := by
    intro q hq
    have eq := bin_parse X w (fun _ => True)
    cases h : (parse w).2 with
    | none =>
      apply hh (.old q)
      rw [eq,h]
      exact hq
    | some b =>
      apply hh (.half b q)
      rw [eq,h]
      exact ⟨rfl,hq⟩
  have hl := mortality_lower X hp
  have he := parse_length w
  omega

private def OldFree (s : BinState X → Prop) : Prop :=
  ∀ q, ¬ s (.old q)

private def HalfFree (s : BinState X → Prop) : Prop :=
  ∀ a q, ¬ s (.half a q)

private theorem old_from_half_free {b : Bool} {s : BinState X → Prop} (h : HalfFree X s) :
    OldFree X (BinImg X b s) := by
  rintro q ⟨v,hv,hs⟩
  cases v with
  | old v => cases hs
  | half a v => exact h a v hv

private theorem half_from_old_free {b : Bool} {s : BinState X → Prop} (h : OldFree X s) :
    HalfFree X (BinImg X b s) := by
  rintro a q ⟨v,hv,hs⟩
  cases v with
  | old v => exact h v hv
  | half a v => exact hs

private theorem encoded_old_free (w : List Letter) {s : BinState X → Prop} (h : OldFree X s) :
    OldFree X (BinRun X (encode w) s) := by
  induction w generalizing s with
  | nil => exact h
  | cons a w ih =>
    cases a <;> simp only [encode,code,List.cons_append,List.nil_append,BinRun] <;>
      exact ih (old_from_half_free X (half_from_old_free X h))

private theorem image_union (b : Bool) (s t : BinState X → Prop) :
    BinImg X b (fun q => s q ∨ t q) =
      (fun q => BinImg X b s q ∨ BinImg X b t q) := by
  funext q
  apply propext
  constructor
  · rintro ⟨p,h|h,hq⟩
    · exact Or.inl ⟨p,h,hq⟩
    · exact Or.inr ⟨p,h,hq⟩
  · rintro (⟨p,h,hq⟩|⟨p,h,hq⟩)
    · exact ⟨p,Or.inl h,hq⟩
    · exact ⟨p,Or.inr h,hq⟩

private theorem run_union (w : List Bool) (s t : BinState X → Prop) :
    BinRun X w (fun q => s q ∨ t q) =
      (fun q => BinRun X w s q ∨ BinRun X w t q) := by
  induction w generalizing s t with
  | nil => rfl
  | cons a w ih =>
    simp only [BinRun,image_union,ih]

/-- The coding preserves mortality in the direction needed for a mortal
    binary witness. Exact binary shortestness is not asserted. -/
theorem bin_mortal_of_mortal {w : List Letter} (hm : Mortal X w) :
    BinMortal X (encode w ++ false :: encode w) := by
  let halfOnly : BinState X → Prop
    | .old _ => False
    | .half _ _ => True
  have hsplit : (fun (_ : BinState X) => True) =
      (fun q => liftOld X (fun _ => True) q ∨ halfOnly q) := by
    funext q
    cases q <;> simp [liftOld,halfOnly]
  have hHalf : OldFree X halfOnly := fun _ => id
  have hh₂ := encoded_old_free X w hHalf
  have hh₁ (q : BinState X) : ¬ BinRun X (encode w) (liftOld X (fun _ => True)) q := by
    rw [bin_encode]
    cases q with
    | old q => exact hm q
    | half b q => exact id
  have h0 : OldFree X (BinRun X (encode w) (fun _ => True)) := by
    rw [hsplit,run_union]
    intro q h
    exact h.elim (hh₁ (.old q)) (hh₂ q)
  have hh₃ := half_from_old_free X (b := false) h0
  have hIncl : ∀ q, BinImg X false (BinRun X (encode w) (fun _ => True)) q →
      liftOld X (fun _ => True) q := by
    intro q h
    cases q with
    | old q => exact True.intro
    | half b q => exact hh₃ b q h
  intro q hq
  unfold BinMortal at *
  rw [bin_append] at hq
  exact hh₁ q (bin_mono X hIncl _ q hq)

theorem binary_mortality_bounds :
    (∃ w, BinMortal X w ∧ w.length = 4*(M X*(P X+1))+1) ∧
      ∀ w, BinMortal X w → 2*(M X*(P X+1)) ≤ w.length := by
  obtain ⟨⟨w,hm,hL⟩,_⟩ := shortest_mortality X
  refine ⟨⟨encode w ++ false :: encode w,bin_mortal_of_mortal X hm,?_⟩,
    fun _ => bin_mortality_lower X⟩
  rw [List.length_append,List.length_cons,encode_length,hL]
  omega

private theorem states_lifted_bound {s : State X → Prop} {f : State X → BinState X}
    {S : BinState X → Prop} (hf : Function.Injective f)
    (hs : ∃ l : List (State X), l.Nodup ∧ l.length ≤ X.periods.length ∧
      ∀ q, s q ↔ q ∈ l)
    (hS : ∀ q, S q ↔ ∃ v, s v ∧ f v = q) :
    ∃ l : List (BinState X), l.Nodup ∧ l.length ≤ X.periods.length ∧
      ∀ q, S q ↔ q ∈ l := by
  obtain ⟨l,hN,hL,hC⟩ := hs
  refine ⟨l.map f, ?_, by simpa using hL,?_⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp hN).imp (fun hne he => hne (hf he))
  · intro q
    simp only [hS,List.mem_map,hC]

private theorem lifted_bound {s : State X → Prop}
    (hs : ∃ l : List (State X), l.Nodup ∧ l.length ≤ X.periods.length ∧
      ∀ q, s q ↔ q ∈ l) (a : Option Bool) :
    ∃ l : List (BinState X), l.Nodup ∧ l.length ≤ X.periods.length ∧
      ∀ q, liftTail X a s q ↔ q ∈ l := by
  cases a with
  | none =>
    exact states_lifted_bound X (f := .old) (fun _ _ h => BinState.old.inj h) hs
      (fun q => by cases q <;> simp [liftTail,liftOld])
  | some b =>
    exact states_lifted_bound X (f := .half b) (fun _ _ h => (BinState.half.inj h).2) hs
      (fun q => by cases q <;> simp [liftTail,liftHalf,and_comm,eq_comm])

private theorem singleton_old (q : State X) :
    (fun (v : BinState X) => v = .old q) = liftOld X (Single X q) := by
  funext v
  cases v <;> simp [liftOld,Single]

private theorem singleton_half (a : Bool) (q : State X) :
    (fun (v : BinState X) => v = .half a q) = liftHalf X a (Single X q) := by
  funext v
  cases v <;> simp [liftHalf,Single]

theorem binary_image_bounded (w : List Bool) (q : BinState X) :
    ∃ l : List (BinState X), l.Nodup ∧ l.length ≤ X.periods.length ∧
      ∀ v, BinRun X w (fun x => x = q) v ↔ v ∈ l := by
  cases q with
  | old q =>
    rw [singleton_old,bin_parse]
    exact lifted_bound X (image_bounded X _ _) _
  | half a q =>
    cases w with
    | nil =>
      have hk : 1 ≤ X.periods.length := List.length_pos_iff.mpr X.nonempty
      exact ⟨[.half a q],by simp [hk,BinRun]⟩
    | cons b w =>
      simp only [singleton_half,BinRun,img_lift_half,bin_parse]
      exact lifted_bound X (image_bounded X (decode a b :: (parse w).1) _) _

def BinLink (u v : BinState X) : Prop := ∃ w, BinRun X w (fun q => q = u) v

theorem bin_link_step {b : Bool} {u v : BinState X} (h : binStep X b u v) :
    BinLink X u v := ⟨[b],u,rfl,h⟩

theorem bin_link_trans {u v w : BinState X} (h₁ : BinLink X u v) (h₂ : BinLink X v w) :
    BinLink X u w := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  refine ⟨a++b,?_⟩
  rw [bin_append]
  exact bin_mono X (fun q hq => hq ▸ ha) b w hb

private theorem lift_link {u v : State X} (h : Link X u v) :
    BinLink X (.old u) (.old v) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨encode w,?_⟩
  rw [singleton_old,bin_encode]
  exact hw

private theorem advance_total (q : State X) : ∃ v, step X .advance q v := by
  cases q <;> exact ⟨_,rfl⟩

private theorem reset_total (q : State X) : ∃ v, step X .reset q v := by
  cases q with
  | res j =>
    by_cases h : j = zeroR X
    · refine ⟨.clk (firstCycle X) (pos X (firstCycle X) 0),?_⟩
      simp only [step,h]
      exact ⟨firstCycle X,rfl⟩
    · exact ⟨.res j, by simp [step,h]⟩
  | clk i j => exact ⟨.clk i (pos X i 0),rfl⟩

theorem binary_strongly_connected (u v : BinState X) : BinLink X u v := by
  have hu : ∃ q : State X, BinLink X u (.old q) := by
    cases u with
    | old q => exact ⟨q,[],rfl⟩
    | half a q =>
      have h : ∃ r, step X (decode a false) q r := by
        cases a
        · exact advance_total X q
        · exact reset_total X q
      obtain ⟨r,hr⟩ := h
      exact ⟨r,bin_link_step X (b := false) hr⟩
  obtain ⟨q,hq⟩ := hu
  apply bin_link_trans X hq
  cases v with
  | old r => exact lift_link X (strongly_connected X q r)
  | half b r =>
    exact bin_link_trans X (lift_link X (strongly_connected X q r)) (bin_link_step X (b := b) rfl)

#print axioms binary_mortality_bounds
#print axioms binary_image_bounded
#print axioms binary_strongly_connected

end ClockMortality
