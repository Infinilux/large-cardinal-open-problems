import Isomorphism

namespace HKSS

/-- A computable enumeration/code pair for finite Boolean terms over Nat.
We use a simple injective number pairing; decoding by bounded enumeration
is sufficient for the effective construction. -/
def pairCode (a b : Nat) := (a+b)*(a+b)+a

theorem pairCode_bounds (a b : Nat) : a ≤ pairCode a b ∧ b ≤ pairCode a b := by
  unfold pairCode
  have hs : a+b ≤ (a+b)*(a+b) := by
    cases h : a+b with
    | zero => simp
    | succ k =>
      have hf := Nat.mul_le_mul_left (k+1) (show 1 ≤ k+1 by omega)
      simp only [Nat.mul_one] at hf
      omega
  omega

theorem pairCode_inj {a b c d : Nat} (h : pairCode a b=pairCode c d) : a=c ∧ b=d := by
  unfold pairCode at h
  have sep : ∀ x y u w : Nat, x+y<u+w → (x+y)*(x+y)+x < (u+w)*(u+w)+u := by
    intro x y u w hs
    let s := x+y
    let t := u+w
    have hh : s+1 ≤ t := by dsimp [s,t]; omega
    have hn := Nat.mul_self_le_mul_self hh
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at hn
    change s*s+x < t*t+u
    have hx : x ≤ s := by dsimp [s]; omega
    omega
  have he : a+b=c+d := by
    by_cases hlt : a+b<c+d
    · have := sep a b c d hlt; omega
    · by_cases hgt : c+d<a+b
      · have := sep c d a b hgt; omega
      · omega
  rw [he] at h
  omega

def BTerm.code : BTerm Nat → Nat
  | .bot => 0
  | .atom a => 6*a+1
  | .top => 2
  | .neg t => 6*t.code+3
  | .meet s t => 6*pairCode s.code t.code+4
  | .join s t => 6*pairCode s.code t.code+5

theorem BTerm.code_inj {s t : BTerm Nat} (h : s.code=t.code) : s=t := by
  induction s generalizing t with
  | bot => cases t <;> simp [BTerm.code] at h <;> first | rfl | omega
  | top => cases t <;> simp [BTerm.code] at h <;> first | rfl | omega
  | atom a =>
    cases t <;> simp [BTerm.code] at h <;> try omega
    rename_i b
    have : a=b := by omega
    subst b; rfl
  | neg s ih =>
    cases t <;> simp [BTerm.code] at h <;> try omega
    rename_i t
    have h' : s.code=t.code := by omega
    rw [ih h']
  | meet u v hu hv =>
    cases t <;> simp [BTerm.code] at h <;> try omega
    rename_i a b
    have hh : pairCode u.code v.code=pairCode a.code b.code := by omega
    obtain ⟨h₁,h₂⟩ := pairCode_inj hh
    rw [hu h₁,hv h₂]
  | join u v hu hv =>
    cases t <;> simp [BTerm.code] at h <;> try omega
    rename_i a b
    have hh : pairCode u.code v.code=pairCode a.code b.code := by omega
    obtain ⟨h₁,h₂⟩ := pairCode_inj hh
    rw [hu h₁,hv h₂]

/-- Terms over atom codes < bound of height at most depth. -/
def terms (bound : Nat) : Nat → List (BTerm Nat)
  | 0 => [.bot,.top] ++ (List.range bound).map BTerm.atom
  | n+1 =>
    let ts := terms bound n
    ts ++ ts.map BTerm.neg ++
      ts.flatMap (fun u => ts.map (BTerm.meet u)) ++
      ts.flatMap (fun u => ts.map (BTerm.join u))

theorem terms_step {b n : Nat} {t : BTerm Nat} (h : t ∈ terms b n) :
    t ∈ terms b (n+1) := by
  exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h)))))

theorem terms_mono {b n m : Nat} {t : BTerm Nat} (h : t ∈ terms b n) (hn : n≤m) :
    t ∈ terms b m := by
  induction m with
  | zero =>
    have : n=0 := by omega
    subst n; exact h
  | succ m ih =>
    by_cases hm : n≤m
    · exact terms_step (ih hm)
    · have : n=m+1 := by omega
      subst n; exact h

theorem terms_cover (t : BTerm Nat) {b n : Nat} (hb : t.code<b) (hn : t.code≤n) :
    t ∈ terms b n := by
  induction t generalizing n with
  | bot => exact terms_mono (by simp [terms]) (Nat.zero_le n)
  | top => exact terms_mono (by simp [terms]) (Nat.zero_le n)
  | atom a =>
    have ha : a<b := by simp [BTerm.code] at hb; omega
    exact terms_mono (by simp [terms,ha]) (Nat.zero_le n)
  | neg t ih =>
    have h₁ : t.code<b := by simp [BTerm.code] at hb; omega
    have h₂ : t.code+1≤n := by simp [BTerm.code] at hn; omega
    apply terms_mono (n := t.code+1) _ h₂
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
      (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t,ih h₁ (Nat.le_refl _),rfl⟩))))))
  | meet u v hu hv =>
    have h := pairCode_bounds u.code v.code
    have hb' : u.code<b ∧ v.code<b := by simp [BTerm.code] at hb; omega
    have hn' : max u.code v.code+1≤n := by simp [BTerm.code] at hn; omega
    apply terms_mono (n := max u.code v.code+1) _ hn'
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨u,hu hb'.1 (Nat.le_max_left _ _),
        List.mem_map.mpr ⟨v,hv hb'.2 (Nat.le_max_right _ _),rfl⟩⟩))))
  | join u v hu hv =>
    have h := pairCode_bounds u.code v.code
    have hb' : u.code<b ∧ v.code<b := by simp [BTerm.code] at hb; omega
    have hn' : max u.code v.code+1≤n := by simp [BTerm.code] at hn; omega
    apply terms_mono (n := max u.code v.code+1) _ hn'
    exact List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨u,hu hb'.1 (Nat.le_max_left _ _),
        List.mem_map.mpr ⟨v,hv hb'.2 (Nat.le_max_right _ _),rfl⟩⟩))

def decodeTerm (n : Nat) : BTerm Nat :=
  ((terms (n+1) n).find? (fun t => decide (t.code=n))).getD .bot

theorem decode_code (t : BTerm Nat) : decodeTerm t.code=t := by
  unfold decodeTerm
  generalize h : (terms (t.code+1) t.code).find? (fun s => decide (s.code=t.code)) = z
  cases z with
  | none =>
    have hn := List.find?_eq_none.mp h t (terms_cover t (Nat.lt_succ_self _) (Nat.le_refl _))
    simp at hn
  | some s =>
    have hs := List.find?_some h
    simp only [decide_eq_true_eq] at hs
    exact BTerm.code_inj hs

end HKSS
