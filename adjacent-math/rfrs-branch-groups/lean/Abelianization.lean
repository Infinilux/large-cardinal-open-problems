import RigidLift

namespace RigidQuotient

def positive : Letter → Bool
  | .a | .b | .c => true
  | _ => false

def PosWord (w : Word) : Prop := ∀ l∈w,positive l=true

theorem pos_append (u v : Word) : PosWord (u++v) ↔ PosWord u ∧ PosWord v := by
  constructor
  · intro h
    exact ⟨fun l hl => h l (List.mem_append_left _ hl),fun l hl => h l (List.mem_append_right _ hl)⟩
  · rintro ⟨hu,hv⟩ l hl
    exact (List.mem_append.mp hl).elim (hu l) (hv l)

theorem pos_letterSection (l : Letter) (p : Pos) (h : positive l=true) :
    PosWord (letterSection l p) := by
  cases l <;> cases p <;> simp_all [positive,letterSection,PosWord]

theorem pos_section {w : Word} (h : PosWord w) (p : Pos) : PosWord (sect p w) := by
  induction w generalizing p with
  | nil => intro l hl; change l∈([] : Word) at hl; simp at hl
  | cons l w ih =>
    rw [sect,pos_append]
    exact ⟨pos_letterSection l p (h l (by simp)),ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) _⟩

theorem letterSection_length (l : Letter) (p : Pos) : (letterSection l p).length≤1 := by
  cases l <;> cases p <;> decide

theorem section_length (w : Word) (p : Pos) : (sect p w).length≤w.length := by
  induction w generalizing p with
  | nil => simp [sect]
  | cons l w ih =>
    simp only [sect,List.length_append,List.length_cons]
    have h := letterSection_length l p
    have h' := ih (root p l)
    omega

theorem trivial_rotate {u v : Word} (h : Trivial (u++v)) : Trivial (v++u) := by
  intro x
  have hh := h (act v x)
  rw [act_append,act_nil] at hh
  have he := congrArg (act (wordInv v)) hh
  rw [act_inverse,act_inverse] at he
  simpa [act_append,act_nil] using he

theorem exponent_rotate (u v : Word) : exponents (u++v)=exponents (v++u) := by
  rw [exponent_append,exponent_append,Z3.add_comm]

/-- A distinct positive pair with nonacting first letter has a nonempty
one-letter section. The six-letter recursion proves the finite table. -/
theorem positive_pair (l k : Letter) (hl : positive l=true) (hk : positive k=true)
    (hne : l≠k) (hact : l≠.b) : ∃ p,(sect p [l,k]).length=1 := by
  cases l <;> cases k <;> simp_all [positive] <;>
    first | exact ⟨.zero,by decide⟩ | exact ⟨.one,by decide⟩ | exact ⟨.two,by decide⟩

theorem first_change (l : Letter) (w : Word) (h : ∃ k∈w,k≠l) :
    ∃ u k v,l::w=u++[l,k]++v ∧ k≠l := by
  induction w with
  | nil => simp at h
  | cons k w ih =>
    by_cases he : k=l
    · subst k
      have hh : ∃ k∈w,k≠l := by
        obtain ⟨k,hk,hn⟩ := h
        exact ⟨k,(List.mem_cons.mp hk).resolve_left hn,hn⟩
      obtain ⟨u,k,v,hu,hk⟩ := ih hh
      exact ⟨l::u,k,v,by simp [← hu],hk⟩
    · exact ⟨[],k,w,rfl,he⟩

/-- A positive nonconstant word can be cyclically moved to a distinct
pair beginning with a nonacting generator. -/
theorem positive_nonconstant_pair (w : Word) (h : PosWord w)
    (hn : ∃ l∈w,∃ k∈w,k≠l) :
    ∃ x y u l k v,w=x++y ∧ y++x=u++[l,k]++v ∧
      positive l=true ∧ positive k=true ∧ l≠k ∧ l≠.b := by
  obtain ⟨j,hj,k,hk,hjk⟩ := hn
  have hx : ∃ l∈w,l≠.b ∧ ∃ k∈w,k≠l := by
    by_cases h' : j=.b
    · subst j; exact ⟨k,hk,hjk,.b,hj,Ne.symm hjk⟩
    · exact ⟨j,hj,h',k,hk,hjk⟩
  obtain ⟨l,hl,hlb,k,hk,hkl⟩ := hx
  obtain ⟨x,y,he⟩ := List.mem_iff_append.mp hl
  have hrot : PosWord ((l::y)++x) := by
    rw [he,pos_append] at h
    exact (pos_append _ _).mpr ⟨h.2,h.1⟩
  have hkm : k∈y++x := by
    rw [he] at hk
    simp only [List.mem_append,List.mem_cons] at hk ⊢
    rcases hk with hh|hh|hh
    · exact .inr hh
    · exact False.elim (hkl hh)
    · exact .inl hh
  obtain ⟨u,k',v,hu,hkn⟩ := first_change l (y++x) ⟨k,hkm,hkl⟩
  have he' : (l::y)++x=u++[l,k']++v := hu
  have hpair : PosWord [l,k'] := by
    rw [he',pos_append,pos_append] at hrot
    exact hrot.1.2
  exact ⟨x,l::y,u,l,k',v,he,he',hpair _ (by simp),hpair _ (by simp),Ne.symm hkn,hlb⟩

theorem section_pair_length (u v : Word) (l k : Letter) (q : Pos)
    (hq : (sect q [l,k]).length=1) :
    ∃ p,0<(sect p (u++[l,k]++v)).length ∧
      (sect p (u++[l,k]++v)).length<(u++[l,k]++v).length := by
  let p := rootWord q (wordInv u)
  have hp : rootWord p u=q := rootWord_inverse_right u q
  refine ⟨p,?_⟩
  rw [List.append_assoc,section_append,hp,section_append]
  simp only [List.length_append,hq,List.length_cons,List.length_nil]
  have hu := section_length u p
  have hv := section_length v (rootWord q [l,k])
  omega

theorem constant_word {w : Word} {l : Letter} (h : ∀ k∈w,k=l) :
    w=List.replicate w.length l := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    rw [h k (by simp),List.length_cons,List.replicate_succ]
    exact congrArg (List.cons l) (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))

theorem sect_a_power (n : Nat) : sect .one (List.replicate n Letter.a)=List.replicate n Letter.b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,sect,letterSection,root,ih]

theorem sect_c_power (n : Nat) : sect .zero (List.replicate n Letter.c)=List.replicate n Letter.a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,sect,letterSection,root,ih]

theorem b_power_short (n : Nat) (h : 2≤n) :
    0<(sect .zero (List.replicate n Letter.b)).length ∧
      (sect .zero (List.replicate n Letter.b)).length<n := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
  simp only [List.replicate_succ,sect,letterSection,root,Pos.next,List.nil_append,
    List.cons_append,List.length_cons]
  have hl := section_length (List.replicate k Letter.b) .two
  simp at hl
  omega

theorem positive_replicate (l : Letter) (n : Nat) (h : positive l=true) :
    PosWord (List.replicate n l) := by
  intro j hj
  exact (List.eq_of_mem_replicate hj) ▸ h

/-- No nonempty all-positive word is a relator. Constant cycling words
are shortened directly by their root-zero section, so this proof does
not require the separate level-transitivity theorem. -/
theorem positive_nontrivial (w : Word) (hp : PosWord w) (hn : w≠[]) : ¬Trivial w := by
  have aux (n : Nat) : ∀ u : Word,u.length=n → PosWord u → u≠[] → ¬Trivial u := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u hlen hu hnon htriv
      by_cases hc : ∃ l∈u,∃ k∈u,k≠l
      · obtain ⟨x,y,t,l,k,v,he,he',hl,hk,hne,hlb⟩ := positive_nonconstant_pair u hu hc
        have ht : Trivial (t++[l,k]++v) := by
          rw [← he']
          exact trivial_rotate (he ▸ htriv)
        have hpos : PosWord (t++[l,k]++v) := by
          rw [← he',pos_append]
          have hh := (pos_append x y).mp (he ▸ hu)
          exact ⟨hh.2,hh.1⟩
        obtain ⟨q,hq⟩ := positive_pair l k hl hk hne hlb
        obtain ⟨p,hn',hs⟩ := section_pair_length t v l k q hq
        have hlength : (t++[l,k]++v).length=n := by
          rw [← he',← hlen,he]
          simp [List.length_append,Nat.add_comm]
        rw [hlength] at hs
        exact ih _ hs _ rfl (pos_section hpos p) (fun he => by rw [he] at hn'; contradiction)
          (trivial_sect ht p)
      · cases u with
        | nil => contradiction
        | cons l w =>
          have hconst : ∀ k∈l::w,k=l := by
            intro k hk
            by_cases he : k=l
            · exact he
            · exact False.elim (hc ⟨l,by simp,k,hk,he⟩)
          have hrep := constant_word hconst
          rw [hlen] at hrep
          have hpos := hu l (by simp)
          have ht : Trivial (List.replicate n l) := hrep ▸ htriv
          have hb : Trivial (List.replicate n Letter.b) := by
            cases l
            · have hh := trivial_sect ht .one
              rwa [sect_a_power] at hh
            · exact ht
            · have hh := trivial_sect ht .zero
              rw [sect_c_power] at hh
              have hh' := trivial_sect hh .one
              rwa [sect_a_power] at hh'
            · simp [positive] at hpos
            · simp [positive] at hpos
            · simp [positive] at hpos
          have hge : 2≤n := by
            by_cases hh : n=1
            · rw [hh] at hb
              have hh' := trivial_stabilizes hb
              change Pos.one=Pos.zero at hh'
              contradiction
            · simp at hlen; omega
          obtain ⟨hne,hl⟩ := b_power_short n hge
          exact ih _ hl _ rfl (pos_section (positive_replicate .b n rfl) .zero)
            (fun he => by rw [he] at hne; contradiction) (trivial_sect hb .zero)
  exact aux w.length w rfl hp hn

def NegWord (w : Word) : Prop := ∀ l∈w,positive l=false

theorem pos_inv_of_neg (w : Word) (h : NegWord w) : PosWord (wordInv w) := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  have hh := h j (List.mem_reverse.mp hj)
  cases j <;> simp_all [Letter.inv,positive]

theorem negative_nontrivial (w : Word) (hn : NegWord w) (hne : w≠[]) : ¬ Trivial w := by
  intro h
  apply positive_nontrivial (wordInv w) (pos_inv_of_neg w hn) _ (trivial_inv h)
  intro he
  have hh := congrArg wordInv he
  rw [wordInv_involution] at hh
  exact hne hh

theorem first_sign_change (l : Letter) (w : Word) (hl : positive l=false)
    (h : ∃ k∈w,positive k=true) :
    ∃ u j k v,l::w=u++[j,k]++v ∧ positive j=false ∧ positive k=true := by
  induction w generalizing l with
  | nil => simp at h
  | cons k w ih =>
    by_cases hk : positive k=true
    · exact ⟨[],l,k,w,rfl,hl,hk⟩
    · have hn : positive k=false := by
        cases he : positive k with
        | false => rfl
        | true => exact False.elim (hk he)
      have hh : ∃ j∈w,positive j=true := by
        obtain ⟨j,hj,hpos⟩ := h
        rcases List.mem_cons.mp hj with rfl | hm
        · exact False.elim (hk hpos)
        · exact ⟨j,hm,hpos⟩
      obtain ⟨u,j,k',v,hu,hj,hk'⟩ := ih k hn hh
      exact ⟨l::u,j,k',v,by simp [← hu],hj,hk'⟩

theorem mixed_rotate (w : Word) (hp : ¬PosWord w) (hn : ¬NegWord w) :
    ∃ x y u l k v,w=x++y ∧ y++x=u++[l,k]++v ∧ positive l=false ∧ positive k=true := by
  classical
  have he : ∃ l∈w,positive l=false := by
    by_cases h : ∃ l∈w,positive l=false
    · exact h
    · exfalso; apply hp
      intro l hl
      cases hh : positive l with
      | false => exact False.elim (h ⟨l,hl,hh⟩)
      | true => rfl
  have he' : ∃ k∈w,positive k=true := by
    by_cases h : ∃ k∈w,positive k=true
    · exact h
    · exfalso; apply hn
      intro k hk
      cases hh : positive k with
      | false => rfl
      | true => exact False.elim (h ⟨k,hk,hh⟩)
  obtain ⟨l,hl,hln⟩ := he
  obtain ⟨k,hk,hkp⟩ := he'
  obtain ⟨x,y,hw⟩ := List.mem_iff_append.mp hl
  have hkm : k∈y++x := by
    rw [hw] at hk
    simp only [List.mem_append,List.mem_cons] at hk ⊢
    rcases hk with hh|rfl|hh
    · exact .inr hh
    · rw [hln] at hkp; contradiction
    · exact .inl hh
  obtain ⟨t,j,k',v,ht,hj,hk'⟩ := first_sign_change l (y++x) hln ⟨k,hkm,hkp⟩
  exact ⟨x,l::y,t,j,k',v,hw,ht,hj,hk'⟩

/-- Two-letter negative-positive pairs have sections of length at most
one after a possible inverse-pair cancellation. This is an actual
finite calculation, retaining both action and exponent sum. -/
def shortPair (l k : Letter) (p : Pos) : Word :=
  if (sect p [l,k]).length≤1 then sect p [l,k] else []

theorem shortPair_length {l k : Letter} (p : Pos) (hl : positive l=false) (hk : positive k=true) :
    (shortPair l k p).length≤1 := by
  cases l <;> cases k <;> cases p <;> simp_all [positive] <;> decide

theorem shortPair_action {l k : Letter} (p : Pos) (hl : positive l=false) (hk : positive k=true) :
    ActionEq (sect p [l,k]) (shortPair l k p) := by
  cases l <;> cases k <;> cases p <;> simp_all [positive] <;>
    first | exact action_refl _ | exact trivial_inverse_product [.a] |
      exact trivial_inverse_product [.b] | exact trivial_inverse_product [.c]

theorem shortPair_exponents {l k : Letter} (p : Pos) (hl : positive l=false) (hk : positive k=true) :
    exponents (sect p [l,k])=exponents (shortPair l k p) := by
  cases l <;> cases k <;> cases p <;> simp_all [positive] <;> decide

theorem shorten_section (u v : Word) {l k : Letter} (p : Pos)
    (hl : positive l=false) (hk : positive k=true) :
    ∃ w,w.length<(u++[l,k]++v).length ∧
      ActionEq (sect p (u++[l,k]++v)) w ∧
      exponents (sect p (u++[l,k]++v))=exponents w := by
  let q := rootWord p u
  let r := rootWord q [l,k]
  let w := sect p u++shortPair l k q++sect r v
  refine ⟨w,?_,?_,?_⟩
  · simp only [w,List.length_append,List.length_cons,List.length_nil]
    have h1 := section_length u p
    have h2 := section_length v r
    have h3 := shortPair_length q hl hk
    omega
  · rw [List.append_assoc,section_append,section_append]
    unfold w
    rw [List.append_assoc]
    exact action_append (action_refl _) (action_append (shortPair_action q hl hk) (action_refl _))
  · rw [List.append_assoc,section_append,section_append]
    unfold w
    rw [List.append_assoc,exponent_append,exponent_append,exponent_append,exponent_append,
      shortPair_exponents q hl hk]

def total (b : Blocks) : Z3 := (b.x.add b.y).add b.z

def transform (a : Z3) : Z3 := ⟨a.x+a.z,a.x+a.y,a.y+a.z⟩

theorem transform_add (a b : Z3) : transform (a.add b)=(transform a).add (transform b) := by
  cases a; cases b; simp [transform,Z3.add]; omega

theorem total_add (a b : Blocks) : total (a.add b)=(total a).add (total b) := by
  cases a with
  | mk x y z =>
    cases b with
    | mk u v w =>
      cases x; cases y; cases z; cases u; cases v; cases w
      simp [total,Blocks.add,Z3.add]; omega

theorem total_state (p : Pos) (w : Word) : total (atState p w)=total (sectionBlocks w) := by
  have h1 : ∀ a b c : Z3,(a.add b).add c=(b.add c).add a := by
    intro a b c
    rw [Z3.add_assoc,Z3.add_comm a]
  have h2 : ∀ a b c : Z3,(a.add b).add c=(c.add a).add b := by
    intro a b c
    rw [Z3.add_comm _ c,← Z3.add_assoc]
  cases p
  · rfl
  · exact (h1 _ _ _).symm
  · exact (h2 _ _ _).symm

theorem transform_letter (l : Letter) : total (sectionBlocks [l])=transform (exponent l) := by
  cases l <;> decide

/-- The source exponent-sum recurrence, verified for arbitrary words. -/
theorem section_exponent_transform (w : Word) : total (sectionBlocks w)=transform (exponents w) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change total (atState .zero (l::w))=transform (exponents (l::w))
    rw [atState_cons,total_add,total_state,total_state,transform_letter,ih,exponents,transform_add]

theorem transform_kernel (a : Z3) (h : transform a=Z3.zero) : a=Z3.zero := by
  cases a
  simp [transform,Z3.zero] at h ⊢
  omega

/-- The actual recursive automorphisms have the labelled exponent
relator property, not merely an assumed abstract abelianization. -/
theorem abelianization_proved : AbelianizationInput := by
  intro w h
  have aux (n : Nat) : ∀ v : Word,v.length=n → Trivial v → exponents v=Z3.zero := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hlen ht
      by_cases hnil : w=[]
      · rw [hnil]; rfl
      · by_cases hp : PosWord w
        · exact False.elim (positive_nontrivial w hp hnil ht)
        · by_cases hn : NegWord w
          · exact False.elim (negative_nontrivial w hn hnil ht)
          · obtain ⟨x,y,u,l,k,v,he,hr,hl,hk⟩ := mixed_rotate w hp hn
            have htr : Trivial (u++[l,k]++v) := by
              rw [← hr]
              exact trivial_rotate (he ▸ ht)
            have hn' : (u++[l,k]++v).length=n := by
              rw [← hr,← hlen,he]
              simp [List.length_append,Nat.add_comm]
            have hs (p : Pos) : exponents (sect p (u++[l,k]++v))=Z3.zero := by
              obtain ⟨z,hz,hact,hexp⟩ := shorten_section u v p hl hk
              rw [hn'] at hz
              have htr' := action_trans (action_symm hact) (trivial_sect htr p)
              exact hexp.trans (ih z.length hz z rfl htr')
            have htotal := section_exponent_transform (u++[l,k]++v)
            unfold total sectionBlocks at htotal
            rw [hs .zero,hs .one,hs .two] at htotal
            have hzero := transform_kernel _ htotal.symm
            rw [he,exponent_rotate,hr,hzero]
  exact aux w.length w rfl h

#print axioms abelianization_proved
end RigidQuotient
