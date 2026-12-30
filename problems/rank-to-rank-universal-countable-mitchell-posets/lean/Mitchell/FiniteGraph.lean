import Mitchell.FiniteRead

/-! # Bounded certificates for reconstructing the rank map from finite supports -/
namespace Mitchell
open V
universe u v

def ImageOrd (E D L K B : V.{u}) : Prop :=
  Sub B L ∧ ∀ a, a ∈ᵥ L → (a ∈ᵥ B ↔ OrdinalRead E D a K)

theorem bd_imageOrd {n : Nat} {E D L K B : Env.{u} n → V.{u}}
    (hE : Var E) (hD : Var D) (hL : Var L) (hK : Var K) (hB : Var B) :
    BD (fun v => ImageOrd (E v) (D v) (L v) (K v) (B v)) := by
  unfold ImageOrd
  apply BD.and (bd_sub hB hL)
  apply BD.all hL
  exact (BD.mem .new hB.old).iff (bd_ordinalRead hE.old hD.old .new hK.old)

def SingEdge (D H a y : V.{u}) := ∃ s, s ∈ᵥ D ∧ sing a = s ∧ op s y ∈ᵥ H

theorem bd_singEdge : Quaternary.{u} SingEdge := by
  intro _ _ _ _ _ hD hH ha hy
  unfold SingEdge
  apply BD.some hD
  exact (bd_duo ha.old ha.old .new).and (bd_edge .new hy.old hH.old)

def OntoGraph (B R G : V.{u}) :=
  FunGraph B R G ∧ ∀ y, y ∈ᵥ R → ∃ x, x ∈ᵥ B ∧ op x y ∈ᵥ G

theorem bd_ontoGraph : Ternary.{u} OntoGraph := by
  intro _ _ _ _ hB hR hG
  unfold OntoGraph
  apply BD.and (bd_funGraph hB hR hG)
  apply BD.all hR
  apply BD.some hB.old
  exact bd_edge .new Var.new.old hG.old.old

def SurjVals (D B Y H : V.{u}) :=
  (∀ a, a ∈ᵥ B → ∃ y, y ∈ᵥ Y ∧ SingEdge D H a y) ∧
  (∀ y, y ∈ᵥ Y → ∃ a, a ∈ᵥ B ∧ SingEdge D H a y)

theorem bd_surjVals : Quaternary.{u} SurjVals := by
  intro _ _ _ _ _ hD hB hY hH
  unfold SurjVals
  apply BD.and
  · apply BD.all hB
    apply BD.some hY.old
    exact bd_singEdge hD.old.old hH.old.old Var.new.old .new
  · apply BD.all hY
    apply BD.some hB.old
    exact bd_singEdge hD.old.old hH.old.old .new Var.new.old

def EvalCandidate (E D B R G β Y H : V.{u}) :=
  V.Trans Y ∧ SurjVals D β Y H ∧
  ∀ a, a ∈ᵥ β → ∀ b, b ∈ᵥ β → ∀ u, u ∈ᵥ Y → ∀ v, v ∈ᵥ Y →
    SingEdge D H a u → SingEdge D H b v →
    (MemRead E D B R G a b ↔ u ∈ᵥ v)

theorem bd_evalCandidate {n : Nat} {E D B R G β Y H : Env.{u} n → V.{u}}
    (hE : Var E) (hD : Var D) (hB : Var B) (hR : Var R) (hG : Var G)
    (hβ : Var β) (hY : Var Y) (hH : Var H) :
    BD (fun v => EvalCandidate (E v) (D v) (B v) (R v) (G v) (β v) (Y v) (H v)) := by
  unfold EvalCandidate
  apply BD.and (bd_trans hY)
  apply BD.and (bd_surjVals hD hβ hY hH)
  apply BD.all hβ
  apply BD.all hβ.old
  apply BD.all hY.old.old
  apply BD.all hY.old.old.old
  apply BD.imp (bd_singEdge hD.old.old.old.old hH.old.old.old.old Var.new.old.old.old Var.new.old)
  apply BD.imp (bd_singEdge hD.old.old.old.old hH.old.old.old.old Var.new.old.old .new)
  exact (bd_memRead hE.old.old.old.old hD.old.old.old.old hB.old.old.old.old hR.old.old.old.old
    hG.old.old.old.old Var.new.old.old.old Var.new.old.old).iff (BD.mem Var.new.old .new)

/-- The same readable relation and a surjective evaluation onto a transitive
set uniquely determine the value at every representative. -/
theorem EvalCandidate.unique {E D B R G β Y H Y' H' : V.{u}}
    (h : EvalCandidate E D B R G β Y H)
    (h' : EvalCandidate E D B R G β Y' H') :
    ∀ a, a ∈ᵥ β → ∀ u, u ∈ᵥ Y → ∀ v, v ∈ᵥ Y' →
      SingEdge D H a u → SingEdge D H' a v → u = v := by
  have recover (u : V.{u}) : u ∈ᵥ Y → ∀ a, a ∈ᵥ β → ∀ v, v ∈ᵥ Y' →
      SingEdge D H a u → SingEdge D H' a v → u = v := by
    induction u using V.wf.induction with
    | h u ih =>
      intro hu a ha v hv he he'
      apply V.ext
      intro x
      constructor
      · intro hx
        have hxY := h.1 _ hu _ hx
        obtain ⟨b,hb,hbx⟩ := h.2.1.2 _ hxY
        obtain ⟨y,hy,hby⟩ := h'.2.1.1 _ hb
        have hm := (h.2.2 b hb a ha x hxY u hu hbx he).mpr hx
        have hyv := (h'.2.2 b hb a ha y hy v hv hby he').mp hm
        rw [← ih x hx hxY b hb y hy hbx hby] at hyv
        exact hyv
      · intro hx
        have hxY := h'.1 _ hv _ hx
        obtain ⟨b,hb,hbx⟩ := h'.2.1.2 _ hxY
        obtain ⟨y,hy,hby⟩ := h.2.1.1 _ hb
        have hm := (h'.2.2 b hb a ha x hxY v hv hbx he').mpr hx
        have hyu := (h.2.2 b hb a ha y hy u hu hby he).mp hm
        rw [← ih y hyu hy b hb x hxY hby hbx]
        exact hyu
  exact fun a ha u hu v hv h1 h2 => recover u hu a ha v hv h1 h2

def SingletonDomain (D B K : V.{u}) :=
  Sub B D ∧ ∀ s, s ∈ᵥ D → (s ∈ᵥ B ↔ SingleOver K s)

theorem bd_singletonDomain : Ternary.{u} SingletonDomain := by
  intro _ _ _ _ hD hB hK
  unfold SingletonDomain
  apply BD.and (bd_sub hB hD)
  apply BD.all hD
  exact (BD.mem .new hB.old).iff (bd_singleOver hK.old .new)

/-- A local bounded certificate: enumerate a transitive set containing x,
read the images of the ordinal domain and the index of x, and recover
the evaluation through the finite extender's membership tests. -/
def ImageRead (E D L x y : V.{u}) : Prop :=
  ∃ K, K ∈ᵥ L ∧ ∃ B, B ∈ᵥ D ∧ ∃ R, R ∈ᵥ D ∧ ∃ G, G ∈ᵥ D ∧
    ∃ i, i ∈ᵥ K ∧ SingletonDomain D B K ∧ V.Trans R ∧
      OntoGraph B R G ∧ SingEdge D G i x ∧
      ∃ β, β ∈ᵥ D ∧ ∃ a, a ∈ᵥ D ∧ ImageOrd E D L K β ∧ ImageOrd E D L i a ∧
        ∃ Y, Y ∈ᵥ D ∧ ∃ H, H ∈ᵥ D ∧ a ∈ᵥ β ∧ y ∈ᵥ Y ∧
          EvalCandidate E D B R G β Y H ∧ SingEdge D H a y

theorem bd_imageRead {n : Nat} {E D L x y : Env.{u} n → V.{u}}
    (hE : Var E) (hD : Var D) (hL : Var L) (hx : Var x) (hy : Var y) :
    BD (fun v => ImageRead (E v) (D v) (L v) (x v) (y v)) := by
  unfold ImageRead
  apply BD.some hL
  apply BD.some hD.old
  apply BD.some hD.old.old
  apply BD.some hD.old.old.old
  apply BD.some Var.new.old.old.old
  apply BD.and (bd_singletonDomain hD.old.old.old.old.old Var.new.old.old.old Var.new.old.old.old.old)
  apply BD.and (bd_trans Var.new.old.old)
  apply BD.and (bd_ontoGraph Var.new.old.old.old Var.new.old.old Var.new.old)
  apply BD.and (bd_singEdge hD.old.old.old.old.old Var.new.old .new hx.old.old.old.old.old)
  apply BD.some hD.old.old.old.old.old
  apply BD.some hD.old.old.old.old.old.old
  apply BD.and (bd_imageOrd hE.old.old.old.old.old.old.old hD.old.old.old.old.old.old.old
    hL.old.old.old.old.old.old.old Var.new.old.old.old.old.old.old Var.new.old)
  apply BD.and (bd_imageOrd hE.old.old.old.old.old.old.old hD.old.old.old.old.old.old.old
    hL.old.old.old.old.old.old.old Var.new.old.old .new)
  apply BD.some hD.old.old.old.old.old.old.old
  apply BD.some hD.old.old.old.old.old.old.old.old
  apply BD.and (BD.mem Var.new.old.old Var.new.old.old.old)
  apply BD.and (BD.mem hy.old.old.old.old.old.old.old.old.old Var.new.old)
  apply BD.and
  · exact bd_evalCandidate hE.old.old.old.old.old.old.old.old.old hD.old.old.old.old.old.old.old.old.old
      Var.new.old.old.old.old.old.old.old Var.new.old.old.old.old.old.old Var.new.old.old.old.old.old
      Var.new.old.old.old Var.new.old .new
  exact bd_singEdge hD.old.old.old.old.old.old.old.old.old .new Var.new.old.old hy.old.old.old.old.old.old.old.old.old

namespace Ladder
variable (A : Ladder.{u}) {f : A.Carrier → A.Carrier}

theorem J_ord_mem_height (hf : Good f) {K : V.{u}} (hK : K ∈ᵥ A.height) :
    J hf K ∈ᵥ A.height := by
  rw [← A.ordinal_fixed hf A.bridge_height_ordinal]
  exact ((elementary_J hf).mem (transitive hf) _ _).mpr hK

theorem imageOrd_actual (hf : Good f) {K : V.{u}} (hK : K ∈ᵥ A.height) :
    ImageOrd (A.finiteCode hf) A.D A.height K (J hf K) :=
  ⟨A.bridge_height_ordinal.trans _ (A.J_ord_mem_height hf hK),
    fun _ ha => (A.ordinalRead_iff hf ha hK).symm⟩

theorem imageOrd_eq (hf : Good f) {K B : V.{u}} (hK : K ∈ᵥ A.height)
    (h : ImageOrd (A.finiteCode hf) A.D A.height K B) : B = J hf K := by
  have e := A.imageOrd_actual hf hK
  exact V.ext (fun x => ⟨fun hx => (e.2 _ (h.1 _ hx)).mpr ((h.2 _ (h.1 _ hx)).mp hx),
    fun hx => (h.2 _ (e.1 _ hx)).mpr ((e.2 _ (e.1 _ hx)).mp hx)⟩)

theorem evalCandidate_actual (hf : Good f) {K R G : V.{u}}
    (hK : K ∈ᵥ A.height) (hR : V.Trans R) (hG : OntoGraph (A.finiteDomain 1 K) R G) :
    EvalCandidate (A.finiteCode hf) A.D (A.finiteDomain 1 K) R G
      (J hf K) (J hf R) (J hf G) := by
  have hg := (bd_ontoGraph.move (elementary_J hf) (transitive hf) _ _ _).mpr hG
  rw [A.finiteDomain_image hf 1 hK] at hg
  have βD := A.bridge_height_ordinal.self_sub _ (A.J_ord_mem_height hf hK)
  have hs (a : V.{u}) (ha : a ∈ᵥ J hf K) :
      sing a ∈ᵥ A.finiteDomain 1 (J hf K) :=
    (A.singleton_mem_domain βD).mpr ha
  have singD (a : V.{u}) (ha : a ∈ᵥ J hf K) :
      sing a ∈ᵥ A.D :=
    A.trans _ (A.finiteDomain_small 1 βD) _ (hs a ha)
  refine ⟨(Binary.move (elementary_J hf) (transitive hf)
    (R := fun a _ => V.Trans a) (fun hx _ => bd_trans hx) R R).mpr hR,⟨?_ ,?_⟩,?_⟩
  · intro a ha
    obtain ⟨y,hy,he⟩ := hg.1.2.1 _ (hs a ha)
    exact ⟨y,hy,sing a,singD a ha,rfl,he⟩
  · intro y hy
    obtain ⟨s,hs',he⟩ := hg.2 _ hy
    obtain ⟨hs₁,hs₂⟩ := (A.finiteDomain_mem 1 βD).mp hs'
    obtain ⟨a,rfl⟩ := finite_one hs₂
    have ha := hs₁ _ (mem_sing.mpr rfl)
    exact ⟨a,ha,sing a,singD a ha,rfl,he⟩
  · intro a ha b hb u hu v hv h1 h2
    obtain ⟨s,_,rfl,h1⟩ := h1
    obtain ⟨s,_,rfl,h2⟩ := h2
    exact A.memRead_iff hf
      (A.bridge_height_ordinal.trans _ (A.J_ord_mem_height hf hK) _ ha)
      (A.bridge_height_ordinal.trans _ (A.J_ord_mem_height hf hK) _ hb) hG.1 h1 h2

theorem singletonDomain_actual {K : V.{u}} (hK : K ∈ᵥ A.height) :
    SingletonDomain A.D (A.finiteDomain 1 K) K := by
  refine ⟨subset_sub _ _,fun s _ => ?_⟩
  rw [A.finiteDomain_mem 1 (A.bridge_height_ordinal.self_sub _ hK)]
  constructor
  · rintro ⟨h,hf⟩
    obtain ⟨a,rfl⟩ := finite_one hf
    exact ⟨a,h _ (mem_sing.mpr rfl),rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨fun _ e => (mem_sing.mp e).symm ▸ ha,finite_sing _⟩

theorem singletonDomain_eq {K B : V.{u}} (hK : K ∈ᵥ A.height)
    (h : SingletonDomain A.D B K) : B = A.finiteDomain 1 K := by
  have e := A.singletonDomain_actual hK
  exact V.ext (fun x => ⟨fun hx => (e.2 _ (h.1 _ hx)).mpr ((h.2 _ (h.1 _ hx)).mp hx),
    fun hx => (h.2 _ (e.1 _ hx)).mpr ((e.2 _ (e.1 _ hx)).mp hx)⟩)

theorem ground_enum {j : A.Carrier → A.Carrier} (hj : Start j) {x : V.{u}}
    (hx : x ∈ᵥ A.D) :
    ∃ K R G i, K ∈ᵥ A.height ∧ R ∈ᵥ A.D ∧ G ∈ᵥ A.D ∧ i ∈ᵥ K ∧
      V.Trans R ∧ OntoGraph (A.finiteDomain 1 K) R G ∧ SingEdge A.D G i x := by
  classical
  obtain ⟨n,hn⟩ := A.bounded hx
  obtain ⟨k,F,hko,hF⟩ := A.enumeration hj n
  let K := A.inc k
  let R := A.level n
  have hK : K ∈ᵥ A.height := (A.bridge_height_ordinal.at_stage hko).mp (A.inside k)
  have hKd : K ∈ᵥ A.D := A.inside k
  let H (b : A.Carrier) := if A.inc (F •ᵣ b) ∈ᵥ R then A.inc (F •ᵣ b) else x
  have hH (b : A.Carrier) : H b ∈ᵥ R := by
    unfold H
    split
    · assumption
    · exact hn
  have surj (y : V.{u}) (hy : y ∈ᵥ R) :
      ∃ b : A.Carrier, A.inc b ∈ᵥ K ∧ H b = y := by
    obtain ⟨z,rfl⟩ := A.exists_inc (A.level_sub n _ hy)
    have hy' : z ∈ᵣ L[n] := by change A.inc z ∈ᵥ A.inc L[n]; rwa [A.inc_level]
    obtain ⟨b,hb,he⟩ := hF z hy'
    exact ⟨b,hb,by simp only [H,he,ite_eq_left hy]⟩
  have hRange : A.singletonRange K H = R := by
    apply V.ext
    intro y
    rw [singletonRange,mem_collect]
    exact ⟨fun ⟨b,e⟩ => e ▸ hH b.val,fun hy =>
      let ⟨b,hb,e⟩ := surj y hy; ⟨⟨b,hb⟩,e⟩⟩
  let G := A.singletonTable K H
  have hGraph := A.singletonTable_graph hKd H
  rw [hRange] at hGraph
  have hOnto : OntoGraph (A.finiteDomain 1 K) R G := by
    refine ⟨hGraph,fun y hy => ?_⟩
    obtain ⟨b,hb,he⟩ := surj y hy
    exact ⟨sing (A.inc b),(A.singleton_mem_domain hKd).mpr hb,
      (A.singletonTable_edge b y).mpr ⟨hb,he⟩⟩
  obtain ⟨k',hk'⟩ := A.bounded (A.finiteDomain_small 1 hKd)
  let l := max k' n
  have hbound : Sub G (A.level l) := by
    intro p hp
    obtain ⟨s,hs,y,hy,rfl⟩ := hGraph.1 _ hp
    exact (A.limit l).op_closed
      (A.level_trans l _ (A.mono (Nat.le_max_left ..) _ hk') _ hs)
      (A.mono (Nat.le_max_right ..) _ hy)
  have hGd : G ∈ᵥ A.D := mem_stage.mpr ⟨A.κ l,(A.union _).mpr ⟨l+1,A.next l⟩,hbound⟩
  obtain ⟨b,hb,hbx⟩ := surj x hn
  have hs := A.trans _ (A.finiteDomain_small 1 hKd) _ ((A.singleton_mem_domain hKd).mpr hb)
  exact ⟨K,R,G,A.inc b,hK,A.level_mem n,hGd,hb,A.level_trans n,hOnto,
    sing (A.inc b),hs,rfl,(A.singletonTable_edge b x).mpr ⟨hb,hbx⟩⟩

theorem J_mem_D (hf : Good f) {x : V.{u}} (hx : x ∈ᵥ A.D) : J hf x ∈ᵥ A.D := by
  rw [← A.J_height hf]
  exact ((elementary_J hf).mem (transitive hf) _ _).mpr hx

theorem J_singEdge (hf : Good f) {G a x : V.{u}} (h : SingEdge A.D G a x) :
    SingEdge A.D (J hf G) (J hf a) (J hf x) := by
  let w : Env 4 := push A.D (push G (push a (push x Fin.elim0)))
  have e := (BD.move (elementary_J hf) (transitive hf)
    (bd_singEdge (n := 4) ⟨0,fun _ => rfl⟩ ⟨1,fun _ => rfl⟩
      ⟨2,fun _ => rfl⟩ ⟨3,fun _ => rfl⟩) w).mpr h
  change SingEdge (J hf A.D) (J hf G) (J hf a) (J hf x) at e
  rwa [A.J_height hf] at e

theorem imageRead_iff {j : A.Carrier → A.Carrier} (hj : Start j)
    (hf : Good f) {x y : V.{u}} (hx : x ∈ᵥ A.D) :
    ImageRead (A.finiteCode hf) A.D A.height x y ↔ y = J hf x := by
  constructor
  · rintro ⟨K,hK,B,hB,R,hR,G,hG,i,hi,hs,ht,hO,he,β,hβ,a,ha,hβ',ha',Y,hY,H,hH,hab,hy,hcan,hev⟩
    have eB := A.singletonDomain_eq hK hs
    subst B
    have hi' := A.bridge_height_ordinal.trans _ hK _ hi
    have eβ := A.imageOrd_eq hf hK hβ'
    have ea := A.imageOrd_eq hf hi' ha'
    subst β
    subst a
    have hxR : x ∈ᵥ R := by
      obtain ⟨s,_,rfl,he⟩ := he
      exact (hO.1.typed he).2
    have hxJR := ((elementary_J hf).mem (transitive hf) _ _).mpr hxR
    have hact := A.evalCandidate_actual hf hK ht hO
    exact (hact.unique hcan _ hab _ hxJR _ hy (A.J_singEdge hf he) hev).symm
  · rintro rfl
    obtain ⟨K,R,G,i,hK,hR,hG,hi,ht,hO,he⟩ := A.ground_enum hj hx
    have hKd := A.bridge_height_ordinal.self_sub _ hK
    have hi' := A.bridge_height_ordinal.trans _ hK _ hi
    have hid := A.bridge_height_ordinal.self_sub _ hi'
    have hxR : x ∈ᵥ R := by
      obtain ⟨s,_,rfl,he⟩ := he
      exact (hO.1.typed he).2
    exact ⟨K,hK,A.finiteDomain 1 K,A.finiteDomain_small 1 hKd,R,hR,G,hG,
      i,hi,A.singletonDomain_actual hK,ht,hO,he,
      J hf K,A.J_mem_D hf hKd,J hf i,A.J_mem_D hf hid,
      A.imageOrd_actual hf hK,A.imageOrd_actual hf hi',
      J hf R,A.J_mem_D hf hR,J hf G,A.J_mem_D hf hG,
      ((elementary_J hf).mem (transitive hf) _ _).mpr hi,
      ((elementary_J hf).mem (transitive hf) _ _).mpr hxR,
      A.evalCandidate_actual hf hK ht hO,A.J_singEdge hf he⟩

/-- The rank map is recovered uniquely from the bounded image certificate.
All ambient collapse/target recovery results below are consequences. -/
theorem finiteCode_restrict_eq {j : A.Carrier → A.Carrier} (hj : Start j)
    {g : A.Carrier → A.Carrier} (hf : Good f) (hg : Good g)
    (he : A.finiteCode hf = A.finiteCode hg) : f = g := by
  funext x
  apply A.inc_inj
  have h := (A.imageRead_iff hj hf (A.inside x)).mpr (rfl : J hf (A.inc x) = _)
  rw [he] at h
  have e := (A.imageRead_iff hj hg (A.inside x)).mp h
  rwa [A.J_inc hf,A.J_inc hg] at e

theorem finiteCode_eq_iff {j : A.Carrier → A.Carrier} (hj : Start j)
    {g : A.Carrier → A.Carrier} (hf : Good f) (hg : Good g) :
    A.finiteCode hf = A.finiteCode hg ↔ f = g := by
  constructor
  · exact A.finiteCode_restrict_eq hj hf hg
  · intro e
    subst g
    rfl

theorem finiteCode_embedding_eq {j : A.Carrier → A.Carrier} (hj : Start j)
    {g : A.Carrier → A.Carrier} (hf : Good f) (hg : Good g)
    (he : A.finiteCode hf = A.finiteCode hg) : J hf = J hg := by
  have e := A.finiteCode_restrict_eq hj hf hg he
  subst g
  rfl

theorem finiteCode_target_eq {j : A.Carrier → A.Carrier} (hj : Start j)
    {g : A.Carrier → A.Carrier} (hf : Good f) (hg : Good g)
    (he : A.finiteCode hf = A.finiteCode hg) : Ult hf = Ult hg := by
  have e := A.finiteCode_restrict_eq hj hf hg he
  subst g
  rfl

theorem ordinal_collapse_eq {j : A.Carrier → A.Carrier} (hj : Start j)
    {g : A.Carrier → A.Carrier} (hf : Good f) (hg : Good g)
    (he : A.finiteCode hf = A.finiteCode hg)
    (a : A.Carrier) (_ha : Ordinal (A.inc a)) (F : A.Carrier → V.{u}) :
    Rep.collapse hf ⟨a,F⟩ = Rep.collapse hg ⟨a,F⟩ := by
  have e := A.finiteCode_restrict_eq hj hf hg he
  subst g
  rfl

end Ladder
/-- Distinctness also holds for literal finite-support codes. -/
theorem I2.finite_distinct {j : V.{u} → V.{u}} {M} {κ lam : V.{u}}
    {P : Type v} {r : P → P → Prop} {c : P → Nat}
    (H : I2 j M κ lam) (hc : Function.Injective c) (hr : Strict r) :
    Function.Injective (fun s => H.ladder.finiteCode (H.realize c r s).good) := by
  intro s t h
  have e := H.ladder.finiteCode_embedding_eq H.start
    (H.realize c r s).good (H.realize c r t).good h
  exact H.distinct hc hr (congrArg (derived lam) e)

end Mitchell
