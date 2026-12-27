import KYGroundCheckNames
import KYTailedNames
import KYCanonicalDecoder

/-! Recursive literal tail slicing inside an actual transitive ZF ground.
The only slicing parameter is the internally owned partial condition map. -/
namespace KYGroundModel.PriorTailSlice
open KYForcingNames GroundDischarge GroundHS GroundOrbit GroundRank
open KaragilaYuan.InternalLos
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1200000

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

/-- One row of the genuine condition-filtered name graph. -/
def Row (L G a z : ZFSet.{u}) : Prop :=
  ∃ q b p s, ZFSet.pair q b ∈ a ∧ ZFSet.pair q p ∈ L ∧
    ZFSet.pair b s ∈ G ∧ z = ZFSet.pair p s

def rowAt {n} (L G a z : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex ((pairMemAt a.succ.succ.succ.succ 3 2).and
    ((pairMemAt L.succ.succ.succ.succ 3 1).and
    ((pairMemAt G.succ.succ.succ.succ 2 0).and (pairAt z.succ.succ.succ.succ 1 0)))))))

include M in
theorem realize_rowAt {n} (L G a z : Fin n) (e : Fin n → T) :
    realize GroundMem (rowAt L G a z) e ↔ Row (e L).val (e G).val (e a).val (e z).val := by
  simp only [rowAt,Row,realize,realize_pairMemAt C M,ground_realize_pairAt C M]
  constructor
  · rintro ⟨q,b,p,s,hq,hp,hs,he⟩
    exact ⟨q.val,b.val,p.val,s.val,hq,hp,hs,he⟩
  · rintro ⟨q,b,p,s,hq,hp,hs,he⟩
    exact ⟨⟨q,(pair_components_ground C (e a).property hq).1⟩,
      ⟨b,(pair_components_ground C (e a).property hq).2⟩,
      ⟨p,(pair_components_ground C (e L).property hp).2⟩,
      ⟨s,(pair_components_ground C (e G).property hs).2⟩,hq,hp,hs,he⟩

structure Table (L D G : ZFSet.{u}) : Prop where
  total : ∀ a ∈ D, ∃ s, ZFSet.pair a s ∈ G
  shape : ∀ z ∈ G, ∃ a ∈ D, ∃ s, z = ZFSet.pair a s
  row : ∀ a s, ZFSet.pair a s ∈ G → ∀ z, z ∈ s ↔ Row L G a z

def tableAt {n} (L D G : Fin n) : Formula n :=
  (Axioms.all (Axioms.imp (.mem 0 D.succ) (.ex (pairMemAt G.succ.succ 1 0)))).and
  ((Axioms.all (Axioms.imp (.mem 0 G.succ)
    (.ex (.ex ((Formula.mem 1 D.succ.succ.succ).and (pairAt 2 1 0)))))).and
  (Axioms.all (Axioms.all (Axioms.imp (pairMemAt G.succ.succ 1 0)
    (Axioms.all (Axioms.equiv (.mem 0 1) (rowAt L.succ.succ.succ G.succ.succ.succ 2 0)))))))

include M in
theorem realize_tableAt {n} (L D G : Fin n) (e : Fin n → T) :
    realize GroundMem (tableAt L D G) e ↔ Table (e L).val (e D).val (e G).val := by
  simp only [tableAt,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,realize,
    realize_pairMemAt C M,ground_realize_pairAt C M,realize_rowAt C M]
  constructor
  · rintro ⟨ht,hp,hr⟩
    constructor
    · intro a ha
      obtain ⟨s,hs⟩ := ht ⟨a,C.transitive ha (e D).property⟩ ha
      exact ⟨s.val,hs⟩
    · intro z hz
      obtain ⟨a,s,ha,he⟩ := hp ⟨z,C.transitive hz (e G).property⟩ hz
      exact ⟨a.val,ha,s.val,he⟩
    · intro a s h z
      obtain ⟨hag,hsg⟩ := pair_components_ground C (e G).property h
      constructor
      · intro hz
        exact (hr ⟨a,hag⟩ ⟨s,hsg⟩ h ⟨z,C.transitive hz hsg⟩).1 hz
      · intro hz
        obtain ⟨q,b,p,t,ha,hp,ht,he⟩ := hz
        have hpg := (pair_components_ground C (e L).property hp).2
        have htg := (pair_components_ground C (e G).property ht).2
        exact (hr ⟨a,hag⟩ ⟨s,hsg⟩ h ⟨z,he.symm ▸ rawPair_ground C M hpg htg⟩).2
          ⟨q,b,p,t,ha,hp,ht,he⟩
  · intro h
    refine ⟨?_,?_,fun a s hs z => h.row a.val s.val hs z.val⟩
    · intro a ha
      obtain ⟨s,hs⟩ := h.total a.val ha
      exact ⟨⟨s,(pair_components_ground C (e G).property hs).2⟩,hs⟩
    · intro z hz
      obtain ⟨a,ha,s,he⟩ := h.shape z.val hz
      have hp : ZFSet.pair a s ∈ (e G).val := he ▸ (show z.val ∈ (e G).val from hz)
      exact ⟨⟨a,C.transitive ha (e D).property⟩,
        ⟨s,(pair_components_ground C (e G).property hp).2⟩,ha,he⟩

theorem child_mem {D a q b : ZFSet.{u}} (hD : D.IsTransitive) (ha : a ∈ D)
    (he : ZFSet.pair q b ∈ a) : b ∈ D :=
  hD.mem_trans (ZFSet.mem_pair.2 (.inr rfl))
    (hD.mem_trans (ZFSet.mem_pair.2 (.inr rfl)) (hD.mem_trans he ha))

/-- Local tables give exactly the same values on every common input, even
when the two tables are on different transitive domains. -/
theorem tables_agree {L D E G J : ZFSet.{u}}
    (hD : D.IsTransitive) (hE : E.IsTransitive) (hG : Table L D G) (hJ : Table L E J)
    (a : ZFSet.{u}) (s t : ZFSet.{u}) (hs : ZFSet.pair a s ∈ G)
    (ht : ZFSet.pair a t ∈ J) : s = t := by
  induction a using (InvImage.wf ZFSet.rank wellFounded_lt).induction generalizing s t with
  | h a ih =>
    obtain ⟨a',ha',s',ee⟩ := hG.shape _ hs
    obtain ⟨a'',ha'',t',ee'⟩ := hJ.shape _ ht
    have haD : a ∈ D := (ZFSet.pair_inj.1 ee).1.symm ▸ ha'
    have haE : a ∈ E := (ZFSet.pair_inj.1 ee').1.symm ▸ ha''
    ext z
    rw [hG.row a s hs z,hJ.row a t ht z]
    constructor
    · rintro ⟨q,b,p,v,hqb,hqp,hbv,he⟩
      obtain ⟨w,hw⟩ := hJ.total _ (child_mem hE haE hqb)
      have ev := ih b (CanonicalDecoder.child_rank_lt hqb) v w hbv hw
      exact ⟨q,b,p,w,hqb,hqp,hw,ev ▸ he⟩
    · rintro ⟨q,b,p,w,hqb,hqp,hbw,he⟩
      obtain ⟨v,hv⟩ := hG.total _ (child_mem hD haD hqb)
      have ev := ih b (CanonicalDecoder.child_rank_lt hqb) v w hv hbw
      exact ⟨q,b,p,v,hqb,hqp,hv,ev.symm ▸ he⟩

private theorem table_unique {L D G J : ZFSet.{u}}
    (hD : D.IsTransitive) (hG : Table L D G) (hJ : Table L D J) : G = J := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨a,ha,s,rfl⟩ := hG.shape z hz
    obtain ⟨t,ht⟩ := hJ.total a ha
    exact (tables_agree hD hD hG hJ a s t hz ht).symm ▸ ht
  · intro hz
    obtain ⟨a,ha,t,rfl⟩ := hJ.shape z hz
    obtain ⟨s,hs⟩ := hG.total a ha
    exact (tables_agree hD hD hG hJ a s t hs hz) ▸ hs

private theorem hull_unique {a D E : T} (hD : rootExact C a D) (hE : rootExact C a E) : D=E :=
  Subtype.ext (ZFSet.ext fun _ => ⟨fun h => hD.2.2 E hE.1 hE.2.1 h,
    fun h => hE.2.2 D hD.1 hD.2.1 h⟩)

include M in
private theorem insert_ground {a b : ZFSet.{u}} (ha : a∈C.ground) (hb : b∈C.ground) :
    insert a b∈C.ground := by
  rw [show insert a b = ZFSet.sUnion ({({a} : ZFSet.{u}),b} : ZFSet.{u}) by
    apply ZFSet.ext; intro x; simp [ZFSet.mem_insert_iff,ZFSet.mem_singleton]]
  exact sUnion_ground C M (pair_ground C M (singleton_ground C M ha) hb)

include M in
private theorem hull_split (a D : T) (hD : rootExact C a D) (x : ZFSet.{u}) :
    x ∈ D.val ↔ x = a.val ∨ ∃ b E : T, b.val ∈ a.val ∧ rootExact C b E ∧ x ∈ E.val := by
  obtain ⟨Y,hY,hY'⟩ := replace_ground_range C M a rootOut Fin.elim0 (by
    intro b _
    obtain ⟨E,hE⟩ := exists_least_ground_transitive C M b
    refine ⟨E,(realize_leastTransAt C 1 0 _).2 hE,fun E' he => ?_⟩
    exact hull_unique C ((realize_leastTransAt C 1 0 _).1 he) hE)
  have read (E : T) : E.val ∈ Y ↔ ∃ b : T, b.val ∈ a.val ∧ rootExact C b E :=
    (hY' E).trans (exists_congr fun b => Iff.rfl.and (realize_leastTransAt C 1 0 _))
  let V : T := ⟨insert a.val (ZFSet.sUnion Y),insert_ground C M a.property (sUnion_ground C M hY)⟩
  have hV (x : ZFSet.{u}) : x ∈ V.val ↔ x = a.val ∨
      ∃ b E : T, b.val ∈ a.val ∧ rootExact C b E ∧ x ∈ E.val := by
    change x ∈ insert a.val (ZFSet.sUnion Y) ↔ _
    rw [ZFSet.mem_insert_iff,ZFSet.mem_sUnion]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨e,he,hx⟩
      let E : T := ⟨e,C.transitive he hY⟩
      obtain ⟨b,hb,hE⟩ := (read E).1 he
      exact ⟨b,E,hb,hE,hx⟩
    · rintro ⟨b,E,hb,hE,hx⟩
      exact ⟨E.val,(read E).2 ⟨b,hb,hE⟩,hx⟩
  have hTrans : V.val.IsTransitive := by
    intro x hx z hz
    rcases (hV x).1 hx with rfl|⟨b,E,hb,hE,hx⟩
    · let b : T := ⟨z,C.transitive hz a.property⟩
      obtain ⟨E,hE⟩ := exists_least_ground_transitive C M b
      exact (hV z).2 (.inr ⟨b,E,hz,hE,hE.1⟩)
    · exact (hV z).2 (.inr ⟨b,E,hb,hE,hE.2.1.mem_trans hz hx⟩)
  refine ⟨fun hx => (hV x).1 (hD.2.2 V ((hV _).2 (.inl rfl)) hTrans hx),?_⟩
  rintro (rfl|⟨b,E,hb,hE,hx⟩)
  · exact hD.1
  · exact hE.2.2 D (hD.2.1.mem_trans hb hD.1) hD.2.1 hx

def certOut : Formula 3 := .ex ((leastTransAt 2 0).and (tableAt 3 0 1))
private def par (L : T) : Fin 1 → T := extend L Fin.elim0

include M in
theorem realize_certOut (L a G : T) :
    realize GroundMem certOut (extend G (extend a (par C L))) ↔
    ∃ D : T, rootExact C a D ∧ Table L.val D.val G.val := by
  simp only [certOut,realize,realize_leastTransAt C,realize_tableAt C M]
  rfl

def liveAt {n} (L w : Fin n) : Formula n :=
  .ex (.ex (.ex ((pairAt w.succ.succ.succ 2 1).and (pairMemAt L.succ.succ.succ 2 0))))

def putAt {n} (L G w z : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex ((pairAt w.succ.succ.succ.succ 3 2).and
    ((pairMemAt L.succ.succ.succ.succ 3 1).and
    ((pairMemAt G.succ.succ.succ.succ 2 0).and (pairAt z.succ.succ.succ.succ 1 0)))))))

def Live (L w : ZFSet.{u}) : Prop := ∃ q b p, w = ZFSet.pair q b ∧ ZFSet.pair q p ∈ L

def Put (L G w z : ZFSet.{u}) : Prop := ∃ q b p s,
  w = ZFSet.pair q b ∧ ZFSet.pair q p ∈ L ∧ ZFSet.pair b s ∈ G ∧ z = ZFSet.pair p s

private theorem components {w q b : ZFSet.{u}} (hw : w ∈ C.ground)
    (he : w = ZFSet.pair q b) : q ∈ C.ground ∧ b ∈ C.ground := by
  rw [he] at hw
  have h := C.transitive (ZFSet.mem_pair.2 (.inr rfl) : ({q,b} : ZFSet.{u}) ∈ ZFSet.pair q b) hw
  exact ⟨C.transitive (ZFSet.mem_pair.2 (.inl rfl)) h,C.transitive (ZFSet.mem_pair.2 (.inr rfl)) h⟩

include M in
theorem realize_liveAt {n} (L w : Fin n) (e : Fin n → T) :
    realize GroundMem (liveAt L w) e ↔ Live (e L).val (e w).val := by
  simp only [liveAt,Live,realize,realize_pairMemAt C M,ground_realize_pairAt C M]
  constructor
  · exact fun ⟨q,b,p,he,hp⟩ => ⟨q.val,b.val,p.val,he,hp⟩
  · rintro ⟨q,b,p,he,hp⟩
    obtain ⟨hq,hb⟩ := components C (e w).property he
    have hpg := (pair_components_ground C (e L).property hp).2
    exact ⟨⟨q,hq⟩,⟨b,hb⟩,⟨p,hpg⟩,he,hp⟩

include M in
theorem realize_putAt {n} (L G w z : Fin n) (e : Fin n → T) :
    realize GroundMem (putAt L G w z) e ↔ Put (e L).val (e G).val (e w).val (e z).val := by
  simp only [putAt,Put,realize,realize_pairMemAt C M,ground_realize_pairAt C M]
  constructor
  · exact fun ⟨q,b,p,s,he,hp,hs,hz⟩ => ⟨q.val,b.val,p.val,s.val,he,hp,hs,hz⟩
  · rintro ⟨q,b,p,s,he,hp,hs,hz⟩
    obtain ⟨hq,hb⟩ := components C (e w).property he
    exact ⟨⟨q,hq⟩,⟨b,hb⟩,⟨p,(pair_components_ground C (e L).property hp).2⟩,
      ⟨s,(pair_components_ground C (e G).property hs).2⟩,he,hp,hs,hz⟩

def Functional (L : ZFSet.{u}) : Prop :=
  ∀ q p p', ZFSet.pair q p ∈ L → ZFSet.pair q p' ∈ L → p=p'


include M in
private theorem rank_le_of_hull (a D : T) (hD : rootExact C a D) {x : ZFSet.{u}} (hx : x ∈ D.val) :
    x.rank ≤ a.val.rank := by
  suffices h : ∀ a : ZFSet.{u}, ∀ ha : a ∈ C.ground, ∀ D : T, rootExact C ⟨a,ha⟩ D →
      x ∈ D.val → x.rank ≤ a.rank by
    exact h a.val a.property D hD hx
  intro a
  induction a using ZFSet.mem_wf.induction with
  | h a ih =>
    intro ha D hD hx
    rcases (hull_split C M ⟨a,ha⟩ D hD x).1 hx with rfl|⟨b,E,hb,hE,hx⟩
    · exact le_rfl
    · exact (ih b.val hb b.property E hE hx).trans (ZFSet.rank_lt_of_mem hb).le

include M in
/-- All transformed rows are obtained by Separation and functional
Replacement in the prior ground. No external map is declared admitted. -/
theorem exists_table (L a : T) (hL : Functional L.val) :
    ∃ D G : T, rootExact C a D ∧ Table L.val D.val G.val := by
  suffices h : ∀ a : ZFSet.{u}, ∀ ha : a ∈ C.ground,
      ∃ D G : T, rootExact C ⟨a,ha⟩ D ∧ Table L.val D.val G.val by
    exact h a.val a.property
  intro a
  induction a using ZFSet.mem_wf.induction with
  | h a ih =>
    intro ha
    let ac : T := ⟨a,ha⟩
    obtain ⟨D,hD⟩ := exists_least_ground_transitive C M ac
    obtain ⟨Y,hY,hY'⟩ := replace_ground_range C M ac certOut (par C L) (by
      intro b hb
      obtain ⟨E,G,hE,hG⟩ := ih b.val hb b.property
      refine ⟨G,(realize_certOut C M L b G).2 ⟨E,hE,hG⟩,?_⟩
      intro J hj
      obtain ⟨E',hE',hJ⟩ := (realize_certOut C M L b J).1 hj
      rw [hull_unique C hE' hE] at hJ
      exact Subtype.ext (table_unique hE.2.1 hJ hG))
    have read (J : T) : J.val ∈ Y ↔ ∃ b : T, b.val ∈ a ∧ ∃ E : T,
        rootExact C b E ∧ Table L.val E.val J.val :=
      (hY' J).trans (exists_congr fun b => Iff.rfl.and (realize_certOut C M L b J))
    let G : T := ⟨ZFSet.sUnion Y,sUnion_ground C M hY⟩
    have get {x s : ZFSet.{u}} (hs : ZFSet.pair x s ∈ G.val) : ∃ b E J : T,
        b.val ∈ a ∧ rootExact C b E ∧ Table L.val E.val J.val ∧ ZFSet.pair x s ∈ J.val := by
      obtain ⟨j,hj,hs⟩ := ZFSet.mem_sUnion.1 hs
      let J : T := ⟨j,C.transitive hj hY⟩
      obtain ⟨b,hb,E,hE,hT⟩ := (read J).1 hj
      exact ⟨b,E,J,hb,hE,hT,hs⟩
    have add {x s : ZFSet.{u}} (b E J : T) (hb : b.val ∈ a) (hE : rootExact C b E)
        (hJ : Table L.val E.val J.val) (hs : ZFSet.pair x s ∈ J.val) :
        ZFSet.pair x s ∈ G.val :=
      ZFSet.mem_sUnion.2 ⟨J.val,(read J).2 ⟨b,hb,E,hE,hJ⟩,hs⟩
    have funG : Functional G.val := by
      intro x s t hs ht
      obtain ⟨_,E,J,_,hE,hJ,hs⟩ := get hs
      obtain ⟨_,E',J',_,hE',hJ',ht⟩ := get ht
      exact tables_agree hE.2.1 hE'.2.1 hJ hJ' x s t hs ht
    have priorValue (x : ZFSet.{u}) (hx : x ∈ D.val) (hne : x ≠ a) :
        ∃ s, ZFSet.pair x s ∈ G.val := by
      rcases (hull_split C M ac D hD x).1 hx with he|⟨b,E,hb,hE,hx⟩
      · exact (hne he).elim
      · obtain ⟨E',J,hE',hJ⟩ := ih b.val hb b.property
        rw [hull_unique C hE hE'] at hx
        obtain ⟨s,hs⟩ := hJ.total x hx
        exact ⟨s,add b E' J hb hE' hJ hs⟩
    let V : T := ⟨ZFSet.sep (Live L.val) a,
      sep_ground_of_definable C M ha
        ⟨1,liveAt 1 0,par C L,fun x _ => (realize_liveAt C M 1 0 (extend x (par C L))).symm⟩⟩
    let env : Fin 2 → T := extend L (extend G Fin.elim0)
    obtain ⟨S,hS,hS'⟩ := replace_ground_range C M V (putAt 2 3 1 0) env (by
      intro w hw
      obtain ⟨hWa,q,b,p,hq,hp⟩ := ZFSet.mem_sep.1 hw
      have hqb : ZFSet.pair q b ∈ a := hq ▸ hWa
      obtain ⟨s,hs⟩ := priorValue b (child_mem hD.2.1 hD.1 hqb)
        (ne_of_lt (CanonicalDecoder.child_rank_lt hqb) ∘ congrArg ZFSet.rank)
      let z : T := ⟨ZFSet.pair p s,rawPair_ground C M (pair_components_ground C L.property hp).2
        (pair_components_ground C G.property hs).2⟩
      refine ⟨z,(realize_putAt C M 2 3 1 0 (extend z (extend w env))).2 ⟨q,b,p,s,hq,hp,hs,rfl⟩,?_⟩
      intro z' hz'
      obtain ⟨q',b',p',s',hq',hp',hs',he⟩ := (realize_putAt C M 2 3 1 0
        (extend z' (extend w env))).1 hz'
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 (hq'.symm.trans hq)
      obtain rfl := hL _ _ _ hp' hp
      obtain rfl := funG _ _ _ hs' hs
      exact Subtype.ext he)
    have hRow (z : ZFSet.{u}) : z ∈ S ↔ Row L.val G.val a z := by
      constructor
      · intro hz
        let z' : T := ⟨z,C.transitive hz hS⟩
        obtain ⟨w,hw,hpz⟩ := (hS' z').1 hz
        obtain ⟨q,b,p,s,he,hp,hs,hz⟩ := (realize_putAt C M 2 3 1 0
          (extend z' (extend w env))).1 hpz
        exact ⟨q,b,p,s,he ▸ (ZFSet.mem_sep.1 hw).1,hp,hs,hz⟩
      · rintro ⟨q,b,p,s,hqb,hp,hs,rfl⟩
        let w : T := ⟨ZFSet.pair q b,C.transitive hqb ha⟩
        let z : T := ⟨ZFSet.pair p s,rawPair_ground C M (pair_components_ground C L.property hp).2
          (pair_components_ground C G.property hs).2⟩
        exact (hS' z).2 ⟨w,ZFSet.mem_sep.2 ⟨hqb,q,b,p,rfl,hp⟩,
          (realize_putAt C M 2 3 1 0 (extend z (extend w env))).2 ⟨q,b,p,s,rfl,hp,hs,rfl⟩⟩
    let J : T := ⟨insert (ZFSet.pair a S) G.val,
      insert_ground C M (rawPair_ground C M ha hS) G.property⟩
    have unchanged {b s : ZFSet.{u}} (hne : b ≠ a) :
        ZFSet.pair b s ∈ J.val ↔ ZFSet.pair b s ∈ G.val := by
      change _ ∈ insert (ZFSet.pair a S) G.val ↔ _
      rw [ZFSet.mem_insert_iff]
      exact ⟨fun h => h.elim (fun e => (hne (ZFSet.pair_inj.1 e).1).elim) id,Or.inr⟩
    have rankKey {x s : ZFSet.{u}} (hs : ZFSet.pair x s ∈ J.val) : x.rank ≤ a.rank := by
      rcases ZFSet.mem_insert_iff.1 hs with he|he
      · exact (ZFSet.pair_inj.1 he).1.symm ▸ (show a.rank ≤ a.rank from le_rfl)
      · obtain ⟨b,E,F,hb,hE,hF,hs⟩ := get he
        obtain ⟨v,hv,t,e⟩ := hF.shape _ hs
        have hx : x ∈ E.val := (ZFSet.pair_inj.1 e).1.symm ▸ hv
        exact (rank_le_of_hull C M b E hE hx).trans (ZFSet.rank_lt_of_mem hb).le
    have rowsUnchanged {x s : ZFSet.{u}} (hs : ZFSet.pair x s ∈ J.val) (z : ZFSet.{u}) :
        Row L.val J.val x z ↔ Row L.val G.val x z := by
      constructor
      · rintro ⟨q,b,p,v,hqb,hp,hbv,he⟩
        have hlt := (CanonicalDecoder.child_rank_lt hqb).trans_le (rankKey hs)
        exact ⟨q,b,p,v,hqb,hp,(unchanged (ne_of_lt hlt ∘ congrArg ZFSet.rank)).1 hbv,he⟩
      · rintro ⟨q,b,p,v,hqb,hp,hbv,he⟩
        exact ⟨q,b,p,v,hqb,hp,ZFSet.mem_insert_iff.2 (.inr hbv),he⟩
    refine ⟨D,J,hD,⟨?_,?_,?_⟩⟩
    · intro x hx
      by_cases he : x = a
      · subst x
        exact ⟨S,ZFSet.mem_insert_iff.2 (.inl rfl)⟩
      · obtain ⟨s,hs⟩ := priorValue x hx he
        exact ⟨s,ZFSet.mem_insert_iff.2 (.inr hs)⟩
    · intro z hz
      rcases ZFSet.mem_insert_iff.1 hz with he|hz
      · exact ⟨a,hD.1,S,he⟩
      · obtain ⟨j,hj,hz⟩ := ZFSet.mem_sUnion.1 hz
        obtain ⟨b,hb,E,hE,hF⟩ := (read ⟨j,C.transitive hj hY⟩).1 hj
        obtain ⟨x,hx,s,he⟩ := hF.shape z hz
        exact ⟨x,(hull_split C M ac D hD x).2 (.inr ⟨b,E,hb,hE,hx⟩),s,he⟩
    · intro x s hs z
      rw [rowsUnchanged hs]
      rcases ZFSet.mem_insert_iff.1 hs with he|hOld
      · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 he
        exact hRow z
      · obtain ⟨b,E,F,hb,hE,hF,hs⟩ := get hOld
        obtain ⟨x',hx,s',he⟩ := hF.shape _ hs
        have hxE : x ∈ E.val := (ZFSet.pair_inj.1 he).1.symm ▸ hx
        rw [hF.row x s hs z]
        constructor
        · rintro ⟨q,v,p,t,hq,hp,ht,he⟩
          exact ⟨q,v,p,t,hq,hp,add b E F hb hE hF ht,he⟩
        · rintro ⟨q,v,p,t,hq,hp,ht,he⟩
          obtain ⟨t',ht'⟩ := hF.total v (child_mem hE.2.1 hxE hq)
          have ev := funG _ _ _ ht (add b E F hb hE hF ht')
          exact ⟨q,v,p,t',hq,hp,ht',ev ▸ he⟩

#print axioms exists_table


variable {Q R : Type u} (enc : Q → ZFSet.{u})
variable (inj : Function.Injective enc) (split : Q → P × R) (H : Set R)

noncomputable def conditional (x : Name Q) : Name P := Name.tailSlice H (Name.relabel split x)

theorem mem_entries_conditional (x : Name Q) (p : P) (y : Name P) :
    (p,y) ∈ (conditional split H x).entries ↔
    ∃ q z, (q,z) ∈ x.entries ∧ (split q).1 = p ∧ (split q).2 ∈ H ∧ conditional split H z = y := by
  rw [conditional,Name.mem_entries_tailSlice]
  constructor
  · rintro ⟨r,hr,w,hw,he⟩
    rw [Name.entries_relabel] at hw
    obtain ⟨⟨q,z⟩,hz,hel⟩ := hw
    have hpr : split q = (p,r) := congrArg Prod.fst hel
    have hw' : Name.relabel split z = w := congrArg Prod.snd hel
    exact ⟨q,z,hz,congrArg Prod.fst hpr,(congrArg Prod.snd hpr).symm ▸ hr,
      (congrArg (Name.tailSlice H) hw').trans he⟩
  · rintro ⟨q,z,hz,hp,hr,rfl⟩
    refine ⟨(split q).2,hr,Name.relabel split z,?_,rfl⟩
    rw [Name.entries_relabel]
    exact ⟨(q,z),hz,Prod.ext (Prod.ext hp rfl) rfl⟩

/-- Each row of the recursively formed table decodes to the actual
conditional tail restriction, rather than just a bisimilar hand-coded proxy. -/
theorem decode_from_table (D₀ : RootCoding C) {L D G : T}
    (hL : ∀ q p, ZFSet.pair (enc q) p ∈ L.val ↔ (split q).2 ∈ H ∧ p = C.condCode (split q).1)
    (hD : D.val.IsTransitive) (hG : Table L.val D.val G.val)
    {a s : ZFSet.{u}} {x : Name Q} (ha : a ∈ D.val) (hs : ZFSet.pair a s ∈ G.val)
    (hax : CanonicalDecoder.decode enc inj a = some x) :
    C.decode s = some (conditional split H x) := by
  induction a using (InvImage.wf ZFSet.rank wellFounded_lt).induction generalizing s x with
  | h a ih =>
    have step (q : Q) (b t : ZFSet.{u}) (y : Name Q) (hb : ZFSet.pair (enc q) b ∈ a)
        (ht : ZFSet.pair b t ∈ G.val) (hby : CanonicalDecoder.decode enc inj b = some y) :
        C.decode t = some (conditional split H y) :=
      ih b (CanonicalDecoder.child_rank_lt hb) (child_mem hD ha hb) ht hby
    have read (w : ZFSet.{u}) (hw : w ∈ s) : ∃ (q : Q) (b t : ZFSet.{u}) (y : Name Q),
        ZFSet.pair (enc q) b ∈ a ∧ CanonicalDecoder.decode enc inj b = some y ∧
        (split q).2 ∈ H ∧ w = ZFSet.pair (C.condCode (split q).1) t ∧
          ZFSet.pair b t ∈ G.val := by
      obtain ⟨q₀,b,p,t,hqb,hqp,hbt,he⟩ := (hG.row a s hs w).1 hw
      obtain ⟨q,b',y,he',hy⟩ := ((CanonicalDecoder.decode_complete_iff enc inj a).1 ⟨x,hax⟩) _ hqb
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 he'
      obtain ⟨hh,rfl⟩ := (hL q p).1 hqp
      exact ⟨q,b,t,y,hqb,hy,hh,he,hbt⟩
    refine decode_literal_root C D₀ (pair_components_ground C G.property hs).2 ?_
      (conditional split H x) ?_
    · intro w hw
      obtain ⟨q,b,t,y,hqb,hy,hh,he,hbt⟩ := read w hw
      exact ⟨(split q).1,t,conditional split H y,he,step q b t y hqb hbt hy⟩
    · intro p z
      rw [mem_entries_conditional]
      constructor
      · rintro ⟨q,y,hy,hp,hh,rfl⟩
        obtain ⟨b,hb,hby⟩ := (CanonicalDecoder.decode_entries enc inj hax q y).1 hy
        obtain ⟨t,ht⟩ := hG.total b (child_mem hD ha hb)
        have hqp := (hL q (C.condCode (split q).1)).2 ⟨hh,rfl⟩
        have hwt : ZFSet.pair (C.condCode (split q).1) t ∈ s :=
          (hG.row a s hs _).2 ⟨enc q,b,_,t,hb,hqp,ht,rfl⟩
        exact ⟨t,hp ▸ hwt,step q b t y hb ht hby⟩
      · rintro ⟨t,ht,hdec⟩
        obtain ⟨q,b,t',y,hqb,hy,hh,he,hbt⟩ := read _ ht
        obtain ⟨hp,rfl⟩ := ZFSet.pair_inj.1 he
        exact ⟨q,y,(CanonicalDecoder.decode_entries enc inj hax q y).2 ⟨b,hqb,hy⟩,
          (D₀.conditionInjective hp).symm,hh,Option.some.inj ((step q b t y hqb hbt hy).symm.trans hdec)⟩

include M in
theorem exists_owned_tail_code (D₀ : RootCoding C) (L a : T) (hfunc : Functional L.val)
    (hL : ∀ q p, ZFSet.pair (enc q) p ∈ L.val ↔ (split q).2 ∈ H ∧ p = C.condCode (split q).1)
    {x : Name Q} (hax : CanonicalDecoder.decode enc inj a.val = some x) :
    ∃ s : T, C.decode s.val = some (conditional split H x) := by
  obtain ⟨D,G,hD,hG⟩ := exists_table C M L a hfunc
  obtain ⟨s,hs⟩ := hG.total a.val hD.1
  exact ⟨⟨s,(pair_components_ground C G.property hs).2⟩,
    decode_from_table C enc inj split H D₀ hL hD.2.1 hG hD.1 hs hax⟩

theorem val_conditional (F : Set P) (x : Name Q) :
    Name.val F (conditional split H x) =
      Name.val (split ⁻¹' (F ×ˢ H)) x := by
  rw [conditional,Name.val_tailSlice,Name.val_relabel]

#print axioms decode_from_table
#print axioms exists_owned_tail_code
#print axioms val_conditional
end KYGroundModel.PriorTailSlice

