import KYOriginal33TarskiPositiveCompare

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (e : EndExtension R S)
variable (j : B → A) (elem : Elementary S R j)

theorem unary_end_iff (f D t : A) :
    Unary S N (e.map f) (e.map D) (e.map t) ↔ Unary R M f D t := by
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨y,hy,rfl⟩ := e.lift_member _ _ hx
    exact ⟨y,hy,e.map.injective (he.trans (e.pair_map R S M N _ _).symm)⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨e.map x,(e.mem_iff _ _).2 hx,(congrArg e.map he).trans (e.pair_map R S M N _ _)⟩

theorem binary_end_iff (f D t : A) :
    Binary S N (e.map f) (e.map D) (e.map t) ↔ Binary R M f D t := by
  constructor
  · rintro ⟨x,hx,y,hy,he⟩
    obtain ⟨a,ha,rfl⟩ := e.lift_member _ _ hx
    obtain ⟨b,hb,rfl⟩ := e.lift_member _ _ hy
    refine ⟨a,ha,b,hb,e.map.injective ?_⟩
    simpa only [e.pair_map R S M N] using he
  · rintro ⟨x,hx,y,hy,he⟩
    refine ⟨e.map x,(e.mem_iff _ _).2 hx,e.map y,(e.mem_iff _ _).2 hy,?_⟩
    simpa only [e.pair_map R S M N] using congrArg e.map he

theorem local_end_iff (f Ω G : A) (τ : Fin 5 → A) :
    Local S N (e.map f) (e.map Ω) (e.map G) (e.map ∘ τ) ↔ Local R M f Ω G τ :=
  (binary_end_iff R S M N e _ _ _).or ((binary_end_iff R S M N e _ _ _).or
    ((unary_end_iff R S M N e _ _ _).or
      ((binary_end_iff R S M N e _ _ _).or (unary_end_iff R S M N e _ _ _))))

theorem closed_end_iff (G Ω : A) (τ : Fin 5 → A) :
    Closed S N (e.map G) (e.map Ω) (e.map ∘ τ) ↔ Closed R M G Ω τ := by
  constructor
  · intro h f hf
    exact (local_end_iff R S M N e _ _ _ _).1 (h _ ((e.mem_iff _ _).2 hf))
  · intro h f hf
    obtain ⟨f',hf',rfl⟩ := e.lift_member _ _ hf
    exact (local_end_iff R S M N e _ _ _ _).2 (h f' hf')

theorem history_stage_transitive {H i v₀ : B} (h : LiteralHistory S N (omega S N) H)
    (hi : S i (omega S N)) (hv : Edge S N H i v₀) : InternalTransitive S v₀ := by
  intro x y hxy hy
  obtain ⟨k,v,hk,hv',hsub⟩ := (h.roll i v₀ hv y).1 hy
  exact history_mono S N h hv' hv (fun z hz => omega_element_transitive S N hi z k hz hk) _ (hsub x hxy)

theorem pair_children_in_transitive {D a b : B} (h : InternalTransitive S D)
    (he : S (pair S N a b) D) : S a D ∧ S b D :=
  ⟨h a (single S N a) ((mem_single S N a a).2 rfl)
      (h _ _ ((mem_upair S N _ _ _).2 (.inl rfl)) he),
    h b (upair S N a b) ((mem_upair S N a b b).2 (.inr rfl))
      (h _ _ ((mem_upair S N _ _ _).2 (.inr rfl)) he)⟩

theorem closed_restrict {G Ω T : B} {τ : Fin 5 → B}
    (ht : InternalTransitive S T) (hG : Closed S N G Ω τ)
    {G' : B} (eq : ∀ x, S x G' ↔ S x G ∧ S x T) :
    Closed S N G' Ω τ := by
  intro f hf
  obtain ⟨hfG,hfT⟩ := (eq f).1 hf
  rcases hG f hfG with h|h|⟨a,ha,he⟩|⟨a,ha,b,hb,he⟩|⟨a,ha,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨a,(eq a).2 ⟨ha,(pair_children_in_transitive S N ht (he ▸ hfT)).2⟩,he⟩))
  · have hp := pair_children_in_transitive S N ht
      (pair_children_in_transitive S N ht (he ▸ hfT)).2
    exact .inr (.inr (.inr (.inl ⟨a,(eq a).2 ⟨ha,hp.1⟩,b,(eq b).2 ⟨hb,hp.2⟩,he⟩)))
  · exact .inr (.inr (.inr (.inr ⟨a,(eq a).2 ⟨ha,(pair_children_in_transitive S N ht (he ▸ hfT)).2⟩,he⟩)))

theorem finite_valid_witness {H HF f : B} {τ : Fin 5 → B}
    (hist : LiteralHistory S N (omega S N) H) (hH : Edge S N H (omega S N) HF)
    (hf : S f HF) (h : ∃ G, S f G ∧ Closed S N G (omega S N) τ) :
    ∃ G, S G HF ∧ S f G ∧ Closed S N G (omega S N) τ := by
  obtain ⟨G,hfG,hG⟩ := h
  obtain ⟨i,hi,v,w,hv,hw,_,hfW⟩ := exists_exact_level S N hist hH hf
  have hs := (omega_inductive S N).2 i hi
  let d : Def S (fun x => S x w) := ⟨1,.mem 0 1,![w],fun _ => Iff.rfl⟩
  let G' := sep S N G d
  have hCut : ∀ x, S x G' ↔ S x G ∧ S x w := mem_sep S N G d
  obtain ⟨w',hw'⟩ := hist.total (succ S N (succ S N i)) (.inl ((omega_inductive S N).2 _ hs))
  have hG' := history_successor_sub S N hist hw hw' (fun x hx => ((hCut x).1 hx).2)
  have hW' : sub S w' HF := history_mono S N hist hw' hH
    (fun x hx => omega_trans S N x _ hx ((omega_inductive S N).2 _ hs))
  exact ⟨G',hW' _ hG',(hCut f).2 ⟨hfG,hfW⟩,
    closed_restrict S N (history_stage_transitive S N hist hs hw) hG hCut⟩

theorem valid_book_end_iff {H HF f : B} {τ₀ : Fin 5 → A}
    (hω : e.map (omega R M)=omega S N)
    (hist : LiteralHistory S N (omega S N) H) (hH : Edge S N H (omega S N) HF)
    (fixed : ∀ x, S x HF → e.map (j x)=x) (hf : S f HF) :
    (∃ G, S f G ∧ Closed S N G (omega S N) (e.map ∘ τ₀)) ↔
      ∃ G, R (j f) G ∧ Closed R M G (omega R M) τ₀ := by
  constructor
  · intro h
    obtain ⟨G,hGHF,hfG,hG⟩ := finite_valid_witness S N hist hH hf h
    have hf' : S (e.map (j f)) (e.map (j G)) := by rw [fixed f hf,fixed G hGHF]; exact hfG
    have hG' : Closed S N (e.map (j G)) (e.map (omega R M)) (e.map ∘ τ₀) := by
      rw [fixed G hGHF,hω]
      exact hG
    exact ⟨j G,(e.mem_iff _ _).1 hf',(closed_end_iff R S M N e _ _ _).1 hG'⟩
  · rintro ⟨G,hfG,hG⟩
    have hf' := (e.mem_iff _ _).2 hfG
    rw [fixed f hf] at hf'
    have hc := (closed_end_iff R S M N e _ _ _).2 hG
    rw [hω] at hc
    exact ⟨e.map G,hf',hc⟩


end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
