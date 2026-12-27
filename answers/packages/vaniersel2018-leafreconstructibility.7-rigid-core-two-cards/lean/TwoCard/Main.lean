import TwoCard.Generator
import TwoCard.ConfigurationCount
import TwoCard.ConfigurationGraph
import TwoCard.Probability
import TwoCard.OrbitTransfer

/-! Leaf-card reconstruction and counting limits for families of graph representatives. -/
namespace TwoCard

/-- Existence of the literal raw card is constructed from edge incidences. -/
theorem decoration_raw_card_exists {C : Graph} {S : Finset ℕ}
    {a b p : ℕ → ℕ} (hc : Simple C) (g : DecorationGeometry C S a b p)
    (x : ℕ) (hx : x ∈ S) :
    Nonempty (LeafDeletion (decorate C S a b p) x
      (decorate C (S.erase x) a b p)) :=
  ⟨decorationDeletion hc g x hx⟩

/-- Suppression on configurations and the marked-edge defect condition. -/
theorem primitive_configuration_graph {Internal : Type*} [Fintype Internal]
    [DecidableEq Internal] (S : Finset ℕ)
    (P : Pairing (OriginalStubs Internal S)) (hE : OriginalEvent P)
    (internalName : Internal ↪ ℕ) :
    ∃ (p : S ↪ Internal) (M : MarkedPairing (StubCore p) S),
      pairingGraph P (originalOwner internalName (fun i : S => i.1)) =
        decorate (pairingGraph M.pairing (fun c : StubCore p => internalName c.1.1)) S
          (markedName S M (fun c : StubCore p => internalName c.1.1) false)
          (markedName S M (fun c : StubCore p => internalName c.1.1) true)
          (parentName S p internalName) ∧
      (Simple (pairingGraph P (originalOwner internalName (fun i : S => i.1))) →
        ¬ Simple (pairingGraph M.pairing (fun c : StubCore p => internalName c.1.1)) →
        ∃ i, MarkedDefect M (fun c : StubCore p => internalName c.1.1) i) := by
  classical
  obtain ⟨p, κ, hleaf, houter⟩ := hE
  let A : OriginalAt p κ := ⟨P, hleaf, houter⟩
  refine ⟨p, A.toRegular.reduce, ?_, ?_⟩
  · exact original_graph_eq_decorate S A internalName
  · intro hs hn
    exact original_nonsimple_core_has_marked_defect A internalName
      (fun i : S => i.1) hs hn

-- BEGIN NAMES SHARED DEFINITIONS
abbrev InternalPerm (V S : Finset ℕ) := Equiv.Perm ↥(V \ S)

def relabel {V S : Finset ℕ} (p : InternalPerm V S) (G : Graph) : Graph where
  vertices := G.vertices
  arc i j := G.arc ((Equiv.Perm.ofSubtype p)⁻¹ i) ((Equiv.Perm.ofSubtype p)⁻¹ j)
-- END NAMES SHARED DEFINITIONS

theorem internal_vertex {V S : Finset ℕ} (p : InternalPerm V S) (v : ℕ) (hv : v ∈ V) :
    Equiv.Perm.ofSubtype p v ∈ V := by
  by_cases h : v ∈ V \ S
  · rw [Equiv.Perm.ofSubtype_apply_of_mem p h]
    exact (Finset.mem_sdiff.mp (p ⟨v,h⟩).property).1
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem p h]
    exact hv

theorem internal_iso {G H : Graph} {V S : Finset ℕ}
    (hg : G.vertices = V) (hh : H.vertices = V)
    (hs : Supported G) (ht : Supported H) :
    Equivalent S G H ↔ ∃ p : InternalPerm V S, relabel p G = H := by
  constructor
  · rintro ⟨f⟩
    have hx (i : ℕ) (hi : i ∈ V \ S) : f.toFun i ∈ V \ S := by
      obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hi
      have hv : i ∈ G.vertices := hg.symm ▸ h
      refine Finset.mem_sdiff.mpr ⟨hh ▸ f.map_vertex _ hv, fun hf => h' ?_⟩
      rwa [← f.left_inv i hv, f.inv_fix _ hf]
    have hy (i : ℕ) (hi : i ∈ V \ S) : f.invFun i ∈ V \ S := by
      obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hi
      have hv : i ∈ H.vertices := hh.symm ▸ h
      refine Finset.mem_sdiff.mpr ⟨hg ▸ f.inv_vertex _ hv, fun hf => h' ?_⟩
      rwa [← f.right_inv i hv, f.fix _ hf]
    let p : InternalPerm V S :=
      { toFun := fun x => ⟨f.toFun x, hx x x.property⟩
        invFun := fun x => ⟨f.invFun x, hy x x.property⟩
        left_inv := fun x => Subtype.ext (f.left_inv x
          (hg.symm ▸ (Finset.mem_sdiff.mp x.property).1))
        right_inv := fun x => Subtype.ext (f.right_inv x
          (hh.symm ▸ (Finset.mem_sdiff.mp x.property).1)) }
    have co (i : ℕ) (hi : i ∈ H.vertices) :
        (Equiv.Perm.ofSubtype p)⁻¹ i = f.invFun i := by
      rw [← map_inv]
      by_cases h : i ∈ S
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [h]), f.inv_fix i h]
      · rw [Equiv.Perm.ofSubtype_apply_of_mem p⁻¹ (Finset.mem_sdiff.mpr ⟨hh ▸ hi,h⟩)]
        rfl
    have out (i : ℕ) (hi : i ∉ H.vertices) : (Equiv.Perm.ofSubtype p)⁻¹ i ∉ G.vertices := by
      rw [← map_inv, Equiv.Perm.ofSubtype_apply_of_not_mem _ (by
          exact fun h => hi (hh.symm ▸ (Finset.mem_sdiff.mp h).1))]
      simpa [hg,hh] using hi
    refine ⟨p, Graph.ext (hg.trans hh.symm) ?_⟩
    intro i j
    simp only [relabel]
    by_cases hi : i ∈ H.vertices
    · by_cases hj : j ∈ H.vertices
      · rw [co i hi, co j hj]
        exact f.symm.map_arc i hi j hj
      · rw [ht _ _ (.inr hj),hs _ _ (.inr (out j hj))]
    · rw [ht _ _ (.inl hi),hs _ _ (.inl (out i hi))]
  · rintro ⟨p,rfl⟩
    refine ⟨⟨Equiv.Perm.ofSubtype p, ((Equiv.Perm.ofSubtype p)⁻¹ : Equiv.Perm ℕ),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro v hv
      exact hh.symm ▸ internal_vertex p v (hg ▸ hv)
    · intro v hv
      rw [← map_inv]
      exact hg.symm ▸ internal_vertex p⁻¹ v (hh ▸ hv)
    · intro i _
      simp
    · intro i _
      simp
    · intro i _ j _
      simp [relabel]
    · intro i hi
      exact Equiv.Perm.ofSubtype_apply_of_not_mem p (by simp [hi])
    · intro i hi
      rw [← map_inv]
      exact Equiv.Perm.ofSubtype_apply_of_not_mem p⁻¹ (by simp [hi])

theorem network_action (V S : Finset ℕ) (F : Finset Graph)
    (hmem : ∀ G ∈ F, G.vertices = V ∧ Supported G)
    (hc : ∀ p : InternalPerm V S, ∀ G ∈ F, relabel p G ∈ F) :
    ∃ _act : MulAction (InternalPerm V S) ↥F,
      (∀ p : InternalPerm V S, ∀ G : ↥F, (p • G : ↥F).val = relabel p G) ∧
      (∀ G H : ↥F, classOf (InternalPerm V S) G = classOf (InternalPerm V S) H ↔
        Equivalent S G H) ∧
      (∀ G : ↥F, ∀ p : InternalPerm V S,
        p ∈ MulAction.stabilizer (InternalPerm V S) G ↔ relabel p G = G.val) := by
  let act : MulAction (InternalPerm V S) ↥F :=
    { smul := fun p G => ⟨relabel p G, hc p G G.property⟩
      one_smul := by
        intro G
        apply Subtype.ext
        refine Graph.ext ?_ ?_
        · rfl
        intro i j
        change (relabel (1 : InternalPerm V S) G).arc i j = G.val.arc i j
        simp [relabel]
      mul_smul := by
        intro a b G
        apply Subtype.ext
        refine Graph.ext ?_ ?_
        · rfl
        intro i j
        change (relabel (a*b) G).arc i j = (relabel a (relabel b G)).arc i j
        simp [relabel] }
  refine ⟨act, fun _ _ => rfl, ?_, ?_⟩
  · intro G H
    have hG := hmem _ G.property
    have hH := hmem _ H.property
    rw [internal_iso hG.1 hH.1 hG.2 hH.2 (S := S), eq_comm]
    constructor
    · intro h
      obtain ⟨p,hp⟩ := Quotient.exact h
      exact ⟨p,congrArg Subtype.val hp⟩
    · rintro ⟨p,hp⟩
      exact Quotient.sound ⟨p,Subtype.ext hp⟩
  · intro G p
    exact ⟨fun h => congrArg Subtype.val (show p • G = G from h), fun h => Subtype.ext h⟩

-- BEGIN ROUTES SHARED DEFINITIONS
inductive Built : Finset ℕ → Graph → Prop
  | base {C : Graph} (hc : Simple C) (hr : Rigid ∅ C) : Built ∅ C
  | step {C : Graph} {S : Finset ℕ} {a b p x : ℕ} (hist : Built S C)
      (ins : EdgeInsertion C a b p x) : Built (insert x S) (insertEdge C a b p x)

def SeparatedHistory (S : Finset ℕ) (D : Graph) : Prop :=
  ∃ (Y : Finset ℕ) (C : Graph) (a b c d p q x y : ℕ), Built Y C ∧
    TwoInsertions C a b c d p q x y ∧ S = insert x (insert y Y) ∧
    D = insertEdge (insertEdge C c d q y) a b p x

def Determines (S : Finset ℕ) (D : Graph) (x y : ℕ) : Prop :=
  ∃ A B : Graph, Nonempty (LeafDeletion D x A) ∧ Nonempty (LeafDeletion D y B) ∧
    ∀ G A' B' : Graph, Simple G → Simple A' → Simple B' →
      LeafCard G x A' → LeafCard G y B' →
      Iso (S.erase x) A' A → Iso (S.erase y) B' B → Equivalent S G D

def HasPair (S : Finset ℕ) (D : Graph) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Determines S D x y

def DistinctMarks (S : Finset ℕ) (D : Graph) : Prop :=
  ∃ (C : Graph) (a b p : ℕ → ℕ), Simple C ∧ Rigid ∅ C ∧
    DecorationGeometry C S a b p ∧ S.card < (generatorEdges C).card ∧
    D = decorate C S a b p

def EveryPair (S : Finset ℕ) (D : Graph) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Determines S D x y) ∧
  (∀ x ∈ S, ∃ H A : Graph, Simple H ∧ H.vertices = D.vertices ∧
    Nonempty (LeafDeletion D x A) ∧ Nonempty (LeafDeletion H x A) ∧ ¬ Equivalent S D H)

noncomputable def freq (F : Finset Graph) (P : Graph → Prop) : ℝ := by
  classical
  exact ((F.filter P).card : ℝ) / (F.card : ℝ)
-- END ROUTES SHARED DEFINITIONS

theorem built_rigid {S : Finset ℕ} {D : Graph} (h : Built S D) :
    Simple D ∧ Rigid S D ∧ S ⊆ D.vertices := by
  induction h with
  | base hc hr => exact ⟨hc,hr,Finset.empty_subset _⟩
  | step h g ih =>
    refine ⟨insertion_simple ih.1 g, insertion_rigid ih.1.1 ih.2.1 g, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h'
    · simp [insertEdge]
    · exact Finset.mem_union_left _ (ih.2.2 h')

theorem separated_reconstructs {S : Finset ℕ} {D : Graph} (h : SeparatedHistory S D) :
    HasPair S D := by
  obtain ⟨Y,C,a,b,c,d,p,q,x,y,h,g,rfl,rfl⟩ := h
  obtain ⟨hc,hr,hy⟩ := built_rigid h
  have hn := g.fresh_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true, not_or] at hn
  have hxy : x ≠ y := by tauto
  have hxY : x ∉ Y := fun k => g.first.x_fresh (hy k)
  have hyY : y ∉ Y := fun k => g.second.x_fresh (hy k)
  have gr : TwoInsertions C c d a b q p y x := by
    refine ⟨g.second,g.first,?_,Ne.symm g.edges_ne⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_or]
    grind
  refine ⟨x,by simp,y,by simp,hxy,insertEdge C c d q y,insertEdge C a b p x,
    ⟨insertionDeletion (insertion_simple hc g.second).1 (two_insertions_first_in_card g)⟩,
    ?_,?_⟩
  · rw [independent_insertions_commute]
    exact ⟨insertionDeletion (insertion_simple hc g.first).1 (two_insertions_first_in_card gr)⟩
  · intro G A B hG hA hB dx dy fx fy
    have hx : (insert x (insert y Y)).erase x = insert y Y := by simp [hxy,hxY]
    have hy' : (insert x (insert y Y)).erase y = insert x Y := by
      rw [Finset.insert_comm]
      simp [hxy.symm,hyY]
    rw [hx] at fx
    rw [hy'] at fy
    exact rigid_two_card_size_free hc hr hy g hG hA hB dx dy fx fy

theorem distinct_reconstructs {S : Finset ℕ} {D : Graph} (h : DistinctMarks S D) :
    EveryPair S D := by
  obtain ⟨C,a,b,p,hc,hr,g,he,rfl⟩ := h
  constructor
  · intro x hx y hy hxy
    refine ⟨decorate C (S.erase x) a b p, decorate C (S.erase y) a b p,
      ⟨decorationDeletion hc g x hx⟩,⟨decorationDeletion hc g y hy⟩,?_⟩
    intro G A B hG hA hB dx dy fx fy
    exact asymmetric_generator_two_cards hc hr g hx hy hxy hG hA hB dx dy fx fy
  · intro x hx
    obtain ⟨H,hs,hv,hd,hn⟩ := asymmetric_generator_no_single_card hc hr g he x hx
    exact ⟨H,decorate C (S.erase x) a b p,hs,hv,⟨decorationDeletion hc g x hx⟩,hd,hn⟩

theorem frequency_mono (F : Finset Graph) {P Q : Graph → Prop}
    (h : ∀ G ∈ F, P G → Q G) : freq F P ≤ freq F Q := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_right F h))

theorem frequency_bound (F : Finset Graph) (P : Graph → Prop) :
    0 ≤ freq F P ∧ freq F P ≤ 1 := by
  classical
  unfold freq
  constructor
  · positivity
  · exact div_le_one_of_le₀ (by exact_mod_cast (Finset.card_filter_le F P)) (by positivity)

open scoped Classical

theorem distinguish_marks {C D : Graph} {S : Finset ℕ} {a b p c d q : ℕ → ℕ}
    (hc : Simple C) (hd : Simple D) (g : DecorationGeometry C S a b p)
    (g' : DecorationGeometry D S c d q) (T : Finset ℕ) (ht : T ⊆ S)
    (f : Iso T (decorate C T a b p) (decorate D T c d q)) :
    ∃ σ : Iso ∅ C D, (∀ i, σ.toFun i = f.toFun i) ∧
      ∀ x ∈ T, ({a x, b x} : Finset ℕ).image σ.toFun = {c x, d x} := by
  induction T using Finset.induction_on with
  | empty =>
    revert f
    rw [decorate_empty, decorate_empty]
    intro f
    exact ⟨f,fun _ => rfl,by simp⟩
  | @insert x T hn ih =>
    have hT : T ⊆ S := fun i hi => ht (Finset.mem_insert_of_mem hi)
    have hx := ht (Finset.mem_insert_self x T)
    have l := remaining_insertion g T hT x hx hn
    have r := remaining_insertion g' T hT x hx hn
    have hs := (decoration_simple hc g T hT).1
    have hs' := (decoration_simple hd g' T hT).1
    revert f
    rw [decorate_insert C T a b p x hn, decorate_insert D T c d q x hn]
    intro f
    let k := insertionDescend hs hs' l r f
    obtain ⟨σ,e,m⟩ := ih hT k
    refine ⟨σ,e,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [funext e]
      exact descend_mark hs hs' l r f
    · exact m y hy

-- BEGIN PLACEMENTS SHARED DEFINITIONS
abbrev Placement (S : Finset ℕ) (M : ℕ) := ↥S ↪ Fin M

def Stock (S : Finset ℕ) (B F : Finset Graph) (M : ℕ) : Prop :=
  ∃ a b p : ↥B → Placement S M → ℕ → ℕ,
    (∀ C D : ↥B, Equivalent ∅ C D → C = D) ∧
    (∀ C : ↥B, Simple C ∧ Rigid ∅ C ∧ (generatorEdges C).card = M) ∧
    (∀ (C : ↥B) e, DecorationGeometry C S (a C e) (b C e) (p C e)) ∧
    (∀ (C : ↥B) e e', (∀ x ∈ S, ({a C e x, b C e x} : Finset ℕ) =
      {a C e' x, b C e' x}) → e = e') ∧
    (∀ (C : ↥B) e, decorate C S (a C e) (b C e) (p C e) ∈ F)
-- END PLACEMENTS SHARED DEFINITIONS

theorem placement_count {S : Finset ℕ} {B F : Finset Graph} {M : ℕ}
    (s : Stock S B F M) (hl : S.card < M) :
    B.card * M.descFactorial S.card ≤
      (F.filter (EveryPair S)).card := by
  classical
  obtain ⟨a,b,p,sep,base,geo,diff,mem⟩ := s
  let f : ↥B × Placement S M → Graph := fun t =>
    decorate t.1 S (a t.1 t.2) (b t.1 t.2) (p t.1 t.2)
  have hi (C D : ↥B) (e e' : Placement S M) (h : Equivalent S (f (C,e)) (f (D,e'))) :
      C = D ∧ e = e' := by
    obtain ⟨i⟩ := h
    obtain ⟨u,_,he⟩ := distinguish_marks (base C).1 (base D).1 (geo C e)
      (geo D e') S (Finset.Subset.refl _) i
    obtain rfl := sep C D ⟨u⟩
    refine ⟨rfl,diff C e e' ?_⟩
    intro x hx
    have h1 := (geo C e).insertion x hx
    have hr := (base C).2.1 u
    simpa only [Finset.image_insert,Finset.image_singleton,hr _ h1.a_mem,
      hr _ h1.b_mem] using he x hx
  let R := F.filter (EveryPair S)
  have hf (t : ↥B × Placement S M) : f t ∈ R := by
    obtain ⟨C,e⟩ := t
    refine Finset.mem_filter.mpr ⟨mem C e,?_⟩
    exact distinct_reconstructs ⟨C,a C e,b C e,p C e,(base C).1,(base C).2.1,
      geo C e,(base C).2.2.symm ▸ hl,rfl⟩
  have hf' : Function.Injective (fun t => (⟨f t,hf t⟩ : ↥R)) := by
    rintro ⟨C,e⟩ ⟨D,e'⟩ h
    have hv : f (C,e) = f (D,e') := congrArg Subtype.val h
    have h' := hi C D e e' (by rw [hv]; exact ⟨Iso.refl _ _⟩)
    rw [h'.1,h'.2]
  simpa only [Fintype.card_prod,Placement,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_coe,R] using Fintype.card_le_of_injective _ hf'

-- BEGIN RATIOS SHARED DEFINITIONS
noncomputable def correction (l n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range l,
    (6 * (2 + ((i:ℝ)+1)/n) * (3 - (i:ℝ)/n)) /
      ((6 + (4*(i:ℝ)+1)/n) * (6 + (4*(i:ℝ)+3)/n))
-- END RATIOS SHARED DEFINITIONS

open Filter
theorem correction_limit (l : ℕ) :
    Tendsto (correction l) atTop (nhds 1) := by
  have h (i : ℕ) (_ : i ∈ Finset.range l) :
      Tendsto (fun n : ℕ => (6 * (2+((i:ℝ)+1)/n) * (3-(i:ℝ)/n)) /
        ((6+(4*(i:ℝ)+1)/n) * (6+(4*(i:ℝ)+3)/n))) atTop (nhds 1) := by
    have ha := tendsto_const_div_atTop_nhds_zero_nat ((i:ℝ)+1)
    have hb := tendsto_const_div_atTop_nhds_zero_nat (i:ℝ)
    have hc := tendsto_const_div_atTop_nhds_zero_nat (4*(i:ℝ)+1)
    have hd := tendsto_const_div_atTop_nhds_zero_nat (4*(i:ℝ)+3)
    have he := (((ha.const_add 2).const_mul 6).mul (hb.const_sub 3)).div
      ((hc.const_add 6).mul (hd.const_add 6)) (by norm_num)
    norm_num at he
    exact he
  unfold correction
  simpa only [Finset.prod_const_one] using tendsto_finsetProd (Finset.range l) h

theorem fixed_leaf_limit (S : Finset ℕ) (B F : ℕ → Finset Graph)
    (W a b : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (ha : Tendsto a atTop (nhds c)) (hb : Tendsto b atTop (nhds c))
    (hs : ∀ᶠ n in atTop, Stock S (B n) (F n) (3*n))
    (hl : ∀ᶠ n in atTop, a n * correction S.card n * W n ≤
      ((B n).card : ℝ) * (3*n).descFactorial S.card)
    (hu : ∀ᶠ n in atTop, ((F n).card : ℝ) ≤ b n * W n)
    (hn : ∀ᶠ n in atTop, (F n).Nonempty) :
    Tendsto (fun n => freq (F n) (EveryPair S)) atTop (nhds 1) := by
  have he := (ha.mul (correction_limit S.card)).div hb hc.ne'
  rw [mul_one,div_self hc.ne'] at he
  refine he.squeeze' tendsto_const_nhds ?_ (Eventually.of_forall fun n =>
    (frequency_bound (F n) (EveryPair S)).2)
  filter_upwards [hs,hl,hu,hn,hb.eventually (lt_mem_nhds hc),
    eventually_gt_atTop S.card] with n hst hlow hup hne hpos hlarge
  have hcard : (0:ℝ) < (F n).card := by exact_mod_cast Finset.card_pos.mpr hne
  have hpl := placement_count hst (by omega : S.card < 3*n)
  have hp : ((B n).card : ℝ) * (3*n).descFactorial S.card ≤
      ((F n).filter (EveryPair S)).card := by exact_mod_cast hpl
  change 0 < b n at hpos
  unfold freq
  rw [Pi.div_apply, div_le_div_iff₀ hpos hcard]
  by_cases h : 0 ≤ a n * correction S.card n
  · calc
      _ ≤ a n * correction S.card n * (b n * W n) :=
        mul_le_mul_of_nonneg_left hup h
      _ = a n * correction S.card n * W n * b n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hlow.trans hp) hpos.le
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hcard.le)
      (by positivity)

theorem parallel_penalty (M l : ℝ) (hM : 0 < M) (hl : 3 ≤ l) :
    2*l / (M+l-1+l*(l-1)/2) ≤ 2 / Real.sqrt M := by
  have hden : 0 < M+l-1+l*(l-1)/2 := by nlinarith
  rw [div_le_div_iff₀ hden (Real.sqrt_pos.2 hM)]
  nlinarith [sq_nonneg (Real.sqrt M-l),Real.sq_sqrt hM.le]

theorem joint_bound (M l N B A T R H : ℝ)
    (hM : 0 < M) (hl : 3 ≤ l) (hn : 0 < N) (ha : 0 < A) (ht : 0 < T)
    (hr : 0 ≤ R) (hh : 0 ≤ H)
    (hu : B ≤ R*T + H*T*(2*l/(M+l-1)))
    (hd : A*T*(1+l*(l-1)/(2*(M+l-1))) ≤ N) :
    B / N ≤ R / A + H / A * (2 / Real.sqrt M) := by
  have hd' : 0 < M+l-1 := by linarith
  have hw : 0 ≤ l*(l-1) := by nlinarith
  let y := 1+l*(l-1)/(2*(M+l-1))
  have hy : 1 ≤ y := by unfold y; exact le_add_of_nonneg_right (by positivity)
  have hy' : 0 < y := by linarith
  have ht' : A*T ≤ N := le_trans (le_mul_of_one_le_right (by positivity) hy) hd
  have hp : (2*l/(M+l-1)) / y = 2*l / (M+l-1+l*(l-1)/2) := by
    have hx : 0 < M+l-1+l*(l-1)/2 := by linarith
    rw [div_eq_div_iff (ne_of_gt hy') (ne_of_gt hx)]
    unfold y
    field_simp
  calc
    B/N ≤ (R*T + H*T*(2*l/(M+l-1)))/N := div_le_div_of_nonneg_right hu hn.le
    _ = R*T/N + H*T*(2*l/(M+l-1))/N := by ring
    _ ≤ R*T/(A*T) + H*T*(2*l/(M+l-1))/(A*T*y) := by
      have he : 0 < l := by linarith
      exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) ht')
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hd)
    _ = R/A + H/A * ((2*l/(M+l-1))/y) := by field_simp
    _ ≤ _ := by
      rw [hp]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (parallel_penalty M l hM hl)
        (by positivity))

theorem joint_limit (M l N B A T R H : ℕ → ℝ) (K : ℝ)
    (hm : Tendsto M atTop atTop) (hr : Tendsto (fun i => R i / A i) atTop (nhds 0))
    (hh : ∀ᶠ i in atTop, H i / A i ≤ K)
    (hp : ∀ᶠ i in atTop, 3 ≤ l i ∧ 0 < N i ∧ 0 < A i ∧ 0 < T i ∧
      0 ≤ R i ∧ 0 ≤ H i ∧ 0 ≤ B i)
    (hu : ∀ᶠ i in atTop, B i ≤ R i*T i + H i*T i*(2*l i/(M i+l i-1)))
    (hd : ∀ᶠ i in atTop, A i*T i*(1+l i*(l i-1)/(2*(M i+l i-1))) ≤ N i) :
    Tendsto (fun i => B i / N i) atTop (nhds 0) := by
  have hq := (tendsto_const_nhds (x := (2:ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp hm)
  have h := hr.add (hq.const_mul K)
  rw [mul_zero,add_zero] at h
  refine tendsto_const_nhds.squeeze' h ?_ ?_
  · filter_upwards [hp] with i hi
    exact div_nonneg hi.2.2.2.2.2.2 hi.2.1.le
  · filter_upwards [hp,hu,hd,hh,hm.eventually (eventually_gt_atTop 0)] with i hi hiu hid hk hm'
    obtain ⟨hl,hn,ha,ht,hr',hh',_⟩ := hi
    refine (joint_bound _ _ _ _ _ _ _ _ hm' hl hn ha ht hr' hh' hiu hid).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (div_nonneg (by norm_num)
      (Real.sqrt_nonneg _)))

theorem side_count (l M : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ M) :
    (M+l-1).descFactorial l = (M+l-1)*(M+l-2).descFactorial (l-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  rw [show M+k.succ-1 = (M+k.succ-2).succ by omega, Nat.succ_descFactorial_succ]
  rfl

theorem joint_reconstruction (S : ℕ → Finset ℕ) (F : ℕ → Finset Graph)
    (D : ℕ → Graph → Prop) (M A R H T : ℕ → ℝ) (K : ℝ)
    (hm : Tendsto M atTop atTop)
    (hr : Tendsto (fun i => R i / A i) atTop (nhds 0))
    (hh : ∀ᶠ i in atTop, H i / A i ≤ K)
    (hp : ∀ᶠ i in atTop, 3 ≤ ((S i).card : ℝ) ∧ (F i).Nonempty ∧
      0 < A i ∧ 0 < T i ∧ 0 ≤ R i ∧ 0 ≤ H i)
    (hu : ∀ᶠ i in atTop,
      (((F i).filter (fun G => ¬(D i G ∨ SeparatedHistory (S i) G))).card : ℝ)
        ≤ R i*T i + H i*T i*(2*(S i).card/(M i+(S i).card-1)))
    (hd : ∀ᶠ i in atTop, A i*T i*
      (1+((S i).card : ℝ)*((S i).card-1)/(2*(M i+(S i).card-1))) ≤ (F i).card) :
    Tendsto (fun i => freq (F i) (fun G => D i G ∨ HasPair (S i) G)) atTop (nhds 1) := by
  let P := fun i G => D i G ∨ SeparatedHistory (S i) G
  let B := fun i => (((F i).filter (fun G => ¬ P i G)).card : ℝ)
  have ht := joint_limit M (fun i => (S i).card) (fun i => (F i).card) B A T R H K
    hm hr hh (by
      filter_upwards [hp] with i hi
      exact ⟨hi.1, Nat.cast_pos.mpr (Finset.card_pos.mpr hi.2.1), hi.2.2.1, hi.2.2.2.1,
        hi.2.2.2.2.1,hi.2.2.2.2.2,Nat.cast_nonneg _⟩) hu hd
  have hb := ht.const_sub 1
  rw [sub_zero] at hb
  refine hb.squeeze' tendsto_const_nhds ?_ (Eventually.of_forall fun i => (frequency_bound _ _).2)
  filter_upwards [hp] with i hi
  have hn : (0:ℝ) < (F i).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hi.2.1)
  have eq : 1 - B i / (F i).card = freq (F i) (P i) := by
    unfold freq
    rw [sub_div' hn.ne', one_mul]
    congr 1
    exact sub_eq_iff_eq_add.mpr (by unfold B; exact_mod_cast
      (@Finset.card_filter_add_card_filter_not Graph (F i) (P i) (fun _ => Classical.propDecidable _) (fun _ => inferInstance)).symm)
  refine eq.le.trans (frequency_mono _ ?_)
  intro G _ hG
  exact hG.imp_right separated_reconstructs

end TwoCard
