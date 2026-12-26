module
public import GuideDegradation.Rooting

@[expose] public section
namespace GuideDegradation
open Finset

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {U : Finset α} {V : Finset β} {a : α} {b : β}
variable {E : Finset (Finset α)} {F : Finset (Finset β)}
variable {e e' : Finset α} {f f' : Finset β}

omit [DecidableEq α] [DecidableEq β] in
theorem leftTag_injective : Function.Injective (@leftTag α β) := by
  intro x y h; simpa [leftTag] using h

omit [DecidableEq α] [DecidableEq β] in
theorem rightTag_injective : Function.Injective (@rightTag α β) := by
  intro x y h; simpa [rightTag] using h

theorem tag_disjoint (P : Finset (Finset α)) (Q : Finset (Finset β)) :
    Disjoint (P.image leftTag) (Q.image rightTag) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
  obtain ⟨d, hd, h⟩ := mem_image.mp hy
  simp [leftTag, rightTag] at h

@[simp] theorem bridge_mem (P : Finset (Finset α)) (Q : Finset (Finset β)) :
    none ∈ mergeSides P Q := mem_insert_self _ _

@[simp] theorem left_mem (P : Finset (Finset α)) (Q : Finset (Finset β))
    (c : Finset α) : leftTag c ∈ mergeSides P Q ↔ c ∈ P := by
  simp [mergeSides, leftTag, rightTag]

@[simp] theorem right_mem (P : Finset (Finset α)) (Q : Finset (Finset β))
    (c : Finset β) : rightTag c ∈ mergeSides P Q ↔ c ∈ Q := by
  simp [mergeSides, leftTag, rightTag]

theorem mergeSides_card (P : Finset (Finset α)) (Q : Finset (Finset β)) :
    (mergeSides P Q).card = P.card + Q.card + 1 := by
  have hnone : (none : Split α β) ∉ P.image leftTag ∪ Q.image rightTag := by
    simp [leftTag, rightTag]
  rw [mergeSides, card_insert_of_notMem hnone,
    card_union_of_disjoint (tag_disjoint P Q),
    card_image_of_injective P leftTag_injective,
    card_image_of_injective Q rightTag_injective]

theorem mergeSides_sdiff (P P' : Finset (Finset α)) (Q Q' : Finset (Finset β)) :
    mergeSides P Q \ mergeSides P' Q' =
      (P \ P').image leftTag ∪ (Q \ Q').image rightTag := by
  ext s
  cases s with
  | none => simp [mergeSides, leftTag, rightTag]
  | some s =>
    cases s with
    | inl c => simp [mergeSides, leftTag, rightTag]
    | inr d => simp [mergeSides, leftTag, rightTag]

theorem mergeSides_sdiff_card (P P' : Finset (Finset α)) (Q Q' : Finset (Finset β)) :
    (mergeSides P Q \ mergeSides P' Q').card =
      (P \ P').card + (Q \ Q').card := by
  rw [mergeSides_sdiff, card_union_of_disjoint (tag_disjoint _ _),
    card_image_of_injective _ leftTag_injective,
    card_image_of_injective _ rightTag_injective]

theorem mergeSides_injective (P P' : Finset (Finset α)) (Q Q' : Finset (Finset β))
    (h : mergeSides P Q = mergeSides P' Q') : P = P' ∧ Q = Q' := by
  constructor
  · ext c
    have : leftTag c ∈ mergeSides P Q ↔ leftTag c ∈ mergeSides P' Q' := by rw [h]
    simpa using this
  · ext c
    have : rightTag c ∈ mergeSides P Q ↔ rightTag c ∈ mergeSides P' Q' := by rw [h]
    simpa using this

/-- Exact RF/FN decomposition in the constructed global split system. -/
theorem attachment_distance (hE : GoodEdges U a E) (hF : GoodEdges V b F)
    (he : e ∈ E) (he' : e' ∈ E) (hf : f ∈ F) (hf' : f' ∈ F) :
    loss (merge U V E F e' f') (merge U V E F e f) =
      edgeLoss E e e' + edgeLoss F f f' := by
  unfold loss merge
  rw [mergeSides_sdiff_card, rooting_distance hE he he', rooting_distance hF hf hf']

/-- The full error diameter for these particular constraint trees. -/
theorem merger_diameter (hE : GoodEdges U a E) (hF : GoodEdges V b F)
    (hne : E.Nonempty) (hnf : F.Nonempty) :
    IsGreatest {d : ℕ | ∃ e ∈ E, ∃ e' ∈ E, ∃ f ∈ F, ∃ f' ∈ F,
      loss (merge U V E F e' f') (merge U V E F e f) = d}
      (edgeDiameter E + edgeDiameter F) := by
  constructor
  · obtain ⟨e,he,hed⟩ := exists_mem_eq_sup E hne (fun e => E.sup (edgeLoss E e))
    obtain ⟨e',he',he'd⟩ := exists_mem_eq_sup E hne (edgeLoss E e)
    obtain ⟨f,hf,hfd⟩ := exists_mem_eq_sup F hnf (fun f => F.sup (edgeLoss F f))
    obtain ⟨f',hf',hf'd⟩ := exists_mem_eq_sup F hnf (edgeLoss F f)
    refine ⟨e,he,e',he',f,hf,f',hf',?_⟩
    rw [attachment_distance hE hF he he' hf hf']
    unfold edgeDiameter
    rw [hed,he'd,hfd,hf'd]
  · intro d hd
    obtain ⟨e,he,e',he',f,hf,f',hf',rfl⟩ := hd
    rw [attachment_distance hE hF he he' hf hf']
    have hA : edgeLoss E e e' ≤ edgeDiameter E :=
      (le_sup (f := edgeLoss E e) he').trans
        (le_sup (f := fun g => E.sup (edgeLoss E g)) he)
    have hB : edgeLoss F f f' ≤ edgeDiameter F :=
      (le_sup (f := edgeLoss F f) hf').trans
        (le_sup (f := fun g => F.sup (edgeLoss F g)) hf)
    exact Nat.add_le_add hA hB

theorem merge_card (hE : GoodEdges U a E) (hF : GoodEdges V b F)
    (he : e ∈ E) (hf : f ∈ F) :
    (merge U V E F e f).card = E.card + F.card + 3 := by
  unfold merge
  rw [mergeSides_card, rootSides_card hE he, rootSides_card hF hf]
  omega

theorem merge_injective (hE : GoodEdges U a E) (hF : GoodEdges V b F)
    (he : e ∈ E) (he' : e' ∈ E) (hf : f ∈ F) (hf' : f' ∈ F)
    (h : merge U V E F e f = merge U V E F e' f') : e = e' ∧ f = f' := by
  have hs := mergeSides_injective _ _ _ _ h
  exact ⟨rootSides_injective hE he he' hs.1, rootSides_injective hF hf hf' hs.2⟩

theorem candidates_card (hE : GoodEdges U a E) (hF : GoodEdges V b F) :
    (candidates U V E F).card = E.card * F.card := by
  unfold candidates
  have hinj : Set.InjOn (fun p : Finset α × Finset β => merge U V E F p.1 p.2)
      (↑(E ×ˢ F : Finset (Finset α × Finset β))) := by
    intro p hp q hq h
    have hp' := mem_product.mp (Finset.mem_coe.mp hp)
    have hq' := mem_product.mp (Finset.mem_coe.mp hq)
    have hh := merge_injective hE hF hp'.1 hq'.1 hp'.2 hq'.2 h
    exact Prod.ext hh.1 hh.2
  rw [card_image_of_injOn hinj, card_product]

theorem merge_mem_candidates (he : e ∈ E) (hf : f ∈ F) :
    merge U V E F e f ∈ candidates U V E F :=
  mem_image.mpr ⟨(e,f), mem_product.mpr ⟨he,hf⟩, rfl⟩

theorem candidates_uniform_card (hE : GoodEdges U a E) (hF : GoodEdges V b F)
    (T : Finset (Split α β)) (hT : T ∈ candidates U V E F) :
    T.card = E.card + F.card + 3 := by
  obtain ⟨⟨e,f⟩, h, rfl⟩ := mem_image.mp hT
  exact merge_card hE hF (mem_product.mp h).1 (mem_product.mp h).2

/-- Every admissible guide is the unique optimum, at full split-set level. -/
theorem feasible_guide_unique {C : Finset (Finset γ)} {G T : Finset γ} {m : ℕ}
    (hG : G ∈ C) (hc : ∀ R ∈ C, R.card = m) : Optimal C G T ↔ T = G := by
  constructor
  · intro h
    have hl : loss T G = 0 := Nat.eq_zero_of_le_zero (by simpa [loss] using h.2 G hG)
    have hsub : G ⊆ T := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hl)
    exact (eq_of_subset_of_card_le hsub (by rw [hc T h.1, hc G hG])).symm
  · rintro rfl
    exact ⟨hG, fun R hR => by simp [loss]⟩

theorem literal_restriction (hE : GoodEdges U a E) (he : e ∈ E) :
    (rootSides U E e).image (canonicalSide U a) = E := by
  ext c
  constructor
  · intro h
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    rcases mem_union.mp hd with hp | hn
    · have hdE := positive_subset E e hp
      simpa [canonicalSide, absent_anchor hE hdE] using hdE
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
      have hqE := negative_subset he hq
      rw [canonicalSide, ite_eq_left (present_anchor_complement hE hqE),
        Finset.sdiff_sdiff_eq_self (hE.2 q hqE).2.1]
      exact hqE
  · intro hc
    by_cases ha : c ∈ ancestors E e
    · have hn : c ∈ negative E e := mem_insert_of_mem ha
      refine mem_image.mpr ⟨U \ c, mem_union.mpr (Or.inr (mem_image.mpr ⟨c, hn, rfl⟩)), ?_⟩
      rw [canonicalSide, ite_eq_left (present_anchor_complement hE hc),
        Finset.sdiff_sdiff_eq_self (hE.2 c hc).2.1]
    · refine mem_image.mpr ⟨c, mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hc,ha⟩)), ?_⟩
      simp [canonicalSide, absent_anchor hE hc]

theorem merge_restrict_left (hE : GoodEdges U a E) (he : e ∈ E) :
    restrictLeft U a (merge U V E F e f) = E := by
  have hset : U.powerset.filter (fun c => leftTag c ∈ merge U V E F e f) =
      rootSides U E e := by
    ext c
    simp only [mem_filter, mem_powerset, merge, left_mem]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨le_of_lt (rootSides_proper hE he h).2,h⟩
  rw [restrictLeft, hset, literal_restriction hE he]

theorem merge_restrict_right (hF : GoodEdges V b F) (hf : f ∈ F) :
    restrictRight V b (merge U V E F e f) = F := by
  have hset : V.powerset.filter (fun c => rightTag c ∈ merge U V E F e f) =
      rootSides V F f := by
    ext c
    simp only [mem_filter, mem_powerset, merge, right_mem]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨le_of_lt (rootSides_proper hF hf h).2,h⟩
  rw [restrictRight, hset, literal_restriction hF hf]

theorem fixedSplits_card (U : Finset α) (V : Finset β) :
    (fixedSplits U V).card = U.card + V.card + 1 := by
  rw [fixedSplits, mergeSides_card]
  have hiα : Function.Injective (fun x : α => ({x} : Finset α)) := by
    intro x y h; simpa using h
  have hiβ : Function.Injective (fun x : β => ({x} : Finset β)) := by
    intro x y h; simpa using h
  simp only [localTrivial, card_image_of_injective _ hiα, card_image_of_injective _ hiβ]

theorem fixedSplits_subset (hE : Hierarchy U a E) (hF : Hierarchy V b F)
    (he : e ∈ E) (hf : f ∈ F) : fixedSplits U V ⊆ merge U V E F e f := by
  intro s hs
  cases s with
  | none => exact bridge_mem _ _
  | some s =>
    cases s with
    | inl c =>
      exact (left_mem _ _ _).mpr (localTrivial_subset hE he ((left_mem _ _ _).mp hs))
    | inr c =>
      exact (right_mem _ _ _).mpr (localTrivial_subset hF hf ((right_mem _ _ _).mp hs))

/-- All leaf splits and the bridge survive, uniformly over both attachments. -/
theorem general_degradation_bound (hE : Hierarchy U a E) (hF : Hierarchy V b F)
    (he : e ∈ E) (he' : e' ∈ E) (hf : f ∈ F) (hf' : f' ∈ F) :
    loss (merge U V E F e' f') (merge U V E F e f) + U.card + V.card + 1
      ≤ E.card + F.card + 3 := by
  have hfix := fixedSplits_subset hE hF he hf
  have hfix' := fixedSplits_subset hE hF he' hf'
  have hsub : merge U V E F e f \ merge U V E F e' f' ⊆
      merge U V E F e f \ fixedSplits U V := by
    intro s hs
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hs).1, fun h => (mem_sdiff.mp hs).2 (hfix' h)⟩
  have hc := card_le_card hsub
  have hsum := card_sdiff_add_card_eq_card hfix
  rw [fixedSplits_card, merge_card hE.1 hF.1 he hf] at hsum
  unfold loss
  omega

theorem binary_degradation_bound (hE : Hierarchy U a E) (hF : Hierarchy V b F)
    (ha : 3 ≤ U.card) (hb : 3 ≤ V.card)
    (hEc : E.card = 2*U.card-3) (hFc : F.card = 2*V.card-3)
    (he : e ∈ E) (he' : e' ∈ E) (hf : f ∈ F) (hf' : f' ∈ F) :
    loss (merge U V E F e' f') (merge U V E F e f) ≤ U.card + V.card - 4 := by
  have h := general_degradation_bound hE hF he he' hf hf'
  omega

theorem merge_centroid (hE : GoodEdges U a E) (hF : GoodEdges V b F)
    (he : e ∈ E) (hf : f ∈ F) {k : ℕ} (hUk : U.card = k) (hVk : V.card = k)
    (s : Split α β) : Centroid k (merge U V E F e f) s ↔ s = none := by
  have small : ∀ s ∈ merge U V E F e f, s ≠ none → balance k s < k := by
    intro s hs hne
    cases s with
    | none => exact False.elim (hne rfl)
    | some s =>
      cases s with
      | inl c =>
        have hc : c ∈ rootSides U E e := (left_mem _ _ _).mp hs
        have hlt := card_lt_card (rootSides_proper hE he hc).2
        have hck : c.card < k := by simpa [hUk] using hlt
        exact (min_le_left _ _).trans_lt hck
      | inr c =>
        have hc : c ∈ rootSides V F f := (right_mem _ _ _).mp hs
        have hlt := card_lt_card (rootSides_proper hF hf hc).2
        have hck : c.card < k := by simpa [hVk] using hlt
        exact (min_le_left _ _).trans_lt hck
  constructor
  · intro h
    by_contra hne
    have hk : k ≤ balance k s := h.2 none (bridge_mem _ _)
    exact (not_lt_of_ge hk) (small s h.1 hne)
  · rintro rfl
    refine ⟨bridge_mem _ _, ?_⟩
    intro t ht
    by_cases h : t = none
    · subst t; exact le_rfl
    · exact le_of_lt (small t ht h)

end GuideDegradation
