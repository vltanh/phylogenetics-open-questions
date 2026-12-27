module

public import RobustSupertree.Defs

@[expose] public section

namespace RobustSupertree

/-- Lemma 1, the inclusion for the witness partition of a noncherry.
    The existence of this partition comes from the internal path edge in TeX. -/
theorem witness_subset_rejected_or_wrong {ι : Type*} [DecidableEq ι]
    (W R E : Finset ι) (h : ∀ i ∈ W, i ∉ E → i ∈ R) :
    W ⊆ R ∪ E := by
  intro i hi
  by_cases he : i ∈ E
  · exact Finset.mem_union_right R he
  · exact Finset.mem_union_left E (h i hi he)

/-- Lemma 2, lifting a partition preserves all indexed witnesses. -/
theorem lifted_witnesses {ι X Y : Type*} [Fintype ι] [DecidableEq Y]
    (scopes : Scopes ι X) (project : X → Y) (part : Y → Fin 4) :
    witnesses (translateScopes scopes project) part = witnesses scopes (part ∘ project) := by
  classical
  ext i
  simp only [witnesses, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h j
    obtain ⟨y, hy, hpart⟩ := h j
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, hx, hpart⟩
  · intro h j
    obtain ⟨x, hx, hpart⟩ := h j
    exact ⟨project x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, hpart⟩

/-- Lemma 2, after a correct contraction error sets only shrink.
    The cherry restriction identity supplies hgood separately in TeX. -/
theorem transformed_errors_only_shrink {ι A B : Type*} [Fintype ι]
    [DecidableEq A] [DecidableEq B]
    (oldTruth oldObserved : ι → A) (newTruth newObserved : ι → B)
    (hgood : ∀ i, oldTruth i = oldObserved i → newTruth i = newObserved i) :
    disagreements newTruth newObserved ⊆ disagreements oldTruth oldObserved := by
  intro i hi
  simp only [disagreements, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun h => hi (hgood i h)

/-- Theorem 3, every true cherry is admissible, and each witness for a false
    cherry must intersect outside its reject set and the true error set. -/
theorem admissible_exactly_for_cherries {ι Pair : Type*} [DecidableEq ι]
    (Allowed : Finset ι → Prop) (down : DownwardClosed Allowed)
    (cherry : Pair → Prop) (refute : Pair → Finset ι) (E : Finset ι)
    (hE : Allowed E)
    (hTrue : ∀ p, cherry p → refute p ⊆ E)
    (hFalse : ∀ p, ¬ cherry p → ∃ W : Finset ι, W ⊆ refute p ∪ E ∧
      ∀ F G, Allowed F → Allowed G → ¬ W ⊆ F ∪ G) :
    ∀ p, Allowed (refute p) ↔ cherry p := by
  intro p
  constructor
  · intro ha
    by_contra hc
    obtain ⟨W, hsub, hsep⟩ := hFalse p hc
    exact (hsep (refute p) E ha hE) hsub
  · exact fun hc => down (hTrue p hc) hE

/-- Theorem 3, an observed word can be formed from two candidate words
    when their difference support lies in the union of two allowed sets. -/
theorem construct_ambiguous_word {ι A : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq A]
    (v w : ι → A) (F₁ F₂ : Finset ι)
    (hcover : disagreements v w ⊆ F₁ ∪ F₂) :
    ∃ observed, disagreements v observed ⊆ F₁ ∧ disagreements w observed ⊆ F₂ := by
  refine ⟨fun i => if i ∈ F₁ then w i else v i, ?_, ?_⟩
  · intro i hi
    simp only [disagreements, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra h
    exact hi (ite_eq_right h).symm
  · intro i hi
    simp only [disagreements, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h₁ : i ∉ F₁ := fun h => hi (ite_eq_left h).symm
    have hd : i ∈ disagreements v w := by
      simpa [disagreements, h₁, ne_comm] using hi
    exact (Finset.mem_union.mp (hcover hd)).resolve_left h₁

/-- Theorem 3, coverage and ambiguity are equivalent given the source-word
    difference witnesses and the nearest-neighbor-interchange examples.
    These tree-specific prerequisites are the manuscript bridges. -/
theorem universal_criterion {ι X A Tree : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq A]
    (scopes : Scopes ι X) (word : Tree → ι → A)
    (allowed : Finset ι → Prop) (down : DownwardClosed allowed)
    (hNecessary : ∀ (part : X → Fin 4), Function.Surjective part →
      ∃ T U, T ≠ U ∧ disagreements (word T) (word U) = witnesses scopes part)
    (hSufficient : ∀ T U, T ≠ U →
      ∃ part : X → Fin 4, Function.Surjective part ∧
        witnesses scopes part ⊆ disagreements (word T) (word U)) :
    UniversalUnique word allowed ↔ UncoveredWitness scopes allowed := by
  constructor
  · intro unique part surj F₁ F₂ h₁ h₂ hcover
    obtain ⟨T, U, hne, heq⟩ := hNecessary part surj
    obtain ⟨observed, hT, hU⟩ := construct_ambiguous_word (word T) (word U) F₁ F₂
      (heq ▸ hcover)
    exact hne (unique T U observed (down hT h₁) (down hU h₂))
  · intro uncovered T U observed hT hU
    by_contra hne
    obtain ⟨part, surj, hsub⟩ := hSufficient T U hne
    apply uncovered part surj _ _ hT hU
    intro i hi
    have hd := hsub hi
    simp only [disagreements, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simp only [Finset.mem_union, disagreements, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hv : word T i = observed i
    · exact Or.inr (fun hu => hd (hv.trans hu.symm))
    · exact Or.inl hv

/-- Corollary 4, strict cardinality radius selects a true cherry without a budget input. -/
theorem minimum_refutation_correct {ι Pair : Type*} [DecidableEq ι]
    (d e : ℕ) (hgap : 2*e < d)
    (cherry : Pair → Prop) (candidate : Pair) (refute : Pair → Finset ι) (E : Finset ι)
    (hE : E.card ≤ e) (hex : ∃ p, cherry p)
    (hMin : ∀ p, (refute candidate).card ≤ (refute p).card)
    (hTrue : ∀ p, cherry p → refute p ⊆ E)
    (hFalse : ∀ p, ¬ cherry p →
      ∃ W : Finset ι, d ≤ W.card ∧ W ⊆ refute p ∪ E) :
    cherry candidate := by
  by_contra hn
  obtain ⟨p, hp⟩ := hex
  obtain ⟨W, hW, hsub⟩ := hFalse candidate hn
  have hc : (refute candidate).card ≤ e :=
    (hMin p).trans ((Finset.card_le_card (hTrue p hp)).trans hE)
  have hu := Finset.card_le_card hsub
  have hsum := Finset.card_union_le (refute candidate) E
  omega

/-- Section 3, removing s known erasures leaves sufficient distance for correcting e errors. -/
theorem erasure_radius {ι : Type*} [DecidableEq ι]
    (W erased : Finset ι) (d e s : ℕ)
    (h₁ : d ≤ W.card) (h₂ : erased.card ≤ s) (hgap : 2*e+s < d) :
    2*e < (W \ erased).card := by
  have hsplit := Finset.card_sdiff_add_card_inter W erased
  have hcap : (W ∩ erased).card ≤ erased.card :=
    Finset.card_le_card Finset.inter_subset_right
  omega

/-- Section 3, restoring the cherries from the unique terminal topology.
    The map restoring a deleted cherry sends the contracted truth to the
    previous truth whenever the algorithm chooses a true cherry. -/
theorem restore_chain {Tree : ℕ → Type*} (n : ℕ)
    (restore : ∀ k, Tree (k + 1) → Tree k)
    (truth decoded : ∀ k, Tree k)
    (htruth : ∀ k, k < n → restore k (truth (k + 1)) = truth k)
    (hdecoded : ∀ k, k < n → restore k (decoded (k + 1)) = decoded k)
    (terminal : truth n = decoded n) :
    truth 0 = decoded 0 := by
  suffices h : ∀ k, k ≤ n → truth k = decoded k by exact h 0 (Nat.zero_le n)
  intro k hk
  induction hk using Nat.decreasingInduction with
  | of_succ k hk ih =>
    rw [← htruth k hk, ← hdecoded k hk, ih]
  | self => exact terminal

/-- A witness set fits in two error budgets exactly at or below the excluded radius. -/
theorem witness_cover_iff {ι : Type*} [DecidableEq ι] (W : Finset ι) (e : ℕ) :
    (∃ F G : Finset ι, F.card ≤ e ∧ G.card ≤ e ∧ W ⊆ F ∪ G) ↔ W.card ≤ 2 * e := by
  constructor
  · rintro ⟨F, G, hF, hG, hcover⟩
    have h₁ := Finset.card_le_card hcover
    have h₂ := Finset.card_union_le F G
    omega
  · intro h
    obtain ⟨F, hF, hcard⟩ := Finset.exists_subset_card_eq
      (Nat.min_le_left W.card e) (s := W)
    have hsplit := Finset.card_sdiff_add_card_eq_card hF
    refine ⟨F, W \ F, ?_, ?_, ?_⟩
    · omega
    · omega
    · intro i hi
      by_cases himem : i ∈ F
      · exact Finset.mem_union_left _ himem
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, himem⟩)

/-- Erasing indices and covering surviving witnesses has the exact combined budget. -/
theorem erasure_cover_iff {ι : Type*} [DecidableEq ι] (W : Finset ι) (e s : ℕ) :
    (∃ erased F G : Finset ι, erased.card ≤ s ∧ F.card ≤ e ∧ G.card ≤ e ∧
      W \ erased ⊆ F ∪ G) ↔ W.card ≤ s + 2 * e := by
  constructor
  · rintro ⟨erased, F, G, hs, hF, hG, hcover⟩
    have h := (witness_cover_iff (W \ erased) e).mp ⟨F, G, hF, hG, hcover⟩
    have hsum : W.card ≤ (W \ erased).card + erased.card :=
      Finset.card_le_card_sdiff_add_card
    omega
  · intro h
    obtain ⟨erased, hsubset, hcard⟩ := Finset.exists_subset_card_eq
      (Nat.min_le_left W.card s) (s := W)
    have hsplit := Finset.card_sdiff_add_card_eq_card hsubset
    have hremaining : (W \ erased).card ≤ 2 * e := by omega
    obtain ⟨F, G, hF, hG, hcover⟩ := (witness_cover_iff (W \ erased) e).mpr hremaining
    exact ⟨erased, F, G, hcard.le.trans (Nat.min_le_right W.card s), hF, hG, hcover⟩

/-- A surjective leaf projection preserves the uncovered-witness condition. -/
theorem uncovered_witnesses_of_projection {ι X Y : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq Y] (scopes : Scopes ι X) (project : X → Y)
    (surj : Function.Surjective project) (allowed : Finset ι → Prop)
    (uncovered : UncoveredWitness scopes allowed) :
    UncoveredWitness (translateScopes scopes project) allowed := by
  intro part hp F G hF hG
  rw [lifted_witnesses]
  exact uncovered (part ∘ project) (hp.comp surj) F G hF hG

end RobustSupertree
