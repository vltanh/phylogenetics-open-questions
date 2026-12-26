module

public import RobustSupertree.Main

@[expose] public section

open RobustSupertree

namespace RobustSupertreeChallenge

/-- Lemma 1, the inclusion for the witness partition of a noncherry.
    The existence of this partition comes from the internal path edge in TeX. -/
theorem witness_subset_rejected_or_wrong {ι : Type*} [DecidableEq ι]
    (W R E : Finset ι) (h : ∀ i ∈ W, i ∉ E → i ∈ R) :
    W ⊆ R ∪ E := by
  exact RobustSupertree.witness_subset_rejected_or_wrong W R E h

/-- Lemma 2, lifting a partition preserves all indexed witnesses. -/
theorem lifted_witnesses {ι X Y : Type*} [Fintype ι] [DecidableEq Y]
    (scopes : Scopes ι X) (project : X → Y) (part : Y → Fin 4) :
    witnesses (translateScopes scopes project) part = witnesses scopes (part ∘ project) := by
  exact RobustSupertree.lifted_witnesses scopes project part

/-- Lemma 2, after a correct contraction error sets only shrink.
    The cherry restriction identity supplies hgood separately in TeX. -/
theorem transformed_errors_only_shrink {ι A B : Type*} [Fintype ι]
    [DecidableEq A] [DecidableEq B]
    (oldTruth oldObserved : ι → A) (newTruth newObserved : ι → B)
    (hgood : ∀ i, oldTruth i = oldObserved i → newTruth i = newObserved i) :
    disagreements newTruth newObserved ⊆ disagreements oldTruth oldObserved := by
  exact RobustSupertree.transformed_errors_only_shrink oldTruth oldObserved newTruth newObserved hgood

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
  exact RobustSupertree.admissible_exactly_for_cherries Allowed down cherry refute E hE hTrue hFalse

/-- Theorem 3, an observed word can be formed from two candidate words
    when their difference support lies in the union of two allowed sets. -/
theorem construct_ambiguous_word {ι A : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq A]
    (v w : ι → A) (F₁ F₂ : Finset ι)
    (hcover : disagreements v w ⊆ F₁ ∪ F₂) :
    ∃ observed, disagreements v observed ⊆ F₁ ∧ disagreements w observed ⊆ F₂ := by
  exact RobustSupertree.construct_ambiguous_word v w F₁ F₂ hcover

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
  exact RobustSupertree.universal_criterion scopes word allowed down hNecessary hSufficient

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
  exact RobustSupertree.minimum_refutation_correct d e hgap cherry candidate refute E hE hex hMin hTrue hFalse

/-- Section 3, removing s known erasures leaves sufficient distance for correcting e errors. -/
theorem erasure_radius {ι : Type*} [DecidableEq ι]
    (W erased : Finset ι) (d e s : ℕ)
    (h₁ : d ≤ W.card) (h₂ : erased.card ≤ s) (hgap : 2*e+s < d) :
    2*e < (W \ erased).card := by
  exact RobustSupertree.erasure_radius W erased d e s h₁ h₂ hgap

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
  exact RobustSupertree.restore_chain n restore truth decoded htruth hdecoded terminal

/-- A witness set fits in two error budgets exactly at or below the excluded radius. -/
theorem witness_cover_iff {ι : Type*} [DecidableEq ι] (W : Finset ι) (e : ℕ) :
    (∃ F G : Finset ι, F.card ≤ e ∧ G.card ≤ e ∧ W ⊆ F ∪ G) ↔ W.card ≤ 2 * e := by
  exact RobustSupertree.witness_cover_iff W e

/-- Erasing indices and covering surviving witnesses has the exact combined budget. -/
theorem erasure_cover_iff {ι : Type*} [DecidableEq ι] (W : Finset ι) (e s : ℕ) :
    (∃ erased F G : Finset ι, erased.card ≤ s ∧ F.card ≤ e ∧ G.card ≤ e ∧
      W \ erased ⊆ F ∪ G) ↔ W.card ≤ s + 2 * e := by
  exact RobustSupertree.erasure_cover_iff W e s

/-- A surjective leaf projection preserves the uncovered-witness condition. -/
theorem uncovered_witnesses_of_projection {ι X Y : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq Y] (scopes : Scopes ι X) (project : X → Y)
    (surj : Function.Surjective project) (allowed : Finset ι → Prop)
    (uncovered : UncoveredWitness scopes allowed) :
    UncoveredWitness (translateScopes scopes project) allowed := by
  exact RobustSupertree.uncovered_witnesses_of_projection scopes project surj allowed uncovered

end RobustSupertreeChallenge
