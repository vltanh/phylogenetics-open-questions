module
public import LinearGNJ.Results
public section
namespace LinearGNJChallenge
open LinearGNJ

/-- Theorem 1. -/
theorem cutoff_prunes (b : ℕ) (s kept : Finset ℕ) (sub : kept ⊆ s)
    (cert : ∀ x ∈ s, x ∉ kept → b ≤ kept.card ∧ ∀ y ∈ kept, y < x) :
    Pruning b s kept := by
  exact LinearGNJ.cutoff_prunes b s kept sub cert

/-- Theorem 1. -/
theorem merge_pruned (b : ℕ) (s kept future : Finset ℕ) (prune : Pruning b s kept) :
    best b (s ∪ future) = best b (kept ∪ future) := by
  exact LinearGNJ.merge_pruned b s kept future prune

/-- Theorem 1. -/
theorem stratified_pruning (tiers : Finset ℕ) (quota : ℕ → ℕ) (s kept future : ℕ → Finset ℕ)
    (h : ∀ g ∈ tiers, Pruning (quota g) (s g) (kept g)) :
    diversities tiers quota (fun g => s g ∪ future g) =
      diversities tiers quota (fun g => kept g ∪ future g) := by
  exact LinearGNJ.stratified_pruning tiers quota s kept future h

/-- Theorem 2. -/
theorem share_sum (d groups : ℕ) : groups * (d / groups) + d % groups = d := by
  exact LinearGNJ.share_sum d groups

/-- Theorem 3. -/
theorem one_split (ref parent : Finset ℕ) (e : ℕ) (fresh : e ∉ parent) :
    missing ref (insert e parent) = missing ref parent - (if e ∈ ref then 1 else 0) := by
  exact LinearGNJ.one_split ref parent e fresh

/-- Theorem 3. -/
theorem interval_lookup (s : Finset ℕ) (lo hi : ℕ) (bounds : s ⊆ Finset.Icc lo hi) :
    s = Finset.Icc lo hi ↔ s.card = (Finset.Icc lo hi).card := by
  exact LinearGNJ.interval_lookup s lo hi bounds

end LinearGNJChallenge
