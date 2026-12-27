module

public import WeightedLoss.Profiles

@[expose] public section

namespace WeightedLossChallenge
open WeightedLoss

-- Lemma1
theorem event_sum_loss_identity (es : List Event) :
  (es.map Event.loss).sum = (es.map Event.dc).sum + 2 * (es.map Event.dup).sum := by
  exact WeightedLoss.event_sum_loss_identity es

-- Lemma2
theorem root_survival {g : Gene} {h : Host} {θ : Switching}
  (a : At g h) (sat : Satisfied θ a.requirements) : RootKept θ h := by
  exact WeightedLoss.At.root_kept a sat

-- Theorem3 exact-root
theorem regular_at {g : Gene} {h : Host} {θ : Switching}
    (a : At g h) (sat : Satisfied θ a.requirements) :
    ∃ b : At g (h.prune θ), b.score = a.score := by
  exact WeightedLoss.regular_at a sat

-- Theorem3 continuation
theorem regular_down {g : Gene} {h : Host} {θ : Switching}
    (a : Down g h) (sat : Satisfied θ a.requirements) :
    ∃ b : Down g (h.prune θ), b.score = a.score := by
  exact WeightedLoss.regular_down a sat

-- Theorem3 weighted
theorem regular_weighted_at {g : Gene} {h : Host} {θ : Switching}
  (a : At g h) (sat : Satisfied θ a.requirements) (α β : ℝ) :
  ∃ b : At g (h.prune θ), weightedCost α β b.score = weightedCost α β a.score := by
  exact WeightedLoss.regular_weighted_at a sat α β

-- Theorem4
theorem switching_lower_bound {g : Gene} {h : Host} (θ : Switching)
  (a : At g (h.prune θ)) :
  ∃ k, Subhost h k ∧ ∃ b : At g k, SameDupLeLoss b.score a.score := by
  exact WeightedLoss.switching_lower_bound θ a

-- Theorem4 weighted
theorem weighted_lower_bound {p q : Score} (h : SameDupLeLoss p q)
  (α β : ℝ) (hβ : 0 ≤ β) : weightedCost α β p ≤ weightedCost α β q := by
  exact WeightedLoss.weighted_lower_bound h α β hβ

-- Proposition5 exact-root
theorem at_branch_scores (a b : Gene) (t : Tag) (l r : Host) :
  AtScores (.fork a b) (.branch t l r) =
    convolution (AtScores a (.branch t l r)) (AtScores b (.branch t l r)) 1 0 ∪
    convolution (AtScores a (.branch t l r)) (DownScores b l) 1 1 ∪
    convolution (AtScores a (.branch t l r)) (DownScores b r) 1 1 ∪
    convolution (DownScores a l) (AtScores b (.branch t l r)) 1 1 ∪
    convolution (DownScores a r) (AtScores b (.branch t l r)) 1 1 ∪
    convolution (DownScores a l) (DownScores b r) 0 0 ∪
    convolution (DownScores a r) (DownScores b l) 0 0 := by
  exact WeightedLoss.at_branch_scores a b t l r

-- Proposition5 continuation
theorem down_branch_scores (g : Gene) (t : Tag) (l r : Host) :
  DownScores g (.branch t l r) = AtScores g (.branch t l r) ∪
    (shiftLoss · t.leftWeight) '' DownScores g l ∪
    (shiftLoss · t.rightWeight) '' DownScores g r := by
  exact WeightedLoss.down_branch_scores g t l r

-- Proposition5 unary
theorem down_unary_scores (g : Gene) (h : Host) :
  DownScores g (.unary h) = DownScores g h := by
  exact WeightedLoss.down_unary_scores g h

-- Theorem6.1
theorem profile_covers {A : Set Score} {p : Score} (hp : p ∈ A) :
  ∃ q ∈ profile A, SameDupLeLoss q p := by
  exact WeightedLoss.profile_covers hp

-- Theorem6.2 convolution
theorem profile_convolution (A B : Set Score) (d l : ℕ) :
  profile (convolution A B d l) =
    profile (convolution (profile A) (profile B) d l) := by
  exact WeightedLoss.profile_convolution A B d l

-- Theorem6.2 union
theorem profile_union (A B : Set Score) :
  profile (A ∪ B) = profile (profile A ∪ profile B) := by
  exact WeightedLoss.profile_union A B

-- Theorem6.1 weighted
theorem weighted_profile_representative {A : Set Score} {p : Score} (hp : p ∈ A)
  (α β : ℝ) (hβ : 0 ≤ β) :
  ∃ q ∈ profile A, weightedCost α β q ≤ weightedCost α β p := by
  exact WeightedLoss.weighted_profile_representative hp α β hβ

-- Theorem6.3
theorem finite_profile_card {g : Gene} {h : Host} (P : Finset Score)
  (hP : ∀ p ∈ P, p ∈ profile (AtScores g h)) : P.card ≤ g.leaves := by
  exact WeightedLoss.finite_profile_card P hP

-- Theorem7 convolution
theorem convolution_work_identity (g : Gene) :
  2 * g.crossWork + g.leaves = g.leaves * g.leaves := by
  exact WeightedLoss.convolution_work_identity g

-- Theorem7 scans
theorem profile_scan_work (g : Gene) : g.scanWork ≤ g.leaves * g.leaves := by
  exact WeightedLoss.profile_scan_work g

-- Theorem7 branch tree
theorem branching_call_count (r : ℕ) : calls r + 1 = 2 ^ (r + 1) := by
  exact WeightedLoss.branching_call_count r

-- Lemma1 weighted consequence
theorem event_weighted_identity (es : List Event) (α β : ℝ) :
    α * (((es.map Event.dup).sum : ℤ) : ℝ) +
      β * (((es.map Event.loss).sum : ℤ) : ℝ) =
    β * (((es.map Event.dc).sum : ℤ) : ℝ) +
      (α + 2 * β) * (((es.map Event.dup).sum : ℤ) : ℝ) := by
  exact WeightedLoss.event_weighted_identity es α β

end WeightedLossChallenge
