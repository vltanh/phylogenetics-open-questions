module

public import WeightedLoss.GraphSearch

@[expose] public section
namespace WeightedLossChallenge
open WeightedLoss

theorem event_sum_loss_identity (es : List Event) :
    (es.map Event.loss).sum = (es.map Event.dc).sum + 2 * (es.map Event.dup).sum := by
  exact WeightedLoss.event_sum_loss_identity es

theorem root_survival {g : Gene} {h : Host} {θ : Switching}
    (a : At g h) (sat : Satisfied θ a.requirements) : RootKept θ h := by
  exact WeightedLoss.At.root_kept a sat

theorem regular_at {g : Gene} {h : Host} {θ : Switching}
      (a : At g h) (sat : Satisfied θ a.requirements) :
      ∃ b : At g (h.prune θ), b.score = a.score := by
  exact WeightedLoss.regular_at a sat

theorem regular_down {g : Gene} {h : Host} {θ : Switching}
      (a : Down g h) (sat : Satisfied θ a.requirements) :
      ∃ b : Down g (h.prune θ), b.score = a.score := by
  exact WeightedLoss.regular_down a sat

theorem regular_weighted_at {g : Gene} {h : Host} {θ : Switching}
    (a : At g h) (sat : Satisfied θ a.requirements) (α β : ℝ) :
    ∃ b : At g (h.prune θ), weightedCost α β b.score = weightedCost α β a.score := by
  exact WeightedLoss.regular_weighted_at a sat α β

theorem switching_lower_bound {g : Gene} {h : Host} (θ : Switching)
    (a : At g (h.prune θ)) :
    ∃ k, Subhost h k ∧ ∃ b : At g k, SameDupLeLoss b.score a.score := by
  exact WeightedLoss.switching_lower_bound θ a

theorem weighted_lower_bound {p q : Score} (h : SameDupLeLoss p q)
    (α β : ℝ) (hβ : 0 ≤ β) : weightedCost α β p ≤ weightedCost α β q := by
  exact WeightedLoss.weighted_lower_bound h α β hβ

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

theorem down_branch_scores (g : Gene) (t : Tag) (l r : Host) :
    DownScores g (.branch t l r) = AtScores g (.branch t l r) ∪
      (shiftLoss · t.leftWeight) '' DownScores g l ∪
      (shiftLoss · t.rightWeight) '' DownScores g r := by
  exact WeightedLoss.down_branch_scores g t l r

theorem down_unary_scores (g : Gene) (h : Host) :
    DownScores g (.unary h) = DownScores g h := by
  exact WeightedLoss.down_unary_scores g h

theorem profile_covers {A : Set Score} {p : Score} (hp : p ∈ A) :
    ∃ q ∈ profile A, SameDupLeLoss q p := by
  exact WeightedLoss.profile_covers hp

theorem profile_convolution (A B : Set Score) (d l : ℕ) :
    profile (convolution A B d l) =
      profile (convolution (profile A) (profile B) d l) := by
  exact WeightedLoss.profile_convolution A B d l

theorem profile_union (A B : Set Score) :
    profile (A ∪ B) = profile (profile A ∪ profile B) := by
  exact WeightedLoss.profile_union A B

theorem weighted_profile_representative {A : Set Score} {p : Score} (hp : p ∈ A)
    (α β : ℝ) (hβ : 0 ≤ β) :
    ∃ q ∈ profile A, weightedCost α β q ≤ weightedCost α β p := by
  exact WeightedLoss.weighted_profile_representative hp α β hβ

theorem finite_profile_card {g : Gene} {h : Host} (P : Finset Score)
    (hP : ∀ p ∈ P, p ∈ profile (AtScores g h)) : P.card ≤ g.leaves := by
  exact WeightedLoss.finite_profile_card P hP

theorem convolution_work_identity (g : Gene) :
    2 * g.crossWork + g.leaves = g.leaves * g.leaves := by
  exact WeightedLoss.convolution_work_identity g

theorem profile_scan_work (g : Gene) : g.scanWork ≤ g.leaves * g.leaves := by
  exact WeightedLoss.profile_scan_work g

theorem branching_call_count (r : ℕ) : calls r + 1 = 2 ^ (r + 1) := by
  exact WeightedLoss.branching_call_count r

theorem event_weighted_identity (es : List Event) (α β : ℝ) :
    α * (((es.map Event.dup).sum : ℤ) : ℝ) +
      β * (((es.map Event.loss).sum : ℤ) : ℝ) =
    β * (((es.map Event.dc).sum : ℤ) : ℝ) +
      (α + 2 * β) * (((es.map Event.dup).sum : ℤ) : ℝ) := by
  exact WeightedLoss.event_weighted_identity es α β

theorem assign_prune (h : Host) (i : ℕ) (b : Bool) (θ : Switching) :
    (h.assign i b).prune θ = h.prune (Function.update θ i b) := by
  exact WeightedLoss.assign_prune h i b θ

theorem assign_vars (h : Host) (i : ℕ) (b : Bool) :
    (h.assign i b).vars ⊆ h.vars.erase i := by
  exact WeightedLoss.assign_vars h i b

theorem displayed_split (g : Gene) (h : Host) (i : ℕ) :
    displayed g h = displayed g (h.assign i false) ∪ displayed g (h.assign i true) := by
  exact WeightedLoss.displayed_split g h i

theorem access_survives {h k : Host} {xs : List Literal} (p : Access h k xs)
    (θ : Switching) (e : Satisfied θ xs) : Subhost (h.prune θ) (k.prune θ) := by
  exact WeightedLoss.access_survives p θ e

theorem displayed_bound {g : Gene} {h : Host} {s : Score} (hs : s ∈ displayed g h) :
    ∃ q ∈ relaxed g h, SameDupLeLoss q s := by
  exact WeightedLoss.displayed_bound hs

theorem supports_realized {g : Gene} {h : Host} {s : Score} {xs : List Literal}
    (a : Supports g h s xs) (θ : Switching) (e : Satisfied θ xs) :
    s ∈ relaxed g (h.prune θ) := by
  exact WeightedLoss.supports_realized a θ e

theorem consistent_iff (xs : List Literal) :
    (∀ i, ¬ Dispute xs i) ↔ ∃ θ, Satisfied θ xs := by
  exact WeightedLoss.consistent_iff xs

theorem dispute_active {g : Gene} {h : Host} {i : ℕ} (e : SplitAt g h i) : i ∈ h.vars := by
  exact WeightedLoss.dispute_active e

theorem pivot_exists {g : Gene} {h : Host} (e : ¬ Ready g h) : ∃ i, SplitAt g h i := by
  exact WeightedLoss.pivot_exists e

theorem pareto_below {S : Set Score} {p : Score} (e : p ∈ S) :
    ∃ q ∈ pareto S, q.1 ≤ p.1 ∧ q.2 ≤ p.2 := by
  exact WeightedLoss.pareto_below e

theorem frontier_union (A B : Set Score) :
    pareto (pareto A ∪ pareto B) = pareto (A ∪ B) := by
  exact WeightedLoss.frontier_union A B

theorem frontier_profile (A : Set Score) : pareto (profile A) = pareto A := by
  exact WeightedLoss.frontier_profile A

theorem ready_exact {g : Gene} {h : Host} (e : Ready g h) :
    pareto (relaxed g h) = pareto (displayed g h) := by
  exact WeightedLoss.ready_exact e

theorem search_terminates (g : Gene) (h : Host) : ∃ A k, Search g h A k := by
  exact WeightedLoss.search_terminates g h

theorem search_exact {g : Gene} {h : Host} {A : Set Score} {k : ℕ} (e : Search g h A k) :
    A = pareto (displayed g h) := by
  exact WeightedLoss.search_exact e

theorem search_calls {g : Gene} {h : Host} {A : Set Score} {k : ℕ} (e : Search g h A k) :
    k + 1 ≤ 2^(h.vars.card + 1) := by
  exact WeightedLoss.search_calls e

theorem search_weighted {g : Gene} {h : Host} {A : Set Score} {k : ℕ} (e : Search g h A k)
    (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β) {p : Score} (hp : p ∈ displayed g h) :
    ∃ q ∈ A, (∃ θ, q ∈ relaxed g (h.prune θ)) ∧ weightedCost α β q ≤ weightedCost α β p := by
  exact WeightedLoss.search_weighted e α β ha hb hp

theorem network_covered {V : Type*} (d : Network V) : Covered (d.unfolding d.root) := by
  exact WeightedLoss.network_covered d

theorem assign_covered {h : Host} (hc : Covered h) (i : ℕ) (b : Bool) :
    Covered (h.assign i b) := by
  exact WeightedLoss.assign_covered hc i b

theorem local_termination (g : Gene) (h : Host) : ∃ A k, LocalSearch g h A k := by
  exact WeightedLoss.local_termination g h

theorem local_refinement {g : Gene} {h : Host} {A : Set Score} {k : ℕ}
    (hc : Covered h) (e : LocalSearch g h A k) : Search g h A k := by
  exact WeightedLoss.local_refinement hc e

theorem network_search {V : Type*} (d : Network V) (g : Gene) (A : Set Score) (k : ℕ)
    (e : LocalSearch g (d.unfolding d.root) A k) :
    A = pareto (displayed g (d.unfolding d.root)) ∧
      k + 1 ≤ 2^((d.unfolding d.root).vars.card + 1) := by
  exact WeightedLoss.network_search d g A k e

end WeightedLossChallenge
