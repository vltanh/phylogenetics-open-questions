module

public import FixedLeafSymmetry

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Filter Topology

variable {V : Type*} {A B : Type*} {n r : ℕ}

theorem network_model (G : Net n) (r : ℕ) :
    Fintype.card G.V = 2 * (n + G.rank) ∧ G.arcs = arcCount n G.rank ∧ Finite (Tier n r) := by
  exact Proof.network_model G r

theorem folding :
    ∃ C : ℕ, 0 < C ∧ ∀ n r : ℕ, moved n r ≤ ∑ j ∈ range (r - 1),
      (2 * (n + j)) * C ^ (r - j) * total n j := by
  exact Proof.folding

theorem parallel_bound (n r : ℕ) :
    2 * total n (r + 1) ≤ 2 * simple n (r + 1) + 2 * moved n (r + 1) +
      (arcCount n r + 1) * total n r + arcCount n r * simple n r := by
  exact Proof.parallel_bound n r

theorem growth (n r : ℕ) : (arcCount n r : ℝ) * ((arcCount n r : ℝ) - 1) * weight n r ≤
    4 * ((r+1 : ℕ) : ℝ) * weight n (r+1) := by
  exact Proof.growth n r

theorem weight_pos (hn : 0 < n) (hr : 2 ≤ r) : 0 < weight n r := by
  exact Proof.weight_pos hn hr

theorem denominator_pos (hn : 0 < n) (hr : 2 ≤ r) : 0 < simple n r := by
  exact Proof.denominator_pos hn hr

theorem uniform_moved :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      ((n : ℝ)+r)^3 * moved n r ≤ B * r * (r-1 : ℝ) * weight n r := by
  exact Proof.uniform_moved

theorem uniform_upper :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      ((n : ℝ)+r)^3 * probability n r ≤ B * r * (r-1 : ℝ) := by
  exact Proof.uniform_upper

theorem fixed_leaf_limit (n : ℕ) (hn : 0 < n) :
    Tendsto (fun r => probability n r) atTop (𝓝 0) := by
  exact Proof.fixed_leaf_limit n hn

theorem fixed_leaf_conjecture_false (n : ℕ) (hn : 0 < n) :
    ¬ Tendsto (fun r => probability n r) atTop (𝓝 1) := by
  exact Proof.fixed_leaf_conjecture_false n hn

theorem growing_leaves_limit (r : ℕ → ℕ) :
    Tendsto (fun n => probability n (r n)) atTop (𝓝 0) := by
  exact Proof.growing_leaves_limit r

theorem delete_bound (n r : ℕ) :
    (r+1) * rigid n (r+1) ≤ (arcCount n r)^2 * total n r := by
  exact Proof.delete_bound n r

theorem crossed_bound (n r : ℕ) :
    treeCount n r * rigid n r ≤ symmetric n (r+2) := by
  exact Proof.crossed_bound n r

theorem rigid_comparison :
    ∃ D : ℝ, 0 < D ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      (total n r : ℝ) ≤ D * rigid n r := by
  exact Proof.rigid_comparison

theorem uniform_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      c * r * (r-1 : ℝ) ≤ ((n : ℝ)+r)^3 * probability n r := by
  exact Proof.uniform_lower

theorem sharp_rate :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      c * r * (r-1 : ℝ) ≤ ((n : ℝ)+r)^3 * probability n r ∧
      ((n : ℝ)+r)^3 * probability n r ≤ B * r * (r-1 : ℝ) := by
  exact Proof.sharp_rate

theorem sampling_bias (n r : ℕ) (hw : 0 < weight n r)
    (hp : probability n r ≤ 1/2) :
    bias n r = rigid n r * (1 / weight n r - 1 / (simple n r : ℝ)) ∧
      probability n r / 3 ≤ bias n r ∧ bias n r ≤ probability n r := by
  exact Proof.sampling_bias n r hw hp

theorem bias_rate :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → 2 ≤ r → k ≤ n+r →
      c * r * (r-1 : ℝ) ≤ ((n : ℝ)+r)^3 * bias n r ∧
      ((n : ℝ)+r)^3 * bias n r ≤ B * r * (r-1 : ℝ) := by
  exact Proof.bias_rate

theorem multigraph_rate :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → 2 ≤ r → k ≤ n+r →
      c * r * (r-1 : ℝ) ≤ ((n : ℝ)+r)^3 * ((moved n r : ℝ) / total n r) ∧
      ((n : ℝ)+r)^3 * ((moved n r : ℝ) / total n r) ≤ B * r * (r-1 : ℝ) := by
  exact Proof.multigraph_rate

theorem leading_counts (n : ℕ) (hn : 0 < n) :
    ∃ L : ℝ, 0 < L ∧ ∃ k : ℕ, ∀ r, k ≤ r →
      |Real.log (rigid n r) - (r : ℝ) * Real.log r| ≤ L*r ∧
      |Real.log (symmetric n r) - (r : ℝ) * Real.log r| ≤ L*r := by
  exact Proof.leading_counts n hn

theorem parent_order_divisibility (G X : Type*) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (r : ℕ) (horders : Fintype.card X = 2 ^ r)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Fintype.card G ∣ 2 ^ r := by
  exact Proof.parent_order_divisibility G X r horders hfree

theorem order_divides {G : Net n} (h : G.Simple) : G.order ∣ 2 ^ G.rank := by
  exact Proof.order_divides h

theorem port_pairing_count [Fintype V] (n r : ℕ) (autOrder : V → ℕ)
    (hgroups : ∀ v, 0 < autOrder v ∧ autOrder v ≤ 2 ^ r)
    (hlabelled : weightSum autOrder * (2 : ℚ) ^ (treeCount n r + r) *
      ((treeCount n r).factorial : ℚ) * (r.factorial : ℚ) ≤ (arcCount n r).factorial) :
    Fintype.card V * 2 ^ treeCount n r * (treeCount n r).factorial * r.factorial ≤
      (arcCount n r).factorial := by
  exact Proof.port_pairing_count n r autOrder hgroups hlabelled

theorem topology_bound (n r : ℕ) :
    simple n r * 2 ^ treeCount n r * (treeCount n r).factorial * r.factorial ≤
      (arcCount n r).factorial := by
  exact Proof.topology_bound n r

theorem permutation_family_count (A : Type*) [Fintype A] (k : ℕ)
    (twoChains : Equiv.Perm (Fin k) → A) (recover : Function.Injective twoChains) :
    k.factorial ≤ Fintype.card A := by
  exact Proof.permutation_family_count A k twoChains recover

theorem gadget_multiplicity_count (m c : ℕ) (hm : 0 < m) :
    (arcMultiplicities m c).card = (m + c - 1).choose c := by
  exact Proof.gadget_multiplicity_count m c hm

theorem gadget_family_count (A B : Type*) [Fintype A] [Fintype B]
    (m c : ℕ) (hm : 0 < m)
    (insert : A × {x // x ∈ arcMultiplicities m c} → B)
    (recover : Function.Injective insert) :
    Fintype.card B ≥ (m + c - 1).choose c * Fintype.card A := by
  exact Proof.gadget_family_count A B m c hm insert recover

theorem weighted_growth_step [Fintype A] [Fintype B] (n r : ℕ)
    (autA marksA : A → ℕ) (autB marksB : B → ℕ)
    (hposA : ∀ a, 0 < autA a) (hposB : ∀ b, 0 < autB b)
    (hinput : ∀ a, (arcCount n r).choose 2 ≤ marksA a)
    (houtput : ∀ b, marksB b ≤ 2 * (r + 1))
    (hmarks : markedWeightSum autA marksA = markedWeightSum autB marksB) :
    (((arcCount n r).choose 2 : ℕ) : ℚ) * weightSum autA ≤
      2 * ((r + 1 : ℕ) : ℚ) * weightSum autB := by
  exact Proof.weighted_growth_step n r autA marksA autB marksB hposA hposB hinput houtput hmarks

theorem contractible_gadget_weight (Wsmall Wlarge Wmarked : ℚ) (m g : ℕ)
    (hWlarge : 0 < Wlarge) (hg : 0 < g)
    (hmark : (g : ℚ) * Wmarked = (m : ℚ) * Wsmall) :
    Wmarked / Wlarge = (m : ℚ) * Wsmall / ((g : ℚ) * Wlarge) := by
  exact Proof.contractible_gadget_weight Wsmall Wlarge Wmarked m g hWlarge hg hmark

end FixedLeafSymmetry
