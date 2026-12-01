import BinaryViterbi.Gadgets

namespace BinaryViterbi

open Tree

theorem comb_succ (J k : ℕ) (hk : 1 ≤ k) :
    comb J (k + 1) = .fork (comb J k) (gadget J (k + 1)) := by
  cases k with
  | zero => omega
  | succ k => rfl

theorem prefixScore_succ (J k : ℕ) (q : ℝ) :
    prefixScore J (k + 1) q = prefixScore J k q +
      ((2 * (k + 1 : ℕ) : ℝ) + 4 * J + 1) * (3 - q) +
      hinge (2 * (k + 1) + 1) q := by
  have hi : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  simp only [prefixScore, hingeSum, Finset.sum_range_succ, hi]
  push_cast
  ring

theorem comb_nodes (J k : ℕ) (hk : 1 ≤ k) :
    (comb J k).nodes + 1 = 3 * k * k + (12 * J + 9) * k := by
  revert hk
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
      intro hk
      by_cases hz : k = 0
      · subst k
        simp [comb, gadget_nodes]
        omega
      · have hk' : 1 ≤ k := by omega
        rw [comb_succ J k hk', Tree.nodes, gadget_nodes]
        have hp := ih hk'
        nlinarith

theorem construction_size (k : ℕ) (hk : 1 ≤ k) :
    (construction k).nodes + 1 = 30 * k * k + 42 * k ∧
    (construction k).leaves = 15 * k * k + 21 * k := by
  have hn := comb_nodes (k + 1) k hk
  constructor
  · simp only [construction, skeleton, complete_nodes]
    nlinarith
  · simp only [construction, skeleton, complete_leaves]
    nlinarith

/-- Exact states of the comb, including the one-unit correction at its actual root. -/
theorem comb_values (J k : ℕ) (hk : 1 ≤ k) {q : ℝ}
    (hq : 0 ≤ q) (hqu : q ≤ 1) (hJ : 1 ≤ (2 * J + 1 : ℝ) * q) :
    (attached (comb J k) q).1 =
      prefixScore J k q + (((k - 1) / 2 : ℕ) : ℝ) * (3 - q) ∧
    best (comb J k) q =
      prefixScore J k q + ((k / 2 : ℕ) : ℝ) * (3 - q) ∧
    (2 ≤ k → (attached (comb J k) q).2 =
      prefixScore J k q + ((k / 2 : ℕ) : ℝ) * (3 - q)) := by
  revert hk
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
      intro hk
      by_cases hz : k = 0
      · subst k
        have hg := gadget_values J 1 hq hqu hJ
        simp only [comb]
        constructor
        · convert hg.1 using 1 <;> norm_num [prefixScore, hingeSum, Finset.sum_range_succ] <;> ring <;> simp
        constructor
        · convert hg.2.2 using 1 <;> norm_num [prefixScore, hingeSum, Finset.sum_range_succ] <;> ring <;> simp
        · intro hf; omega
      · have hk' : 1 ≤ k := by omega
        have hp := ih hk'
        have hg := gadget_values J (k + 1) hq hqu hJ
        have hu : (attached (comb J (k + 1)) q).1 =
            prefixScore J (k + 1) q + ((k / 2 : ℕ) : ℝ) * (3 - q) := by
          rw [comb_succ J k hk', attached_fork_zero, hp.2.1, hg.2.2, prefixScore_succ]
          push_cast
          ring
        have hd : (k + 1) / 2 = (k - 1) / 2 + 1 := by omega
        have hs : (attached (comb J (k + 1)) q).2 =
            prefixScore J (k + 1) q + (((k + 1) / 2 : ℕ) : ℝ) * (3 - q) := by
          rw [comb_succ J k hk', attached_fork_one, hp.1, hg.1,
            prefixScore_succ, hd]
          push_cast
          ring
        have hm : ((k / 2 : ℕ) : ℝ) ≤ (((k + 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast (show k / 2 ≤ (k + 1) / 2 by omega)
        refine ⟨by simpa using hu, ?_, fun _ => hs⟩
        change max (attached (comb J (k + 1)) q).1
          (attached (comb J (k + 1)) q).2 = _
        rw [hu, hs, max_eq_right]
        nlinarith

theorem comb_rootedBest (J k : ℕ) (hk : 1 ≤ k) {q : ℝ}
    (hq : 0 ≤ q) (hqu : q ≤ 1) (hJ : 1 ≤ (2 * J + 1 : ℝ) * q) :
    rootedBest (comb J k) q =
      prefixScore J k q + ((k / 2 : ℕ) : ℝ) * (3 - q) - parityLoss k := by
  by_cases h1 : k = 1
  · subst k
    have hg := gadget_values J 1 hq hqu hJ
    change max (attached (gadget J 1) q).1 ((attached (gadget J 1) q).2 - 1) = _
    rw [hg.1, hg.2.1, max_eq_left]
    · simp [prefixScore, hingeSum, Finset.sum_range_succ, parityLoss]
      left
      ring
    · linarith [(hinge_bounds (m := 2 * 1 + 1) (by omega) hq hqu).1]
  · have hk2 : 2 ≤ k := by omega
    have hc := comb_values J k hk hq hqu hJ
    unfold rootedBest
    rw [hc.1, hc.2.2 hk2]
    by_cases he : k % 2 = 0
    · have hd : k / 2 = (k - 1) / 2 + 1 := by omega
      rw [parityLoss, if_pos he, hd]
      push_cast
      rw [max_eq_right (by nlinarith)]
    · have hd : (k - 1) / 2 = k / 2 := by omega
      rw [parityLoss, if_neg he, hd, max_eq_left (by linarith)]
      simp

/-- The support function has exactly the advertised separate hinge summands. -/
theorem support_formula (k : ℕ) (hk : 1 ≤ k) {q : ℝ}
    (hq : 0 ≤ q) (hqu : q ≤ 1) (hJ : 1 ≤ (2 * k + 3 : ℝ) * q) :
    rootedBest (skeleton k) q =
      (coeff k : ℝ) * (3 - q) - parityLoss k + hingeSum k q := by
  have hf := comb_rootedBest (k + 1) k hk hq hqu (by
    convert hJ using 1 <;> push_cast <;> ring)
  unfold skeleton
  rw [hf]
  simp only [prefixScore, coeff]
  push_cast
  ring

theorem hingeSum_linear (r : ℕ) (q : ℝ) :
    (∑ j ∈ Finset.range r, (1 - (2 * (j : ℝ) + 3) * q)) =
      (r : ℝ) - (r : ℝ) * (r + 2) * q := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- The r-th closed affine regime; endpoints deliberately include adjoining ties. -/
theorem hingeSum_regime (k r : ℕ) (hr : r ≤ k) {q : ℝ}
    (hl : lowerEnd r ≤ q) (hu : q ≤ upperEnd r) :
    hingeSum k q = (r : ℝ) - (r : ℝ) * (r + 2) * q := by
  have dr : (0 : ℝ) < 2 * r + 3 := by positivity
  have ur : (0 : ℝ) < 2 * r + 1 := by positivity
  have hlq : 1 ≤ (2 * r + 3 : ℝ) * q := by
    have := (div_le_iff₀ dr).1 hl
    nlinarith
  have huq : (2 * r + 1 : ℝ) * q ≤ 1 := by
    have := (le_div_iff₀ ur).1 hu
    nlinarith
  have hq : 0 ≤ q := by
    have : (0 : ℝ) < lowerEnd r := by unfold lowerEnd; positivity
    linarith
  have active : ∀ j ∈ Finset.range r, hinge (2 * j + 3) q = 1 - (2 * (j : ℝ) + 3) * q := by
    intro j hj
    have hjr : j < r := Finset.mem_range.1 hj
    have hjR : (j : ℝ) + 1 ≤ r := by
      exact_mod_cast (show j + 1 ≤ r by omega)
    unfold hinge
    push_cast
    exact max_eq_right (by nlinarith)
  have inactive : ∀ j ∈ Finset.range k, j ∉ Finset.range r → hinge (2 * j + 3) q = 0 := by
    intro j hj hnot
    have hjr : r ≤ j := by simpa only [Finset.mem_range, not_lt] using hnot
    have hjR : (r : ℝ) ≤ j := by exact_mod_cast hjr
    apply hinge_zero
    push_cast
    nlinarith
  have hs : (∑ j ∈ Finset.range r, hinge (2 * j + 3) q) = hingeSum k q := by
    unfold hingeSum
    exact Finset.sum_subset (Finset.range_mono hr) inactive
  rw [← hs]
  calc
    (∑ j ∈ Finset.range r, hinge (2 * j + 3) q) =
        ∑ j ∈ Finset.range r, (1 - (2 * (j : ℝ) + 3) * q) :=
      Finset.sum_congr rfl active
    _ = _ := hingeSum_linear r q

end BinaryViterbi
