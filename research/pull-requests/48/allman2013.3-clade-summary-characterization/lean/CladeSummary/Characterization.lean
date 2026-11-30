import CladeSummary.Witness

namespace CladeSummary

noncomputable section

theorem mean_add (μ : Law) (f g : Tree → ℝ) :
    mean μ (fun T => f T + g T) = mean μ f + mean μ g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_mul (μ : Law) (c : ℝ) (f : Tree → ℝ) :
    mean μ (fun T => c * f T) = c * mean μ f := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem mean_const (μ : Law) (hμ : IsLaw μ) (c : ℝ) :
    mean μ (fun _ => c) = c := by
  unfold mean
  rw [← Finset.sum_mul, hμ.2, one_mul]

theorem mean_finset_sum (μ : Law) {ι : Type*} (s : Finset ι)
    (f : ι → Tree → ℝ) :
    mean μ (fun T => ∑ d ∈ s, f d T) = ∑ d ∈ s, mean μ (f d) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem sharedSummary_eq (n : ℕ) (μ : Law) (hμ : Complete n μ) (i j : ℕ) :
    sharedSummary n μ i j = mean μ (fun T => T.cladeSum (shares i j)) := by
  classical
  unfold sharedSummary cladeProbability mean
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [cladeSum_eq_sum (μ.tree k) (hμ k).1 (Finset.range n)
    (by rw [(hμ k).2]) (shares i j)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  ring

theorem complete_depth_bound (n : ℕ) (μ : Law) (hμ : Complete n μ)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) (k : Fin μ.size) :
    (μ.tree k).mrcaDepth i j + 2 ≤ n := by
  have hi' : i ∈ (μ.tree k).leaves := by rw [(hμ k).2]; exact Finset.mem_range.mpr hi
  have hj' : j ∈ (μ.tree k).leaves := by rw [(hμ k).2]; exact Finset.mem_range.mpr hj
  have h := mrca_depth_bound (μ.tree k) i j hij hi' hj'
  rwa [Tree.leafCount_eq_card _ (hμ k).1, (hμ k).2, Finset.card_range] at h

/-- The exact bridge from marginal clades to literal MRCA depth. -/
theorem expected_depth (n : ℕ) (μ : Law) (hμ : IsLaw μ) (hc : Complete n μ)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    depthMean μ i j (fun k => (k : ℝ)) = sharedSummary n μ i j - 1 := by
  have h : sharedSummary n μ i j = depthMean μ i j (fun k => (k : ℝ)) + 1 := by
    calc
      sharedSummary n μ i j = mean μ (fun T => T.cladeSum (shares i j)) :=
        sharedSummary_eq n μ hc i j
      _ = mean μ (fun T => (T.mrcaDepth i j : ℝ) + 1) := by
        unfold mean
        apply Finset.sum_congr rfl
        intro k _
        rw [mrca_depth_clades (μ.tree k) (hc k).1 i j hij
          (by rw [(hc k).2]; exact Finset.mem_range.mpr hi)
          (by rw [(hc k).2]; exact Finset.mem_range.mpr hj)]
      _ = depthMean μ i j (fun k => (k : ℝ)) + 1 := by
        rw [mean_add, mean_const μ hμ]
        rfl
  linarith

/-- Affine depth numberings use exactly the standard STAR clade formula. -/
theorem affine_distance_formula (n : ℕ) (a : ℕ → ℝ) (A B : ℝ)
    (ha : ∀ k : ℕ, k + 2 ≤ n → a k = A + B * k)
    (μ : Law) (hμ : IsLaw μ) (hc : Complete n μ)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    starDistance a μ i j = 2 * (A + B * (sharedSummary n μ i j - 1)) := by
  have h : depthMean μ i j a = A + B * depthMean μ i j (fun k => (k : ℝ)) := by
    calc
      depthMean μ i j a = mean μ (fun T => A + B * (T.mrcaDepth i j : ℝ)) := by
        unfold depthMean mean
        apply Finset.sum_congr rfl
        intro k _
        rw [ha _ (complete_depth_bound n μ hc i j hi hj hij k)]
      _ = A + B * depthMean μ i j (fun k => (k : ℝ)) := by
        rw [mean_add, mean_const μ hμ, mean_mul]
        rfl
  rw [starDistance, h, expected_depth n μ hμ hc i j hi hj hij]

theorem affine_clade_determined (n : ℕ) (a : ℕ → ℝ) (ha : AffineOn n a) :
    CladeDetermined n a := by
  rcases ha with ⟨A, B, ha⟩
  intro μ ν hμ hν hcμ hcν hp i j hi hj hij
  rw [affine_distance_formula n a A B ha μ hμ hcμ i j hi hj hij,
    affine_distance_formula n a A B ha ν hν hcν i j hi hj hij]
  have hs : sharedSummary n μ i j = sharedSummary n ν i j := by
    unfold sharedSummary
    simp_rw [hp]
  rw [hs]

theorem determined_zero_curvature (n : ℕ) (a : ℕ → ℝ)
    (h : CladeDetermined n a) (d : ℕ) (hd : d + 4 ≤ n) : curvature a d = 0 := by
  let r := n - (d + 4)
  have hn : d + r + 4 = n := by dsimp [r]; omega
  have hcp : Complete n (positiveLaw d r) := by rw [← hn]; exact positive_complete d r
  have hcn : Complete n (negativeLaw d r) := by rw [← hn]; exact negative_complete d r
  have he := h (positiveLaw d r) (negativeLaw d r)
    (uniformThree_law _) (uniformThree_law _) hcp hcn
    (witness_same_clades d r) 0 1 (by omega) (by omega) (by decide)
  have hg := witness_star_gap a d r
  rw [he, sub_self] at hg
  linarith

theorem zero_curvature_affine (n : ℕ) (a : ℕ → ℝ)
    (h : ∀ d : ℕ, d + 4 ≤ n → curvature a d = 0) : AffineOn n a := by
  refine ⟨a 0, a 1 - a 0, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      cases k with
      | zero => simp
      | succ k =>
          cases k with
          | zero => simp <;> ring
          | succ d =>
              have h0 := ih d (by omega) (by omega)
              have h1 := ih (d + 1) (by omega) (by omega)
              have h2 := h d (by omega)
              simp only [curvature] at h2
              simp only [Nat.succ_eq_add_one] at *
              push_cast at *
              nlinarith

/-- Exact characterization, with necessity witnessed by three loci on each side.
For fewer than four taxa the affine condition is automatic. -/
theorem clade_characterization (n : ℕ) (a : ℕ → ℝ) :
    CladeDetermined n a ↔ AffineOn n a := by
  constructor
  · intro h
    exact zero_curvature_affine n a (determined_zero_curvature n a h)
  · exact affine_clade_determined n a

/-- No nonlinear algorithm of the marginal vector can evade the obstruction. -/
theorem nonlinear_witness (n : ℕ) (a : ℕ → ℝ) (d : ℕ)
    (hd : d + 4 ≤ n) (ha : curvature a d ≠ 0) :
    ∃ μ ν : Law, IsLaw μ ∧ IsLaw ν ∧ Complete n μ ∧ Complete n ν ∧
      (∀ C, cladeProbability μ C = cladeProbability ν C) ∧
      starDistance a μ 0 1 ≠ starDistance a ν 0 1 := by
  let r := n - (d + 4)
  have hn : d + r + 4 = n := by dsimp [r]; omega
  refine ⟨positiveLaw d r, negativeLaw d r, uniformThree_law _, uniformThree_law _,
    ?_, ?_, witness_same_clades d r, ?_⟩
  · rw [← hn]; exact positive_complete d r
  · rw [← hn]; exact negative_complete d r
  · intro he
    have hg := witness_star_gap a d r
    rw [he, sub_self] at hg
    apply ha
    linarith

end

end CladeSummary
