import PIPLength.Matching

namespace PIPLength

noncomputable section

theorem GridPath.matching (p : GridPath) : IsRectMatching p.rows p.cols p.pairs := by
  classical
  induction p with
  | nil => simp [IsRectMatching, GridPath.rows, GridPath.cols, GridPath.pairs]
  | pair p ih =>
    simp only [GridPath.rows, GridPath.cols, GridPath.pairs]
    constructor
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp
      · have hb := ih.1 a ha
        exact ⟨by omega, by omega⟩
    · intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · simp
        · have hb' := ih.1 b hb
          simp only [Prod.fst, Prod.snd]
          omega
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · have ha' := ih.1 a ha
          simp only [Prod.fst, Prod.snd]
          exact ⟨fun _ => ha'.2, fun _ => ha'.1⟩
        · exact ih.2 a ha b hb
  | left p ih =>
    simp only [GridPath.rows, GridPath.cols, GridPath.pairs]
    refine ⟨?_, ih.2⟩
    intro a ha
    have hb := ih.1 a ha
    exact ⟨by omega, hb.2⟩
  | right p ih =>
    simp only [GridPath.rows, GridPath.cols, GridPath.pairs]
    refine ⟨?_, ih.2⟩
    intro a ha
    have hb := ih.1 a ha
    exact ⟨hb.1, by omega⟩

theorem GridPath.fresh (p : GridPath) : (p.rows, p.cols) ∉ p.pairs := by
  intro h
  have hb := (GridPath.matching p).1 (p.rows, p.cols) h
  exact (lt_irrefl _) hb.1

theorem GridPath.columns_add_pairs (p : GridPath) :
    p.columns + p.pairs.card = p.rows + p.cols := by
  induction p with
  | nil => simp [GridPath.columns, GridPath.pairs, GridPath.rows, GridPath.cols]
  | pair p ih =>
    have hn := GridPath.fresh p
    simp only [GridPath.columns, GridPath.pairs, GridPath.rows, GridPath.cols]
    simp only [Finset.card_insert_of_notMem hn]
    omega
  | left p ih =>
    simp only [GridPath.columns, GridPath.pairs, GridPath.rows, GridPath.cols]
    omega
  | right p ih =>
    simp only [GridPath.columns, GridPath.pairs, GridPath.rows, GridPath.cols]
    omega

theorem GridPath.twice_pairs_le (p : GridPath) :
    2 * p.pairs.card ≤ p.rows + p.cols := by
  induction p with
  | nil => simp [GridPath.pairs, GridPath.rows, GridPath.cols]
  | pair p ih =>
    have hn := GridPath.fresh p
    simp only [GridPath.pairs, GridPath.rows, GridPath.cols]
    simp only [Finset.card_insert_of_notMem hn]
    omega
  | left p ih =>
    simp only [GridPath.pairs, GridPath.rows, GridPath.cols]
    omega
  | right p ih =>
    simp only [GridPath.pairs, GridPath.rows, GridPath.cols]
    omega

theorem GridPath.raw_factorization (p : GridPath) (N : ℕ) (g R : ℝ) :
    p.raw N g R = g ^ (p.rows + p.cols - 2 * p.pairs.card) *
      ∏ a ∈ p.pairs, pairWeight g R N a.1 a.2 := by
  classical
  induction p with
  | nil => simp [GridPath.raw, GridPath.pairs, GridPath.rows, GridPath.cols]
  | pair p ih =>
    have hn := GridPath.fresh p
    have he : p.rows + 1 + (p.cols + 1) - 2 * (p.pairs.card + 1) =
        p.rows + p.cols - 2 * p.pairs.card := by omega
    simp only [GridPath.raw, GridPath.pairs, GridPath.rows, GridPath.cols,
      Finset.card_insert_of_notMem hn, Finset.prod_insert hn, he, ih]
    ring
  | left p ih =>
    have hp := GridPath.twice_pairs_le p
    have he : p.rows + 1 + p.cols - 2 * p.pairs.card =
        (p.rows + p.cols - 2 * p.pairs.card) + 1 := by omega
    simp only [GridPath.raw, GridPath.pairs, GridPath.rows, GridPath.cols, he, ih,
      pow_succ]
    ring
  | right p ih =>
    have hp := GridPath.twice_pairs_le p
    have he : p.rows + (p.cols + 1) - 2 * p.pairs.card =
        (p.rows + p.cols - 2 * p.pairs.card) + 1 := by omega
    simp only [GridPath.raw, GridPath.pairs, GridPath.rows, GridPath.cols, he, ih,
      pow_succ]
    ring

theorem GridPath.square_matching {n : ℕ} (p : GridPath) (hx : p.rows = n)
    (hy : p.cols = n) : IsMatching n p.pairs := by
  simpa [IsMatching, hx, hy] using GridPath.matching p

theorem GridPath.square_score {n : ℕ} (p : GridPath) (hx : p.rows = n)
    (hy : p.cols = n) (g R : ℝ) : p.score n g R = matchingScore n g R p.pairs := by
  have hc := matching_card_le (p.square_matching hx hy)
  have hc' := p.columns_add_pairs
  have he : p.rows + p.cols - 2 * p.pairs.card = 2 * (n - p.pairs.card) := by omega
  have hk : p.columns = 2 * n - p.pairs.card := by omega
  simp only [GridPath.score, matchingScore, p.raw_factorization, he, hk]

theorem GridPath.lefts_data (p : GridPath) (r : ℕ) :
    (p.lefts r).rows = p.rows + r ∧ (p.lefts r).cols = p.cols ∧
      (p.lefts r).pairs = p.pairs := by
  induction r with
  | zero => simp [GridPath.lefts]
  | succ r ih =>
    simp only [GridPath.lefts, GridPath.rows, GridPath.cols, GridPath.pairs]
    rcases ih with ⟨hx, hy, hs⟩
    simp [hx, hy, hs, Nat.add_assoc]

theorem GridPath.rights_data (p : GridPath) (r : ℕ) :
    (p.rights r).rows = p.rows ∧ (p.rights r).cols = p.cols + r ∧
      (p.rights r).pairs = p.pairs := by
  induction r with
  | zero => simp [GridPath.rights]
  | succ r ih =>
    simp only [GridPath.rights, GridPath.rows, GridPath.cols, GridPath.pairs]
    rcases ih with ⟨hx, hy, hs⟩
    simp [hx, hy, hs, Nat.add_assoc]

theorem diagonalPath_data (p : ℕ) :
    (diagonalPath p).rows = p ∧ (diagonalPath p).cols = p ∧
      (diagonalPath p).pairs = diagonal p := by
  induction p with
  | zero => simp [diagonalPath, diagonal, GridPath.rows, GridPath.cols, GridPath.pairs]
  | succ p ih =>
    rcases ih with ⟨hx, hy, hs⟩
    simp [diagonalPath, GridPath.rows, GridPath.cols, GridPath.pairs,
      hx, hy, hs, diagonal, Finset.range_add_one, Finset.image_insert]

theorem completionPath_data (p r : ℕ) :
    (completionPath p r).rows = p + r ∧ (completionPath p r).cols = p + r ∧
      (completionPath p r).pairs = diagonal p := by
  rcases diagonalPath_data p with ⟨hx, hy, hs⟩
  rcases (diagonalPath p).lefts_data r with ⟨hx', hy', hs'⟩
  rcases ((diagonalPath p).lefts r).rights_data r with ⟨hx'', hy'', hs''⟩
  simp only [completionPath]
  exact ⟨by omega, by omega, by rw [hs'', hs', hs]⟩

theorem endpointPath_data (r : ℕ) :
    (endpointPath r).rows = r + 1 ∧ (endpointPath r).cols = r + 1 ∧
      (endpointPath r).pairs = {(0, r)} := by
  rcases GridPath.rights_data GridPath.nil r with ⟨hx, hy, hs⟩
  rcases GridPath.lefts_data (GridPath.pair (GridPath.nil.rights r)) r with
    ⟨hx', hy', hs'⟩
  simp only [GridPath.rows, GridPath.cols, GridPath.pairs] at hx hy hs
  simp only [endpointPath]
  constructor
  · simpa [GridPath.rows, hx, Nat.add_comm] using hx'
  constructor
  · simpa [GridPath.cols, hy] using hy'
  · simpa [GridPath.pairs, hx, hy, hs] using hs'

theorem path_profile_attained {n p : ℕ} {R : ℝ} (hn : 1 ≤ n) (hp : p ≤ n)
    (hR : 1 ≤ R) :
    ∃ a : GridPath, a.rows = n ∧ a.cols = n ∧ a.pairs.card = p ∧
      normalizedScore n R a.pairs =
        (if p = 1 then R else 1) / ((2 * n - p).factorial : ℝ) := by
  by_cases hp1 : p = 1
  · subst p
    rcases endpointPath_data (n - 1) with ⟨hx, hy, hs⟩
    have hxn : (endpointPath (n - 1)).rows = n := by omega
    have hyn : (endpointPath (n - 1)).cols = n := by omega
    refine ⟨endpointPath (n - 1), hxn, hyn, by simp [hs], ?_⟩
    have he : (endpointPath (n - 1)).pairs = {endpoint n} := by simpa [endpoint] using hs
    simp [he, normalizedScore, identities_classification hn (endpoint_valid n hn)]
  · rcases completionPath_data p (n - p) with ⟨hx, hy, hs⟩
    have hxn : (completionPath p (n - p)).rows = n := by omega
    have hyn : (completionPath p (n - p)).cols = n := by omega
    refine ⟨completionPath p (n - p), hxn, hyn, by simp [hs, diagonal_card], ?_⟩
    have hz := identities_zero_of_card_ne_one hn (diagonal_valid n p hp)
      (by simpa [diagonal_card] using hp1)
    simp [hs, normalizedScore, hz, diagonal_card, hp1]

theorem exact_grid_path_profile {n k : ℕ} {R g : ℝ} (hn : 1 ≤ n)
    (hk₁ : n ≤ k) (hk₂ : k ≤ 2 * n) (hR : 1 ≤ R) (hg : 0 ≤ g) :
    IsGreatest {v : ℝ | ∃ a : GridPath, a.rows = n ∧ a.cols = n ∧
      a.columns = k ∧ a.score n g R = v}
      (g ^ (2 * n) * lengthProfile n R k) := by
  have hp : 2 * n - k ≤ n := by omega
  have hkp : 2 * n - (2 * n - k) = k := by omega
  have hone : 2 * n - k = 1 ↔ k = 2 * n - 1 := by omega
  constructor
  · rcases path_profile_attained hn hp hR with ⟨a, hx, hy, hc, hv⟩
    have hcols := a.columns_add_pairs
    refine ⟨a, hx, hy, by omega, ?_⟩
    rw [a.square_score hx hy, matching_score_factorization (a.square_matching hx hy), hv]
    simp [lengthProfile, hkp, hone]
  · intro v hv
    rcases hv with ⟨a, hx, hy, hk, rfl⟩
    have hs := a.square_matching hx hy
    have ha : normalizedScore n R a.pairs ≤ lengthProfile n R k := by
      apply (exact_length_profile hn hk₁ hk₂ hR).2
      refine ⟨a.pairs, hs, ?_, rfl⟩
      have hc := matching_card_le hs
      have hcols := a.columns_add_pairs
      omega
    rw [a.square_score hx hy, matching_score_factorization hs]
    exact mul_le_mul_of_nonneg_left ha (pow_nonneg hg _)

end
end PIPLength
