import LabeledRF.Quartet

namespace LabeledRF

theorem tally_total (moves : List Move) :
    tally .contract moves + tally .expand moves + tally .flip moves = moves.length := by
  induction moves with
  | nil => rfl
  | cons move moves ih => cases move <;> simp [tally] <;> omega

theorem split_step_remove_bound {α : Type*} [DecidableEq α]
    {move : Move} {a b : Finset α} (h : SplitStep move a b) (target : Finset α) :
    (a \ target).card ≤ (b \ target).card + (if move = .contract then 1 else 0) := by
  cases h with
  | @contract s x hx =>
      have hs : a \ target ⊆ insert x (a.erase x \ target) := by
        intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at *
        by_cases he : y = x <;> aesop
      have h1 := Finset.card_le_card hs
      have h2 := Finset.card_insert_le x (a.erase x \ target)
      simp only [ite_true]
      omega
  | @expand s x hx =>
      have hs : a \ target ⊆ insert x a \ target := by
        intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_insert] at *
        aesop
      simpa using Finset.card_le_card hs
  | flip => simp

theorem split_step_add_bound {α : Type*} [DecidableEq α]
    {move : Move} {a b : Finset α} (h : SplitStep move a b) (source : Finset α) :
    (b \ source).card ≤ (a \ source).card + (if move = .expand then 1 else 0) := by
  cases h with
  | @contract s x hx =>
      have hs : a.erase x \ source ⊆ a \ source := by
        intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_erase] at *
        aesop
      simpa using Finset.card_le_card hs
  | @expand s x hx =>
      have hs : insert x a \ source ⊆ insert x (a \ source) := by
        intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_insert] at *
        aesop
      have h1 := Finset.card_le_card hs
      have h2 := Finset.card_insert_le x (a \ source)
      simp only [ite_true]
      omega
  | flip => simp

theorem split_trace_bounds {α : Type*} [DecidableEq α]
    {a b : Finset α} {moves : List Move} (h : SplitTrace a b moves)
    (reference : Finset α) :
    (a \ reference).card ≤ (b \ reference).card + tally .contract moves ∧
    (b \ reference).card ≤ (a \ reference).card + tally .expand moves := by
  induction h with
  | nil a => simp [tally]
  | @cons move a x b moves step tail ih =>
      have h1 := split_step_remove_bound step reference
      have h2 := split_step_add_bound step reference
      simp only [tally]
      omega

theorem mandatory_splits {α : Type*} [DecidableEq α]
    {a b : Finset α} {moves : List Move} (h : SplitTrace a b moves) :
    (a \ b).card ≤ tally .contract moves ∧
    (b \ a).card ≤ tally .expand moves := by
  have h1 := (split_trace_bounds h b).1
  have h2 := (split_trace_bounds h a).2
  simpa using And.intro h1 h2

/-- A general finite certificate: RF split disagreement plus the color-run
barrier of any discordant quartet is a lower bound on every edit trace. -/
theorem elrf_certificate {α : Type*} [DecidableEq α]
    {oldSplits newSplits : Finset α} {a b : Core} {moves : List Move}
    (hs : SplitTrace oldSplits newSplits moves) (hc : Trace a b moves)
    (different : a.shape ≠ b.shape) :
    (oldSplits \ newSplits).card + (newSplits \ oldSplits).card +
      barrierCost a b ≤ moves.length := by
  rcases mandatory_splits hs with ⟨h1, h2⟩
  have h3 := quartet_flip_lower_bound hc different
  have h4 := tally_total moves
  omega

theorem color_trace_bound {a b : Nat} {moves : List Move}
    (h : ColorTrace a b moves) :
    b ≤ a + tally .expand moves + tally .flip moves := by
  induction h with
  | nil a => simp [tally]
  | @cons move a x b moves step tail ih =>
      cases step <;> simp only [tally] <;> simp at * <;> omega

/-- Expansions may introduce a new color. This proof explicitly charges them;
it does not falsely claim that a flip is unavoidable on every LRF path. -/
theorem lrf_certificate {α : Type*} [DecidableEq α]
    {oldSplits newSplits : Finset α} {initialOnes finalOnes : Nat}
    {moves : List Move} (hs : SplitTrace oldSplits newSplits moves)
    (hc : ColorTrace initialOnes finalOnes moves) :
    (oldSplits \ newSplits).card + finalOnes ≤ moves.length + initialOnes := by
  have h1 := (mandatory_splits hs).1
  have h2 := color_trace_bound hc
  have h3 := tally_total moves
  omega

theorem lrf_extremal_arithmetic (m length : Nat) (hm : 1 ≤ m)
    (h : (m - 1) + m ≤ length) : 2 * m - 1 ≤ length := by omega

theorem elrf_diameter_arithmetic (n : Nat) (hn : 3 ≤ n) :
    3 * (n - 2) - 2 = 3 * n - 8 := by omega

theorem lrf_diameter_arithmetic (n : Nat) (hn : 3 ≤ n) :
    2 * (n - 2) - 1 = 2 * n - 5 := by omega

/-- A common star color eliminates the odd/even case split in the published
upper bound: choose the majority color over both endpoint trees together. -/
theorem common_star_upper (m i j zero one : Nat)
    (hm : 1 ≤ m) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hib : i ≤ m) (hjb : j ≤ m) (hcounts : zero + one = i + j) :
    (i - 1) + (j - 1) + min zero one ≤ 3 * m - 2 := by
  have hmin0 := min_le_left zero one
  have hmin1 := min_le_right zero one
  omega

end LabeledRF
