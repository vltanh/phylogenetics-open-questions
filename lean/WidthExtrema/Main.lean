module
public import WidthExtrema.Defs

public noncomputable section
namespace WidthExtrema

theorem graft_code (c : List Tree) : (Tree.node c).code = graftCode c := by
  sorry

theorem decode_profile (t : Tree) : decodeGain t.code = t.gain := by
  sorry

theorem finite_recursion (c : List Tree) :
    ((Tree.node c).gain, (Tree.node c).code) = (decodeGain (graftCode c), graftCode c) := by
  rw [← graft_code, decode_profile]

theorem ceiling_sum (a : ℕ) (ha : 1 ≤ a) :
    ancestors a (depthNeeded a) = depthNeeded a+a-1-popcount (a-1) := by
  sorry

theorem threshold_iff (n s : ℕ) (hs : 1 ≤ s) :
    (∃ t : Tree, t.Binary ∧ t.leaves = n ∧ 2*s ≤ t.gain) ↔ threshold s ≤ n := by
  sorry

theorem attained_binary_max (n : ℕ) (hn : 2 ≤ n) :
    (∃ t : Tree, t.Binary ∧ t.leaves = n ∧ t.gain = binaryMax n) ∧
      ∀ t : Tree, t.Binary → t.leaves = n → t.gain ≤ binaryMax n := by
  sorry

/-- In a plane representative the first d levels form the arbitrary prefix.
    The fork counts specify precisely which prefixes the construction permits;
    there are no conditions on the shapes below depth d+2. -/
theorem maximizing_prefix (t : Tree) (hbin : t.Binary) (hn : 4 ≤ t.leaves) :
    t.gain = binaryMax t.leaves ↔
      ∃ a d : ℕ, largestS t.leaves ≤ a ∧ depthNeeded a ≤ d ∧
        1+2*a+largestS t.leaves+ancestors a d ≤ t.leaves ∧
        t.forks d = a ∧ t.forks (d+1) = a+largestS t.leaves := by
  sorry

theorem minimum_one (n : ℕ) (hn : 2 ≤ n) :
    (∃ t : Tree, t.Valid ∧ t.leaves = n ∧ t.gain = 1) ∧
      ∀ t : Tree, t.Valid → t.leaves = n → 1 ≤ t.gain := by
  sorry

theorem profile_burnside {h : ℕ} (w : W h) (n : ℕ) (hw : profileOK n w) :
    (orbitCount n w : ℚ) = cycleSum n w := by
  sorry

theorem arbitrary_minimizer_count (n : ℕ) (hn : 2 ≤ n) :
    countByProfiles n (fun _ w => (orbitCount n w : ℚ)) =
      countByProfiles n (fun _ w => cycleSum n w) := by
  sorry

end WidthExtrema
