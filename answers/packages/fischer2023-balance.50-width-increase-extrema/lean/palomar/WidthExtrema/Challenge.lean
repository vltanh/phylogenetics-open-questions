module

public import WidthExtrema.Defs

public noncomputable section
namespace WidthExtremaChallenge
open WidthExtrema
open scoped BigOperators

theorem levelNodes_node_succ (c : List WidthExtrema.Tree) (d : ℕ) :
    (WidthExtrema.Tree.node c).levelNodes (d+1) = c.flatMap (fun t => t.levelNodes d) := by
  sorry

theorem width_node_succ (c : List WidthExtrema.Tree) (d : ℕ) :
    (WidthExtrema.Tree.node c).width (d+1) = (c.map (fun t => t.width d)).sum := by
  sorry

theorem levelNodes_sizeOf {t u : WidthExtrema.Tree} {d : ℕ} (h : u ∈ t.levelNodes d) :
    sizeOf u + d ≤ sizeOf t := by
  sorry

theorem width_eq_zero_of_sizeOf_lt (t : WidthExtrema.Tree) (d : ℕ) (hd : sizeOf t < d) : t.width d = 0 := by
  sorry

theorem code_ne_zero (t : WidthExtrema.Tree) : t.code ≠ 0 := by
  sorry

theorem code_exponent (t : WidthExtrema.Tree) (d : ℕ) :
    t.code.factorization (prime d) = t.width d := by
  sorry

theorem width_eq_zero_of_code_le (t : WidthExtrema.Tree) (d : ℕ) (hd : t.code ≤ d) : t.width d = 0 := by
  sorry

theorem decode_profile (t : WidthExtrema.Tree) : decodeGain t.code = t.gain := by
  sorry

theorem shift_exponent_zero (x : ℕ) : (shiftCode x).factorization (prime 0) = 0 := by
  sorry

theorem shift_exponent_succ (t : WidthExtrema.Tree) (d : ℕ) :
    (shiftCode t.code).factorization (prime (d+1)) = t.width d := by
  sorry

theorem graft_code (c : List WidthExtrema.Tree) : (WidthExtrema.Tree.node c).code = graftCode c := by
  sorry

theorem finite_recursion (c : List WidthExtrema.Tree) :
    ((WidthExtrema.Tree.node c).gain, (WidthExtrema.Tree.node c).code) = (decodeGain (graftCode c), graftCode c) := by
  sorry

theorem binary_width_succ (t : WidthExtrema.Tree) (ht : t.Binary) (d : ℕ) :
    t.width (d+1) = 2 * t.forks d := by
  sorry

theorem binary_signed_jump (t : WidthExtrema.Tree) (ht : t.Binary) (d : ℕ) :
    (t.width (d+2) : ℤ) - t.width (d+1) = 2 * ((t.forks (d+1) : ℤ) - t.forks d) := by
  sorry

theorem forks_le_width (t : WidthExtrema.Tree) (d : ℕ) : t.forks d ≤ t.width d := by
  sorry

theorem binary_forks_succ_le (t : WidthExtrema.Tree) (ht : t.Binary) (d : ℕ) :
    t.forks (d+1) ≤ 2*t.forks d := by
  sorry

theorem binary_forks_le_ancestors (t : WidthExtrema.Tree) (ht : t.Binary) (d j : ℕ) :
    t.forks (d+j) ≤ 2^j * t.forks d := by
  sorry

theorem binary_leaves_eq_forks (t : WidthExtrema.Tree) (ht : t.Binary) :
    t.leaves = 1 + ∑ d ∈ Finset.range (sizeOf t+1), t.forks d := by
  sorry

theorem ceiling_sum (a : ℕ) (ha : 1 ≤ a) :
    ancestors a (depthNeeded a) = depthNeeded a+a-1-popcount (a-1) := by
  sorry

theorem threshold_eq_ancestors (s : ℕ) (hs : 1 ≤ s) :
    threshold s = 1 + 3*s + ancestors s (depthNeeded s) := by
  sorry

theorem ancestors_mono (a b d e : ℕ) (hab : a ≤ b) (hde : d ≤ e) :
    ancestors a d ≤ ancestors b e := by
  sorry

theorem binary_ancestors_le_forks (t : WidthExtrema.Tree) (ht : t.Binary) (d : ℕ) :
    ancestors (t.forks d) d ≤ ∑ i ∈ Finset.range d, t.forks i := by
  sorry

theorem threshold_le_of_gain (t : WidthExtrema.Tree) (ht : t.Binary) (s : ℕ) (hs : 1 ≤ s)
    (hg : 2*s ≤ t.gain) : threshold s ≤ t.leaves := by
  sorry

theorem caterpillar_binary (n : ℕ) : (caterpillar n).Binary := by
  sorry

theorem caterpillar_width (n d : ℕ) :
    (caterpillar n).width d = if d = 0 then 1 else if d ≤ n then 2 else 0 := by
  sorry

theorem caterpillar_leaves (n : ℕ) : (caterpillar n).leaves = n+1 := by
  sorry

theorem caterpillar_gain (n : ℕ) (hn : 1 ≤ n) : (caterpillar n).gain = 1 := by
  sorry

theorem valid_gain_ge_one (t : WidthExtrema.Tree) (ht : t.Valid) (hn : 2 ≤ t.leaves) :
    1 ≤ t.gain := by
  sorry

theorem minimum_one (n : ℕ) (hn : 2 ≤ n) :
    (∃ t : WidthExtrema.Tree, t.Valid ∧ t.leaves = n ∧ t.gain = 1) ∧
      ∀ t : WidthExtrema.Tree, t.Valid → t.leaves = n → 1 ≤ t.gain := by
  sorry

theorem children_relabelled {h : ℕ} {w : W h} (f : Maps w) (p : Relabellings w) (i : Fin h)
    (x : Fin (w i.castSucc)) :
    childrenAt (relabelMaps f p) i (p i.castSucc x) = childrenAt f i x := by
  sorry

theorem mapLeaves_relabelled {h : ℕ} {w : W h} (f : Maps w) (p : Relabellings w) :
    mapLeaves (relabelMaps f p) = mapLeaves f := by
  sorry

theorem eligible_relabelled {h : ℕ} {w : W h} (n : ℕ) (f : Maps w) (p : Relabellings w) :
    eligible n (relabelMaps f p) ↔ eligible n f := by
  sorry

theorem eligible_on_orbit {h : ℕ} {w : W h} (n : ℕ) {f g : Maps w} (hg : g ∈ orbit f) :
    eligible n g ↔ eligible n f := by
  sorry

end WidthExtremaChallenge
