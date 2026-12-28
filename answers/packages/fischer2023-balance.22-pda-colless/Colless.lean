import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-! Exact first moment of the Colless index on uniform plane full binary trees.
Indices count internal vertices, so a tree at index N has N+1 leaves. -/
namespace Colless

open Finset
open PowerSeries

def K (i : ℕ) : ℚ := catalan i
def B (i : ℕ) : ℚ := i.centralBinom
def D (i : ℕ) : ℚ := B (i / 2) * B ((i+1) / 2)

private theorem b_eq (i : ℕ) : B i = (i+1 : ℚ) * K i := by
  unfold B K
  exact_mod_cast (succ_mul_catalan_eq_centralBinom i).symm

private theorem b_succ (i : ℕ) : B (i+1) = 2*(2*i+1 : ℚ)*K i := by
  have h : (i+1 : ℚ)*B (i+1) = 2*(2*i+1 : ℚ)*B i := by
    unfold B
    exact_mod_cast Nat.succ_mul_centralBinom_succ i
  rw [b_eq i] at h
  apply mul_left_cancel₀ (a := (i+1 : ℚ)) (by positivity)
  linear_combination h

private theorem edge (a b : ℕ) :
    B a * B (b+1) - B (a+1) * B b = 2*((b : ℚ)-a)*K a*K b := by
  rw [b_succ a, b_succ b, b_eq a, b_eq b]
  ring

def toll (a b : ℕ) : ℚ := |(b : ℚ)-a| * K a * K b

private theorem toll_swap (a b : ℕ) : toll a b = toll b a := by
  unfold toll
  rw [abs_sub_comm]
  ring

private def row (a k : ℕ) : ℚ :=
  ∑ i ∈ range (k+1), toll (a+i) (a+(k-i))

private theorem peel (a k : ℕ) :
    row a (k+2) = 2*toll a (a+k+2) + row (a+1) k := by
  unfold row
  rw [sum_range_succ, sum_range_succ']
  simp only [Nat.sub_self, add_zero, Nat.sub_zero]
  rw [toll_swap (a+(k+2)) a]
  have h : (∑ i ∈ range (k+1), toll (a+(i+1)) (a+(k+2-(i+1)))) =
      ∑ i ∈ range (k+1), toll (a+1+i) (a+1+(k-i)) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    congr 1 <;> omega
  rw [h, show a+(k+2) = a+k+2 by omega]
  ring

private theorem two_toll (a k : ℕ) :
    2*toll a (a+k) = B a * B (a+k+1) - B (a+1)*B (a+k) := by
  rw [edge, toll, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (show a ≤ a+k by omega)))]
  ring

/-- The absolute-value root split sum telescopes to its two endpoints. -/
theorem row_formula (a k : ℕ) :
    row a k = B a * B (a+k+1) - D (2*a+k+1) := by
  induction k using Nat.twoStepInduction generalizing a with
  | zero =>
    simp [row, toll, D, show (2*a+1)/2 = a by omega,
      show (2*a+1+1)/2 = a+1 by omega]
  | one =>
    have h : row a 1 = 2*toll a (a+1) := by
      simp [row, sum_range_succ, toll_swap (a+1) a, two_mul]
    rw [h, two_toll, D]
    rw [show (2*a+1+1)/2 = a+1 by omega, show (2*a+1+1+1)/2 = a+1 by omega]
  | more k ih _ =>
    rw [peel, ih (a+1)]
    rw [show a+k+2 = a+(k+2) by omega, two_toll]
    rw [show (a+1)+k+1 = a+(k+2) by omega,
        show 2*(a+1)+k+1 = 2*a+(k+2)+1 by omega]
    ring

theorem root_formula (n : ℕ) :
    (∑ p ∈ antidiagonal n, toll p.1 p.2) = B (n+1) - D (n+1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => toll a b)]
  simpa [row, B, Nat.centralBinom_zero] using row_formula 0 n

private abbrev trees := Tree.treesOfNumNodesEq

/-- Sum a statistic over every plane tree of the specified size. -/
def total (f : Tree Unit → ℚ) (n : ℕ) : ℚ := ∑ t ∈ trees n, f t

private def pairs (a b : ℕ) (f : Tree Unit → Tree Unit → ℚ) : ℚ :=
  ∑ l ∈ trees a, ∑ r ∈ trees b, f l r

private theorem split_total (f : Tree Unit → ℚ) (n : ℕ) :
    total f (n+1) = ∑ p ∈ antidiagonal n, pairs p.1 p.2 (fun l r => f (.node () l r)) := by
  unfold total trees
  rw [Tree.treesOfNumNodesEq_succ, sum_biUnion]
  · apply sum_congr rfl
    intro p _
    rw [Tree.pairwiseNode, sum_map, sum_product]
    rfl
  · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, disjoint_left]
    aesop

private theorem pairs_const (a b : ℕ) (f : ℕ → ℕ → ℚ) :
    pairs a b (fun l r => f l.numNodes r.numNodes) = f a b*K a*K b := by
  unfold pairs
  trans ∑ _l ∈ trees a, ∑ _r ∈ trees b, f a b
  · refine sum_congr rfl fun l hl => sum_congr rfl fun r hr => ?_
    change f l.numNodes r.numNodes = f a b
    rw [Tree.mem_treesOfNumNodesEq.mp hl, Tree.mem_treesOfNumNodesEq.mp hr]
  · simp [trees, Tree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul, K]
    ring

private theorem pairs_add (a b : ℕ) (f g : Tree Unit → Tree Unit → ℚ) :
    pairs a b (fun l r => f l r + g l r) = pairs a b f + pairs a b g := by
  simp [pairs, sum_add_distrib]

private theorem pairs_children (a b : ℕ) (f : Tree Unit → ℚ) :
    pairs a b (fun l r => f l + f r) = total f a*K b + K a*total f b := by
  simp [pairs, total, sum_add_distrib, trees, Tree.treesOfNumNodesEq_card_eq_catalan,
    nsmul_eq_mul, K, ← mul_sum, ← sum_mul, mul_comm (↑(catalan b) : ℚ)]

private abbrev seq := @PowerSeries.mk ℚ
local notation "Z" => (PowerSeries.X : PowerSeries ℚ)

private theorem cats (n : ℕ) : K (n+1) = ∑ p ∈ antidiagonal n, K p.1*K p.2 := by
  unfold K
  rw [catalan_succ']
  push_cast
  rfl

private theorem catalan_series : seq K = 1 + Z*(seq K*seq K) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [K]
  | succ n =>
    simp only [coeff_mk, map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add, coeff_succ_X_mul]
    simpa only [coeff_mul, coeff_mk] using cats n

private theorem context_series : (1-(Z*seq K+Z*seq K))*seq B = 1 := by
  suffices h : seq B = 1 + Z*(seq B*seq K + seq K*seq B) by
    linear_combination h
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [B]
  | succ n =>
    simp only [coeff_mk, map_add, coeff_one, Nat.succ_ne_zero, if_false,
      zero_add, coeff_succ_X_mul]
    simp only [coeff_mul, coeff_mk, ← sum_add_distrib]
    rw [b_eq, cats, mul_sum]
    apply sum_congr rfl
    intro p hp
    have e := mem_antidiagonal.mp hp
    rw [b_eq, b_eq, ← e]
    push_cast
    ring

private theorem binom_square : seq B * seq B = seq (fun n => (4 : ℚ)^n) := by
  let u := (1-(Z*seq K + Z*seq K))
  have hu : u*seq B = 1 := context_series
  have hsq : u*u = 1-4*Z := by
    dsimp [u]
    linear_combination -4*Z*(catalan_series)
  have hb : (1-4*Z)*(seq B*seq B) = 1 := by
    rw [← hsq]
    calc _ = (u*seq B)*(u*seq B) := by ring
         _ = 1 := by rw [hu, one_mul]
  let g := seq (fun n => (4 : ℚ)^n)
  have hg : (1-4*Z)*g = 1 := by
    suffices h : g = 1 + (Z*g + Z*g + Z*g + Z*g) by linear_combination h
    apply PowerSeries.ext
    intro n
    cases n <;> simp [g, pow_succ]
    ring
  change seq B * seq B = g
  calc _ = (seq B * seq B) * ((1-4*Z)*g) := by rw [hg, mul_one]
       _ = ((1-4*Z)*(seq B*seq B))*g := by ring
       _ = g := by rw [hb, one_mul]

/-- Invert a root-split recurrence by multiplication by the context series. -/
private theorem transfer (s r : ℕ → ℚ) (h0 : s 0 = r 0)
    (hs : ∀ n, s (n+1) = r (n+1) + ∑ p ∈ antidiagonal n,
      (s p.1*K p.2 + K p.1*s p.2)) :
    seq s = seq B*seq r := by
  have h : seq s = seq r + Z*(seq s*seq K + seq K*seq s) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simpa using h0
    | succ n =>
      simp only [coeff_mk, map_add, coeff_succ_X_mul]
      simpa only [coeff_mul, coeff_mk, ← sum_add_distrib] using hs n
  have eqr : (1-(Z*seq K+Z*seq K))*seq s = seq r := by linear_combination h
  rw [← eqr]
  calc _ = ((1-(Z*seq K+Z*seq K))*seq B)*seq s := by rw [context_series, one_mul]
       _ = _ := by ring

/-- Absolute imbalance, using the equivalent internal-node counts of the two children. -/
def score : Tree Unit → ℚ
  | .nil => 0
  | .node _ l r => score l + score r + |(r.numNodes : ℚ)-l.numNodes|

private theorem first_series :
    seq (total score) = seq B * (seq B-seq D) := by
  have h : seq (fun n => B n - D n) = seq B - seq D := by
    apply PowerSeries.ext
    simp
  rw [← h]
  apply transfer
  · simp [total, score, B, D, trees]
  · intro n
    rw [split_total, ← root_formula, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    change pairs p.1 p.2 (fun l r => (score l + score r) +
      |(r.numNodes : ℚ)-l.numNodes|) = _
    rw [pairs_add, pairs_children, pairs_const p.1 p.2 (fun a b => |(b : ℚ)-a|)]
    unfold toll
    ring

/-- Exact total, summed over the actual finite set of all trees. -/
theorem first_total (n : ℕ) :
    total score n = (4 : ℚ)^n -
      ∑ p ∈ antidiagonal n, B p.1*D p.2 := by
  have h := congrArg (coeff ℚ n) first_series
  simpa only [mul_sub, binom_square, map_sub, coeff_mk, coeff_mul] using h

/-- Exact PDA mean, with n internal nodes (n + 1 leaves). -/
theorem mean_formula (n : ℕ) :
    total score n / (trees n).card =
      ((4 : ℚ)^n - ∑ j ∈ range (n+1), B (n-j)*D j) / K n := by
  rw [first_total, Tree.treesOfNumNodesEq_card_eq_catalan,
    ← Finset.Nat.sum_antidiagonal_swap (f := fun p => B p.1 * D p.2)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => B b * D a)]
  rfl

/-- Explicit mean at a given internal size. -/
def mu (n : ℕ) : ℚ :=
  ((4 : ℚ)^n - ∑ j ∈ range (n+1), B (n-j)*D j) / K n

private theorem k_ne (n : ℕ) : K n ≠ 0 := by
  intro h
  have hB : B n ≠ 0 := by unfold B; exact_mod_cast Nat.centralBinom_ne_zero n
  exact hB (by rw [b_eq, h, mul_zero])

private theorem mu_total (n : ℕ) : mu n = total score n / K n := by
  simpa only [mu, Tree.treesOfNumNodesEq_card_eq_catalan, K] using (mean_formula n).symm

private def centered (t : Tree Unit) := score t - mu t.numNodes

private theorem centered_sum (n : ℕ) : total centered n = 0 := by
  unfold total centered
  trans ∑ t ∈ trees n, (score t - mu n)
  · exact sum_congr rfl fun t ht => by rw [Tree.mem_treesOfNumNodesEq.mp ht]
  · rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Tree.treesOfNumNodesEq_card_eq_catalan]
    change total score n - K n * mu n = 0
    rw [mu_total]
    field_simp [k_ne]

/-- Change in conditional mean upon revealing a split of sizes a,b. -/
def delta (a b : ℕ) : ℚ := |(b : ℚ)-a| + mu a + mu b - mu (a+b+1)

private theorem centered_node (l r : Tree Unit) :
    centered (.node () l r) = centered l + centered r + delta l.numNodes r.numNodes := by
  simp [centered, score, delta]
  ring

private theorem pairs_prod (a b : ℕ) (f g : Tree Unit → ℚ) :
    pairs a b (fun l r => f l*g r) = total f a * total g b := by
  simp [pairs, total, ← mul_sum, ← sum_mul]

private theorem pairs_scale (a b : ℕ) (c : ℚ) (f : Tree Unit → Tree Unit → ℚ) :
    pairs a b (fun l r => c*f l r) = c*pairs a b f := by
  simp [pairs, ← mul_sum]

private def squares (t : Tree Unit) := (centered t)^2

private theorem split_squares (a b : ℕ) :
    pairs a b (fun l r => squares (.node () l r)) =
      total squares a*K b + K a*total squares b + (delta a b)^2*K a*K b := by
  let d := delta a b
  have hexp :
      pairs a b (fun l r => squares (.node () l r)) =
      pairs a b (fun l r => (squares l + squares r) + (fun _ _ : Tree Unit => d^2) l r
          + 2*(centered l*centered r) + (2*d)*(centered l + centered r)) := by
    apply sum_congr rfl
    intro l hl
    apply sum_congr rfl
    intro r hr
    simp only [squares, centered_node]
    rw [Tree.mem_treesOfNumNodesEq.mp hl, Tree.mem_treesOfNumNodesEq.mp hr]
    dsimp [d]
    ring
  rw [hexp, pairs_add, pairs_add, pairs_add, pairs_children,
    pairs_scale, pairs_prod, pairs_scale, pairs_children,
    pairs_const a b (fun _ _ => d^2)]
  simp [centered_sum, d]

/-- Unnormalized innovation variance at one root. -/
def noise : ℕ → ℚ
  | 0 => 0
  | n+1 => ∑ p ∈ antidiagonal n, (delta p.1 p.2)^2*K p.1*K p.2

/-- Exact variance as a nonnegative sum with the explicit mean at each subtree size. -/
theorem variance_formula (n : ℕ) :
    total (fun t => (score t - mu t.numNodes)^2) n / K n =
      (∑ p ∈ antidiagonal n, B p.1*noise p.2) / K n := by
  have heq : seq (total squares) = seq B*seq noise := by
    apply transfer
    · simp [total, squares, centered, score, mu, D, B, K, noise, trees]
    · intro m
      rw [split_total, noise, ← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      rw [split_squares]
      ring
  have h := congrArg (coeff ℚ n) heq
  have ht : total squares n = ∑ p ∈ antidiagonal n, B p.1*noise p.2 := by
    simpa only [coeff_mk, coeff_mul] using h
  rw [← ht]
  rfl

/-! ## Unordered trees on distinct labelled leaves

At each split place the child containing the least taxon label first. Of the remaining
a+b+1 taxa, choose a for that child. Both children inherit the relative order of
their taxa. A tree on a fixed taxon set is a plane shape with one such subset at
each internal vertex.
-/

/-- The left child's additional taxa, indexed among all taxa except the least. -/
abbrev LeftTaxa (a b : ℕ) := ↥((univ : Finset (Fin (a+b+1))).powersetCard a)

/-- Label assignments that put the least descendant label in the first child everywhere. -/
def Assignments : Tree Unit → Type
  | .nil => Unit
  | .node _ l r => LeftTaxa l.numNodes r.numNodes ×
      Assignments l × Assignments r

instance assignsFinite (t : Tree Unit) : Fintype (Assignments t) := by
  induction t with
  | nil => exact inferInstanceAs (Fintype Unit)
  | node _ l r il ir =>
    letI := il
    letI := ir
    exact inferInstanceAs (Fintype (LeftTaxa l.numNodes r.numNodes × Assignments l × Assignments r))

/-- A canonical code for each unordered tree on a fixed set of n+1 ordered labels. -/
abbrev Labelled (n : ℕ) := Σ s : ↥(trees n), Assignments s.val

private def count (t : Tree Unit) : ℚ := Fintype.card (Assignments t)

private theorem count_node (l r : Tree Unit) : count (.node () l r) =
    ((l.numNodes+r.numNodes+1).choose l.numNodes : ℚ)*count l*count r := by
  unfold count
  change (Fintype.card (LeftTaxa l.numNodes r.numNodes × Assignments l × Assignments r) : ℚ) = _
  simp [LeftTaxa, Fintype.card_prod, Finset.card_powersetCard, mul_assoc]

private def scale (n : ℕ) : ℚ := (n+1).factorial / (2:ℚ)^n
private def splitWeight (a b : ℕ) : ℚ := ((a+b+1).choose a : ℚ)*scale a*scale b

private theorem reflected_weight (a b : ℕ) :
    splitWeight a b + splitWeight b a = 2*scale (a+b+1) := by
  let n := a+b+1
  have symm : n.choose b = n.choose (a+1) := by
    have e : n = b+(a+1) := by dsimp [n]; omega
    rw [e, Nat.choose_symm_add]
  have h : (n.choose a + n.choose b)*((a+1).factorial)*((b+1).factorial) = (n+1).factorial := by
    rw [symm, ← Nat.choose_succ_succ']
    have e : n+1 = (b+1)+(a+1) := by dsimp [n]; omega
    rw [e, Nat.mul_right_comm]
    exact Nat.add_choose_mul_factorial_mul_factorial _ _
  have hq : ((n.choose a : ℚ)+n.choose b)*(a+1).factorial*(b+1).factorial =
      (n+1).factorial := by exact_mod_cast h
  unfold splitWeight scale
  rw [show b+a+1 = n by dsimp [n]; omega]
  change ↑(n.choose a)*(_ / (2:ℚ)^a)*(_ / (2:ℚ)^b) +
    ↑(n.choose b)*(_ / (2:ℚ)^b)*(_ / (2:ℚ)^a) = 2*(_ / (2:ℚ)^(a+b+1))
  rw [pow_succ, pow_add]
  rw [← hq]
  field_simp
  ring

private def splitValue (h : ℚ → ℚ) (a b : ℕ) :=
  pairs a b (fun l r => h (score l + score r + |(b:ℚ)-a|))

private theorem splitValue_swap (h : ℚ → ℚ) (a b : ℕ) :
    splitValue h b a = splitValue h a b := by
  unfold splitValue pairs
  rw [sum_comm, abs_sub_comm]
  apply sum_congr rfl
  intro l _
  exact sum_congr rfl fun r _ => by rw [add_comm (score r) (score l)]

private theorem weighted_pairs (a b : ℕ) (f : ℚ → ℚ → ℚ)
    (ha : ∀ g : ℚ → ℚ, total (fun t => count t*g (score t)) a =
      scale a * total (fun t => g (score t)) a)
    (hb : ∀ g : ℚ → ℚ, total (fun t => count t*g (score t)) b =
      scale b * total (fun t => g (score t)) b) :
    pairs a b (fun l r => count l * (count r * f (score l) (score r))) =
      scale a*scale b*pairs a b (fun l r => f (score l) (score r)) := by
  unfold pairs
  simp_rw [← mul_sum]
  change total (fun l => count l * total (fun r => count r*f (score l) (score r)) b) a = _
  have hinner (x : ℚ) : total (fun r => count r*f x (score r)) b =
      scale b*total (fun r => f x (score r)) b := hb (fun y => f x y)
  simp_rw [hinner]
  rw [ha (fun x => scale b * total (fun r => f x (score r)) b)]
  simp [total, mul_sum, mul_assoc]

/-- For every test function of the score, canonical labellings multiply its plane
total by the same factor. In particular the entire score distributions agree. -/
theorem labelled_total (n : ℕ) (h : ℚ → ℚ) :
    total (fun t => count t*h (score t)) n =
      scale n * total (fun t => h (score t)) n := by
  induction n using Nat.case_strong_induction_on generalizing h with
  | hz => simp [total, count, Assignments, trees, scale]
  | hi n ih =>
    rw [split_total, split_total, mul_sum]
    have hplain (a b : ℕ) : pairs a b (fun l r => h (score (.node () l r))) =
        splitValue h a b := by
      apply sum_congr rfl
      intro l hl
      apply sum_congr rfl
      intro r hr
      simp only [score, Tree.mem_treesOfNumNodesEq.mp hl, Tree.mem_treesOfNumNodesEq.mp hr]
    simp_rw [hplain]
    have hpart (a b : ℕ) (hp : a+b=n) :
        pairs a b (fun l r => count (.node () l r)*h (score (.node () l r))) =
        splitWeight a b * splitValue h a b := by
      have eqp : pairs a b (fun l r => count (.node () l r)*h (score (.node () l r))) =
          ((a+b+1).choose a : ℚ)*pairs a b (fun l r => count l*(count r*
          h (score l + score r + |(b:ℚ)-a|))) := by
        rw [← pairs_scale]
        apply sum_congr rfl
        intro l hl
        apply sum_congr rfl
        intro r hr
        simp only [count_node, score, Tree.mem_treesOfNumNodesEq.mp hl, Tree.mem_treesOfNumNodesEq.mp hr]
        ring
      rw [eqp, weighted_pairs a b (fun x y => h (x+y+|(b:ℚ)-a|))
        (ih a (by omega)) (ih b (by omega))]
      unfold splitWeight splitValue
      ring
    trans ∑ p ∈ antidiagonal n, splitWeight p.1 p.2 * splitValue h p.1 p.2
    · exact sum_congr rfl fun p hp => hpart _ _ (mem_antidiagonal.mp hp)
    · let s := fun p : ℕ × ℕ => splitWeight p.1 p.2 * splitValue h p.1 p.2
      have sym := Finset.Nat.sum_antidiagonal_swap (n:=n) (f:=s)
      have doubled : (∑ p ∈ antidiagonal n, s p.swap) + (∑ p ∈ antidiagonal n, s p) =
          2*(∑ p ∈ antidiagonal n, scale (n+1)*splitValue h p.1 p.2) := by
        rw [← sum_add_distrib, mul_sum]
        apply sum_congr rfl
        intro p hp
        dsimp [s]
        rw [splitValue_swap h p.2 p.1, ← add_mul, add_comm (splitWeight p.2 p.1),
          reflected_weight, mem_antidiagonal.mp hp]
        ring
      rw [sym] at doubled
      change (∑ p ∈ antidiagonal n, s p) = _
      linarith

/-- Expectation with equal weight for every unordered labelled tree code. -/
def pdaAverage (n : ℕ) (h : ℚ → ℚ) : ℚ :=
  (∑ t : Labelled n, h (score t.1.val)) / Fintype.card (Labelled n)

private theorem sum_codes (n : ℕ) (h : ℚ → ℚ) :
    (∑ t : Labelled n, h (score t.1.val)) = scale n*total (fun t => h (score t)) n := by
  rw [← labelled_total]
  unfold total
  rw [Fintype.sum_sigma]
  simp only [sum_const, nsmul_eq_mul, Finset.card_univ]
  exact Finset.sum_attach (trees n) (fun t => count t*h (score t))

/-- Uniform labelled PDA sampling transports the entire Colless law to plane shapes. -/
theorem pda_law (n : ℕ) (h : ℚ → ℚ) :
    pdaAverage n h = total (fun t => h (score t)) n / K n := by
  have hc : (Fintype.card (Labelled n) : ℚ) = scale n*K n := by
    simpa [total, K, trees, Tree.treesOfNumNodesEq_card_eq_catalan] using
      sum_codes n (fun _ => 1)
  have hp : scale n ≠ 0 := by
    unfold scale
    positivity
  rw [pdaAverage, sum_codes, hc]
  field_simp [hp, k_ne]
  ring

theorem pda_mean (n : ℕ) : pdaAverage n id = mu n := by
  rw [pda_law, mu_total]
  rfl

theorem pda_variance (n : ℕ) :
    pdaAverage n (fun x => (x - mu n)^2) =
      (∑ p ∈ antidiagonal n, B p.1*noise p.2) / K n := by
  rw [pda_law, ← variance_formula]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  change (score t - mu n)^2 = (score t - mu t.numNodes)^2
  rw [Tree.mem_treesOfNumNodesEq.mp ht]

end Colless
