module

public import WickedForests

set_option autoImplicit false

@[expose] public section
namespace WickedForests

open Finset Filter Real Grid
open scoped Topology

namespace Grid
variable {σ : Type} [Fintype σ] [DecidableEq σ]
theorem finite_criterion (ps : List (Form σ)) : Feasible ps ↔ Test ps := by
  exact Proofs.finite_criterion ps
end Grid

theorem joint_criterion (t : Tree) (gs : List Tree) :
    Beats t gs ↔ Test (inequalities t gs) := by
  exact Proofs.joint_criterion t gs

theorem anomalous_criterion (t g : Tree) :
    (∃ length : Edge t → ℝ, (∀ s, 0 < length s) ∧
      probability t t length < probability t g length) ↔ Test (inequalities t [g]) := by
  exact Proofs.anomalous_criterion t g

theorem universe_exact (n : ℕ) (t : Tree) :
    t ∈ universeOn n ↔ Canonical (2^n-1) t := by
  exact Proofs.universe_exact n t

theorem forest_criterion (f : List Tree) : Wicked f ↔ Accept f := by
  exact Proofs.forest_criterion f

theorem exact_maximum (n : ℕ) :
    (∀ f, f.Sublist (universeOn n) → Wicked f → f.length ≤ maximum (universeOn n)) ∧
    (maximum (universeOn n) = 0 ∨ ∃ f, f.Sublist (universeOn n) ∧ Wicked f ∧
      f.length = maximum (universeOn n)) := by
  exact Proofs.exact_maximum n

theorem row_count (t : Tree) (gs : List Tree) :
    0 < rowCount t gs ↔ Beats t gs := by
  exact Proofs.row_count t gs

theorem tail_count (basis : List Tree) (q : ℕ) :
    0 < tailCount basis (q+1) ↔ q < maximum basis := by
  exact Proofs.tail_count basis q

theorem explicit_sum (n : ℕ) :
    total (universeOn n) = maximum (universeOn n) := by
  exact Proofs.explicit_sum n

theorem sequence_initial (s : Finset ℕ) (hs : s.Nonempty) :
    sequenceMass s 0 = if s.card = 1 then 1 else 0 := by
  exact Proofs.sequence_initial s hs

theorem sequence_deriv (s : Finset ℕ) {a : ℕ} (ha : a ∈ s) (x : ℝ) :
    HasDerivAt (sequenceMass s) (sequenceMass (s.erase a) x - a*sequenceMass s x) x := by
  exact Proofs.sequence_deriv s ha x

theorem sequence_positive (s : Finset ℕ) (hs : s.Nonempty) (x : ℝ) (hx : 0 < x) :
    0 < sequenceMass s x := by
  exact Proofs.sequence_positive s hs x hx

theorem finite_edge_value {σ : Type} (z : Expr σ) (p : σ → ℝ)
    {x : ℝ} (survive : z.value p = Real.exp (-x)) (a b : ℕ) (hb : 1 ≤ b) :
    (finiteTerm z a b).value p = sequenceMass (rates a b).toFinset x := by
  exact Proofs.finite_edge_value z p survive a b hb

theorem finite_edge_positive {σ : Type} (z : Expr σ) (p : σ → ℝ)
    {x : ℝ} (survive : z.value p = Real.exp (-x)) (hx : 0 < x)
    (a b : ℕ) (hb : 1 ≤ b) : 0 < (finiteTerm z a b).value p := by
  exact Proofs.finite_edge_positive z p survive hx a b hb

theorem probability_rows (t g : Tree) (length : Edge t → ℝ) :
    probability t g length =
      ((factors t true t).map fun row =>
        (countAt g row.1.2:ℝ) * row.2.value (fun s => Real.exp (-length s))).sum := by
  exact Proofs.probability_rows t g length

theorem necessary_row (t g : Tree) (length : Edge t → ℝ)
    (pos : ∀ s, 0 < length s) (beats : probability t t length < probability t g length) :
    ∃ y, (1,y) ∈ profiles true t ∧ countAt t y < countAt g y := by
  exact Proofs.necessary_row t g length pos beats

section
variable {I : Type} [Fintype I]
theorem mixture_exclusion (t : Tree) (gs : List Tree) (g : I → Tree) (m : I → ℕ)
    (present : ∀ i, g i ∈ gs) (nonzero : 0 < ∑ i, m i)
    (h : ∀ y, (1,y) ∈ profiles true t →
      (∑ i, m i * countAt (g i) y) ≤ (∑ i, m i) * countAt t y) : ¬Beats t gs := by
  exact Proofs.mixture_exclusion t gs g m present nonzero h
end

theorem pair_multiplier (P Q x u z v : ℤ)
    (hx : 0 < x) (hu : 0 < u) (hv : 0 < v) (prod : x*z ≤ u*v)
    (first : 0 < P → u*P ≤ x*(-Q)) (other : 0 < Q → v*Q ≤ z*(-P)) :
    u*P + x*Q ≤ 0 := by
  exact Proofs.pair_multiplier P Q x u z v hx hu hv prod first other

theorem six_upper_check :
    upperCertificate 6 4 = (945, 6, 0, 0) := by
  exact Proofs.six_upper_check

theorem seven_upper_check :
    upperCertificate 7 8 = (10395, 11, 1072, 0) := by
  exact Proofs.seven_upper_check

theorem eight_four_cherry_upper_check :
    upperCertificate 8 13 (fun m => leafCount m % 2 == 0) = (1575, 2, 182, 0) := by
  exact Proofs.eight_four_cherry_upper_check

theorem paired_unique_check :
    upperCertificate 8 12 (fun m => leafCount m % 2 == 0) = (1575, 2, 728, 1) := by
  exact Proofs.paired_unique_check

theorem six_lower_check : familyCheck 6 sixFamily 0 = true := by
  exact Proofs.six_lower_check

theorem six_margin_check : familyCheck 6 sixFamily (mkRat 17 10000) = true := by
  exact Proofs.six_margin_check

theorem seven_lower_check : familyCheck 7 sevenFamily (mkRat 3 100000) = true := by
  exact Proofs.seven_lower_check

theorem eight_lower_check : familyCheck 8 eightFamily (mkRat 6 1000000000) 10000 true = true := by
  exact Proofs.eight_lower_check

theorem paired_lower_check :
    familyCheck 8 pairedFamily (mkRat 3 100000) 10000 true = true := by
  exact Proofs.paired_lower_check

theorem eight_weighted_check : mixtureCheck = true := by
  exact Proofs.eight_weighted_check

namespace Comb
theorem exchange (p d r a : Nat) (tail : Nat → Nat) :
    step (p+d) r (step p (r+d) tail) a =
    step p (r+d) (step (p+d) r tail) a + (p+d+r)*d*tail (a+3) := by
  exact Proofs.exchange p d r a tail
end Comb

namespace Comb
theorem score_positive (tail : Nat → Nat) (ht : ∀ a, 0 < tail a)
    (slots : List (Nat × Nat)) (weights : ∀ z ∈ slots, 0 < z.1) :
    ∀ a, 0 < score tail slots a := by
  exact Proofs.score_positive tail ht slots weights
end Comb

namespace Comb
theorem prefix_strict (slots : List (Nat × Nat))
    (weights : ∀ z ∈ slots, 0 < z.1) (f g : Nat → Nat) (h : ∀ a, f a < g a) :
    ∀ a, score f slots a < score g slots a := by
  exact Proofs.prefix_strict slots weights f g h
end Comb

namespace Comb
theorem exchange_in_comb (pre post : List (Nat × Nat))
    (hp : ∀ z ∈ pre, 0 < z.1) (hs : ∀ z ∈ post, 0 < z.1)
    (tail : Nat → Nat) (ht : ∀ a, 0 < tail a)
    (p d r : Nat) (hd : 0 < d) (a : Nat) :
    score (step p (r+d) (step (p+d) r (score tail post))) pre a <
    score (step (p+d) r (step p (r+d) (score tail post))) pre a := by
  exact Proofs.exchange_in_comb pre post hp hs tail ht p d r hd a
end Comb

namespace Comb
theorem bottom_symmetry (p q r s : Nat) (f : Nat → Nat) :
    base p q (step r s f) = base r s (step p q f) := by
  exact Proofs.bottom_symmetry p q r s f
end Comb

namespace Comb
theorem sorted_unique_min {b : Nat} (f : Nat → Nat) (hf : ∀ a, 0 < f a)
    (xs ys : List Nat) (order : xs.Pairwise (· < ·)) (perm : xs.Perm ys)
    (valid : ∀ x ∈ xs, 0 < x ∧ x ≤ b) :
    xs = ys ∨ ∀ a, eval b f xs a < eval b f ys a := by
  exact Proofs.sorted_unique_min f hf xs ys order perm valid
end Comb

namespace Comb
theorem sorted_even_min {b : Nat} (f : Nat → Nat) (hf : ∀ a, 0 < f a)
    (xs ys : List Nat) (order : xs.Pairwise (· < ·)) (perm : xs.Perm ys)
    (valid : ∀ x ∈ xs, 0 < x ∧ x ≤ b) :
    sameBottom xs ys ∨ evenScore b f xs < evenScore b f ys := by
  exact Proofs.sorted_even_min f hf xs ys order perm valid
end Comb

namespace Comb
theorem same_bottom_score {b : Nat} (f : Nat → Nat)
    (xs ys : List Nat) (same : sameBottom xs ys) :
    evenScore b f xs = evenScore b f ys := by
  exact Proofs.same_bottom_score f xs ys same
end Comb

namespace Comb
theorem weighted_obstruction (rows : List (Nat × Nat × Nat × Nat))
    (blocked : ∀ z ∈ rows, z.2.1 + z.2.2.1 ≤ 2*z.2.2.2) :
    ((rows.map fun z => z.1*z.2.1).sum + (rows.map fun z => z.1*z.2.2.1).sum)
    ≤ 2*(rows.map fun z => z.1*z.2.2.2).sum := by
  exact Proofs.weighted_obstruction rows blocked
end Comb

namespace Anchors
open Alignment
theorem signature_anchors (t : Alignment) (eq : signature false t = signature true t) :
    Anchored t := by
  exact Proofs.signature_anchors t eq
end Anchors

namespace Anchors
open Alignment
theorem same_size (u : Alignment) : (leaves false u).length = (leaves true u).length := by
  exact Proofs.same_size u
end Anchors

namespace Anchors
open Alignment
theorem overlap_at_event (t u : Alignment) (h : Anchored t)
    (hu : u ∈ nodes t) (hi : internal u = true) : Overlap (leaves false u) (leaves true u) := by
  exact Proofs.overlap_at_event t u h hu hi
end Anchors

namespace Anchors
open Alignment
theorem matching_legal (t u pop : Alignment) (anchor : Anchored t)
    (ownUnique : (leaves false t).Nodup) (rivalUnique : (leaves true t).Nodup)
    (event : u ∈ nodes t) (isFork : internal u = true) (population : pop ∈ nodes t)
    (legal : leaves true u ⊆ leaves false pop) : leaves false u ⊆ leaves false pop := by
  exact Proofs.matching_legal t u pop anchor ownUnique rivalUnique event isFork population legal
end Anchors

namespace Anchors
open Alignment
theorem transfer (t : Alignment) (anchor : Anchored t)
    (ownUnique : (leaves false t).Nodup) (rivalUnique : (leaves true t).Nodup)
    (s : Schedule) (placed : WellPlaced t s) (fromRival : Legal true s) : Legal false s := by
  exact Proofs.transfer t anchor ownUnique rivalUnique s placed fromRival
end Anchors

namespace Anchors
open Alignment
theorem history_count_le (t : Alignment) (anchor : Anchored t)
    (ownUnique : (leaves false t).Nodup) (rivalUnique : (leaves true t).Nodup)
    (schedules : List Schedule) (placed : ∀ s ∈ schedules, WellPlaced t s) :
    (schedules.filter (fun s => decide (Legal true s))).length ≤
    (schedules.filter (fun s => decide (Legal false s))).length := by
  exact Proofs.history_count_le t anchor ownUnique rivalUnique schedules placed
end Anchors

namespace Anchors
open Alignment
theorem spans_root {l r pop : Alignment} (uniqueLabels : (leaves false (fork l r)).Nodup)
    (population : pop ∈ nodes (fork l r)) {rivalBlock : List Nat}
    (left : Overlap rivalBlock (leaves false l)) (right : Overlap rivalBlock (leaves false r))
    (legal : rivalBlock ⊆ leaves false pop) : pop = fork l r := by
  exact Proofs.spans_root uniqueLabels population left right legal
end Anchors

namespace Anchors
open Alignment
theorem signature_packing (families : List (List (List Nat))) (room : List (List Nat))
    (each : Nat) (mass : ∀ f ∈ families, f.length = each)
    (separate : families.flatten.Nodup) (fits : families.flatten ⊆ room) :
    families.length * each ≤ room.length := by
  exact Proofs.signature_packing families room each mass separate fits
end Anchors

theorem gap_stability (p q p' q' e d : ℝ) (gap : p+d ≤ q) (small : 2*e < d)
    (own : |p'-p| ≤ e) (rival : |q'-q| ≤ e) : p' < q' := by
  exact Proofs.gap_stability p q p' q' e d gap small own rival

theorem growth_bounds (n k m b : ℕ) (hn : 1 ≤ n) (hb : 0 < b)
    (lo : k.factorial ≤ 2*m) (hi : m ≤ b^n * n^k) :
    (k:ℝ) * log n - 2*n ≤ log m ∧ log m ≤ (k:ℝ)*log n + n*log b := by
  exact Proofs.growth_bounds n k m b hn hb lo hi

theorem growth_rate (k m : ℕ → ℕ) (b : ℕ) (hb : 0 < b)
    (sandwich : ∀ᶠ n in atTop, (k n).factorial ≤ 2*m n ∧ m n ≤ b^n * n^(k n))
    (a : ℝ) (limit : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 a)) :
    Tendsto (fun n => log (m n) / ((n:ℝ)*log n)) atTop (𝓝 a) := by
  exact Proofs.growth_rate k m b hb sandwich a limit

theorem cherry_separation (p q c d : ℝ) (gap : p+d ≤ q) (positive : 0 ≤ d)
    (triple : c ≤ 1/3) :
    2*d/3 ≤ q*(1-p)*(1-c) - p*(1-q)*(1-c) := by
  exact Proofs.cherry_separation p q c d gap positive triple

theorem mutual_best {V : Type} (mate : V → V) (score : V → V → ℝ)
    (involutive : Function.Involutive mate)
    (single : ∀ i j, mate i = i → mate j = j → i = j)
    (margin : ∀ i, mate i ≠ i → ∀ j, j ≠ i → j ≠ mate i → score i j < score i (mate i))
    (a b : V) :
    (a ≠ b ∧ (∀ j, j ≠ a → j ≠ b → score a j < score a b) ∧
      (∀ j, j ≠ b → j ≠ a → score b j < score b a)) ↔ a ≠ b ∧ mate a = b := by
  exact Proofs.mutual_best mate score involutive single margin a b

theorem comparison_budget (a m δ d : ℝ) (ha : 0 < a) (hd : 0 < d) (hδ : 0 < δ)
    (size : 2 * log (a/δ) / d^2 ≤ m) :
    a * exp (-m*d^2/2) ≤ δ := by
  exact Proofs.comparison_budget a m δ d ha hd hδ size

theorem swap_information (p q : ℝ) (hp : 1/10 ≤ p) (hp' : p ≤ 9/10)
    (hq : 1/10 ≤ q) (hq' : q ≤ 9/10) :
    p*log (p/q) + (1-p)*log ((1-p)/(1-q)) +
    (q*log (q/p) + (1-q)*log ((1-q)/(1-p))) ≤ 24*(q-p)^2 := by
  exact Proofs.swap_information p q hp hp' hq hq'

theorem fano_transfer (N m d error : ℝ) (many : 4*log 2 ≤ log N)
    (small : m*(24*d^2) ≤ log N / 4)
    (bound : 1-(m*(24*d^2)+log 2)/log N ≤ error+1/8) :
    1/4 < error := by
  exact Proofs.fano_transfer N m d error many small bound

theorem confidence_floor (δ m d : ℝ) (pos : 0 < δ) (small : δ ≤ 1/8)
    (bound : (1-4*δ)*log ((1-2*δ)/(2*δ)) ≤ m*(24*d^2)) :
    log (1/δ) / 4 ≤ m*(24*d^2) := by
  exact Proofs.confidence_floor δ m d pos small bound
end WickedForests
