module

public import TwoCycleChains.Defs

/-! Proofs use the same parent-assignment sums and kernel multiplication as the paper.
This is source-reviewed Lean draft text; no elaboration or kernel replay is claimed. -/

@[expose] public section
namespace TwoCycleChains
open scoped BigOperators

/-- Lemma 1: reducing the explicit independent-parent routing sum. -/
theorem cycle_reduction (g x y : ℝ) :
    cycle3 g x y = kernel3 (survive2 g x y) (survive3 g x y) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cycle3, kernel3, routedPair, routedTriple, survive2, survive3] <;> ring

theorem cycle_nonnegative {g x y : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (i j : Fin 7) : 0 ≤ cycle3 g x y i j := by
  have hg' : 0 ≤ 1-g := by linarith
  have hx' : 0 ≤ 1-x := by linarith
  have hy' : 0 ≤ 1-y := by linarith
  fin_cases i <;> fin_cases j <;>
    simp only [cycle3, survive2, survive3, routedPair, routedTriple] <;> positivity

theorem kernel_row_sum (a b : ℝ) (i : Fin 7) :
    (∑ j, kernel3 a b i j) = 1 := by
  fin_cases i <;> norm_num [kernel3, Fin.sum_univ_succ] <;> ring

theorem cycle_row_sum (g x y : ℝ) (i : Fin 7) :
    (∑ j, cycle3 g x y i j) = 1 := by
  rw [cycle_reduction]
  exact kernel_row_sum _ _ _

theorem survive2_strict {g x y : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    0 < survive2 g x y ∧ survive2 g x y < 1 := by
  have hg' : 0 < 1-g := by linarith
  have hx' : 0 < 1-x := by linarith
  have hy' : 0 < 1-y := by linarith
  constructor
  · unfold survive2
    positivity
  · have hp : 0 < g^2*(1-x)+(1-g)^2*(1-y) := by positivity
    have he : 1-survive2 g x y = g^2*(1-x)+(1-g)^2*(1-y) := by
      unfold survive2
      ring
    linarith

/-- Theorem 2: the complete rooted-forest kernels form a commutative two-coordinate semigroup. -/
theorem kernel_multiplication (a b c d : ℝ) :
    mulK (kernel3 a b) (kernel3 c d) = kernel3 (a*c) (b*d) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mulK, kernel3, Fin.sum_univ_succ] <;> ring

theorem kernel_commutation (a b c d : ℝ) :
    mulK (kernel3 a b) (kernel3 c d) = mulK (kernel3 c d) (kernel3 a b) := by
  rw [kernel_multiplication, kernel_multiplication, mul_comm a c, mul_comm b d]

theorem chain_formula (ps : List (ℝ × ℝ)) :
    chain3 ps = kernel3 (totalA ps) (totalB ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [chain3, ih, kernel_multiplication, totalA, totalB,
      List.map_cons, List.prod_cons]

theorem chain_permutation {ps qs : List (ℝ × ℝ)} (h : ps.Perm qs) :
    chain3 ps = chain3 qs := by
  have ha : totalA ps = totalA qs := (h.map Prod.fst).prod_eq
  have hb : totalB ps = totalB qs := (h.map Prod.snd).prod_eq
  rw [chain_formula, chain_formula, ha, hb]

theorem kernel_coordinates (a b c d : ℝ) :
    kernel3 a b = kernel3 c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    have ha := congrFun (congrFun h (1 : Fin 7)) (1 : Fin 7)
    have hb := congrFun (congrFun h (0 : Fin 7)) (0 : Fin 7)
    exact ⟨by simpa [kernel3] using ha, by simpa [kernel3] using hb⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Corollary 3: equivalence holds for every finite surrounding continuation. -/
theorem contextual_equivalence {m : ℕ} {ps qs : List (ℝ × ℝ)}
    (ha : totalA ps = totalA qs) (hb : totalB ps = totalB qs)
    (u : Fin 7 → ℝ) (v : Fin 7 → Fin m → ℝ) (o : Fin m) :
    contextual u (chain3 ps) v o = contextual u (chain3 qs) v o := by
  rw [chain_formula, chain_formula, ha, hb]

/-- Theorem 4: exact criterion at the complete transition-kernel level. -/
theorem edge_equivalence (ps : List (ℝ × ℝ)) :
    chain3 ps = edge3 (totalA ps) ↔ totalB ps = (totalA ps)^3 := by
  rw [chain_formula, edge3, kernel_coordinates]
  simp

/-- Theorem 5: a nondegenerate, rationally parametrized family of invisible cycles. -/
theorem mimic_bounds {r : ℝ} (hr : 0 < r) (hr1 : r < 1/2) :
    0 < mimicX r ∧ mimicX r < 1 ∧ 0 < mimicY r ∧ mimicY r < 1 ∧
      0 < mimicA r ∧ mimicA r < 1 := by
  have hden : 0 < 1+6*r^2 := by positivity
  have h1 : 0 < 1-r := by linarith
  have h2 : 0 < 1-2*r := by linarith
  have hsq : 0 < r^2 := by positivity
  have hy : 0 < 1-6*r^3 := by
    have hp : 0 < (1-2*r)*(1+2*r+4*r^2)+2*r^3 := by positivity
    nlinarith
  have hxlt : 1+6*r^3 < 1+6*r^2 := by
    have hp : 0 < 6*r^2*(1-r) := by positivity
    nlinarith
  refine ⟨div_pos (by positivity) hden, (div_lt_one hden).2 hxlt,
    div_pos hy hden, (div_lt_one hden).2 ?_,
    div_pos (by positivity) hden, (div_lt_one hden).2 ?_⟩
  · change 1-6*r^3 < 1+6*r^2
    have hc : 0 < r^3 := by positivity
    nlinarith
  · change 1+3*r^2 < 1+6*r^2
    nlinarith

theorem mimic_coordinates (r : ℝ) :
    survive2 (1/2) (mimicX r) (mimicY r) = mimicA r ∧
    survive3 (1/2) (mimicX r) (mimicY r) = (mimicA r)^3 := by
  have hden : (1+6*r^2) ≠ 0 := by positivity
  constructor <;> dsimp [survive2, survive3, mimicX, mimicY, mimicA] <;>
    field_simp [hden] <;> ring

theorem mimic_cycle (r : ℝ) :
    cycle3 (1/2) (mimicX r) (mimicY r) = edge3 (mimicA r) := by
  rw [cycle_reduction, (mimic_coordinates r).1, (mimic_coordinates r).2]
  rfl

theorem all_length_mimics (rs : List ℝ) :
    chain3 (rs.map (fun r => (mimicA r, (mimicA r)^3))) =
      edge3 ((rs.map mimicA).prod) := by
  induction rs with
  | nil => norm_num [chain3, edge3]
  | cons r rs ih =>
    simp only [List.map_cons, chain3, ih, edge3, kernel_multiplication, List.prod_cons]
    congr 1
    ring

/-- Proposition 6: two individually non-edge kernels can cancel exactly. -/
theorem cancellation_root :
    0 < cancellationRoot ∧ cancellationRoot < 1 ∧ cancellationRoot^2=53/156 := by
  have hp : 0 < cancellationRoot := Real.sqrt_pos.2 (by norm_num)
  have hs : cancellationRoot^2=53/156 := Real.sq_sqrt (by norm_num)
  exact ⟨hp, by nlinarith, hs⟩

theorem cancellation_bounds :
    0 < cancellationX ∧ cancellationX < 1 ∧
      0 < cancellationY ∧ cancellationY < 1 := by
  obtain ⟨hp, hl, hs⟩ := cancellation_root
  unfold cancellationX cancellationY
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem cancellation_coordinates :
    survive2 (1/2) (1/2) (1/2) = 3/4 ∧
    survive3 (1/2) (1/2) (1/2) = 13/32 ∧
    survive2 (1/2) cancellationX cancellationY = 3/4 ∧
    survive3 (1/2) cancellationX cancellationY = 729/1664 := by
  have hs := cancellation_root.2.2
  unfold cancellationX cancellationY survive2 survive3
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · ring
  · nlinarith

theorem cancellation_identity :
    mulK (cycle3 (1/2) (1/2) (1/2))
      (cycle3 (1/2) cancellationX cancellationY) = edge3 (9/16) ∧
    cycle3 (1/2) (1/2) (1/2) ≠ edge3 (3/4) ∧
    cycle3 (1/2) cancellationX cancellationY ≠ edge3 (3/4) := by
  obtain ⟨ha, hb, hc, hd⟩ := cancellation_coordinates
  simp only [cycle_reduction, ha, hb, hc, hd]
  constructor
  · rw [kernel_multiplication]
    norm_num [edge3]
  constructor <;> simp only [ne_eq, edge3, kernel_coordinates] <;> norm_num

/-- Any number of edge-like cycles, with arbitrary ordinary spacers. -/
theorem edge_like_chain (as : List ℝ) :
    chain3 (as.map (fun a => (a, a^3))) = edge3 as.prod := by
  induction as with
  | nil => norm_num [chain3, edge3]
  | cons a as ih =>
    simp only [List.map_cons, chain3, ih, edge3, kernel_multiplication, List.prod_cons]
    congr 1
    ring

/-- The cancellation remains valid when the two cycles are separated by a
strictly positive ordinary population edge, as binary level-1 networks require. -/
theorem cancellation_with_spacer (z : ℝ) :
    mulK (mulK (cycle3 (1/2) (1/2) (1/2)) (edge3 z))
      (cycle3 (1/2) cancellationX cancellationY) = edge3 (9*z/16) := by
  obtain ⟨ha, hb, hc, hd⟩ := cancellation_coordinates
  simp only [cycle_reduction, ha, hb, hc, hd, edge3, kernel_multiplication]
  congr 1 <;> ring

end TwoCycleChains
