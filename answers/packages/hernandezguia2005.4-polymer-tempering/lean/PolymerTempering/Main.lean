module
public import PolymerTempering.Defs

@[expose] public section

set_option autoImplicit false

namespace PolymerTempering

open scoped BigOperators
open Finset

private theorem column_reverse {d : ℕ} {x y : Alignment d}
    (edit : ColumnEdit x y) : ColumnEdit y x := by
  cases edit with
  | split s r hr hn => exact .merge s r hr hn
  | splitRev s r hr hn => exact .mergeRev s r hr hn
  | merge s r hr hn => exact .split s r hr hn
  | mergeRev s r hr hn => exact .splitRev s r hr hn
  | moveRight s t r hs ht hrest ht' =>
    have inverse := ColumnEdit.moveLeft (s.erase r) (insert r t) r
      (by simp) (by simp) (by simpa [ht] using ht') hrest
    simpa [hs, ht] using inverse
  | moveLeft s t r hs ht hrest hs' =>
    have inverse := ColumnEdit.moveRight (insert r s) (t.erase r) r
      (by simp) (by simp) (by simpa [hs] using hs') hrest
    simpa [hs, ht] using inverse

/-- Section 2, every local edit has an allowed reverse. -/
theorem local_reverse {d : ℕ} {x y : Alignment d}
    (h : LocalEdit x y) : LocalEdit y x := by
  obtain ⟨pre, a, b, post, rfl, rfl, edit⟩ := h
  exact ⟨pre, b, a, post, rfl, rfl, column_reverse edit⟩

private theorem gibbs_nonneg {X : Type*} [Fintype X] (cost : X → ℝ) (β : ℝ) (x : X) :
    0 ≤ gibbs cost β x := by
  unfold gibbs gibbsWeight
  positivity

theorem gibbs_normalizes {X : Type*} [Fintype X] [Nonempty X] (cost : X → ℝ) (β : ℝ) :
    (∑ x, gibbs cost β x) = 1 := by
  unfold gibbs
  rw [← Finset.sum_div, div_self]
  exact (Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty).ne'

theorem balanced_stationary {X : Type*} [Fintype X] (π : X → ℝ) (P : Kernel X)
    (stochastic : Markov P) (balance : Balanced π P) (y : X) :
    advance π P y = π y := by
  unfold advance
  simp_rw [balance _ y, ← Finset.mul_sum, stochastic.2 y, mul_one]

private theorem exchanged_weight {X : Type*} [Fintype X] (cost : X → ℝ)
    (β γ : ℝ) (x y : X) :
    (gibbs cost β x * gibbs cost γ y) * Real.exp ((γ - β) * (cost y - cost x)) =
      gibbs cost β y * gibbs cost γ x := by
  unfold gibbs gibbsWeight
  rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_right_comm]
  congr 1
  simp only [← Real.exp_add]
  congr 1
  ring

private theorem exchanged_min {X : Type*} [Fintype X] (cost : X → ℝ)
    (β γ : ℝ) (x y : X) :
    gibbs cost β x * gibbs cost γ y * swapAccept β γ (cost x) (cost y) =
      min (gibbs cost β x * gibbs cost γ y) (gibbs cost β y * gibbs cost γ x) := by
  unfold swapAccept
  rw [mul_min_of_nonneg _ _ (mul_nonneg (gibbs_nonneg _ _ _) (gibbs_nonneg _ _ _)),
    mul_one, exchanged_weight]

/-- Theorem 1, detailed balance of the exchange edge. -/
theorem exchange_balance {X : Type*} [Fintype X] (cost : X → ℝ)
    (β γ : ℝ) (x y : X) :
    gibbs cost β x * gibbs cost γ y * swapAccept β γ (cost x) (cost y) =
    gibbs cost β y * gibbs cost γ x * swapAccept β γ (cost y) (cost x) := by
  rw [exchanged_min, exchanged_min, min_comm]

private theorem boundedPaths_mem (n : ℕ) (p : List Step) :
    p ∈ boundedPaths n ↔ p.length ≤ n := by
  classical
  induction n generalizing p with
  | zero => cases p <;> simp [boundedPaths]
  | succ n ih =>
    cases p with
    | nil => simp [boundedPaths]
    | cons s p =>
      simp only [boundedPaths, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq, List.length_cons,
        Nat.succ_le_succ_iff]
      simpa using ih p

private theorem length_bounded_by_offsets (p : List Step) :
    p.length ≤ offsetX p + offsetY p := by
  induction p with
  | nil => simp
  | cons s p ih =>
    cases s <;> simp [offsetX, offsetY, stepX, stepY] at ih ⊢ <;> omega

/-- Section 3, the exact energy-count recursion, expressed by first-step decomposition. -/
theorem histogram_step (sub : ℕ → ℕ → ℤ) (gap δ : ℤ)
    (i j n m : ℕ) (r : GapRun) (e : ℤ) (hnm : n + m > 0) :
    suffixHistogram sub gap δ i j n m r e =
      ∑ s ∈ (Finset.univ : Finset Step).filter (fun s => stepX s ≤ n ∧ stepY s ≤ m),
        suffixHistogram sub gap δ (i + stepX s) (j + stepY s) (n - stepX s)
          (m - stepY s) (nextRun r s) (e - transitionWeight sub gap δ i j r s) := by
  classical
  let fiber (i j n m : ℕ) (r : GapRun) (e : ℤ) : Finset (List Step) :=
    (boundedPaths (n + m)).filter fun p =>
      offsetX p = n ∧ offsetY p = m ∧ pathCost sub gap δ i j r p = e
  have contains (i j n m : ℕ) (r : GapRun) (e : ℤ) (p : List Step) :
      p ∈ fiber i j n m r e ↔
        offsetX p = n ∧ offsetY p = m ∧ pathCost sub gap δ i j r p = e := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    rw [boundedPaths_mem, ← h.1, ← h.2.1]
    exact length_bounded_by_offsets _
  let valid := (Finset.univ : Finset Step).filter (fun s => stepX s ≤ n ∧ stepY s ≤ m)
  let tail (s : Step) := fiber (i + stepX s) (j + stepY s) (n - stepX s) (m - stepY s)
    (nextRun r s) (e - transitionWeight sub gap δ i j r s)
  have decomposition : fiber i j n m r e = valid.biUnion (fun s => (tail s).image (List.cons s)) := by
    ext p
    simp only [contains, Finset.mem_biUnion, valid, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image]
    constructor
    · intro ⟨xn, ym, cost⟩
      cases p with
      | nil =>
        have zero_n : 0 = n := xn
        have zero_m : 0 = m := ym
        omega
      | cons s p =>
        change stepX s + offsetX p = n at xn
        change stepY s + offsetY p = m at ym
        refine ⟨s, ⟨by omega, by omega⟩, p, ?_, rfl⟩
        refine (contains _ _ _ _ _ _ _).mpr ⟨by omega, by omega, ?_⟩
        rw [pathCost] at cost
        omega
    · rintro ⟨s, ⟨xn, ym⟩, p, hp, rfl⟩
      obtain ⟨tail_x, tail_y, cost⟩ := (contains _ _ _ _ _ _ _).mp hp
      change stepX s + offsetX p = n ∧ stepY s + offsetY p = m ∧ _
      rw [pathCost]
      exact ⟨by omega, by omega, by omega⟩
  have disjoint : (valid : Set Step).PairwiseDisjoint (fun s => (tail s).image (List.cons s)) := by
    intro a _ b _ neq
    apply Finset.disjoint_left.mpr
    intro p ha hb
    obtain ⟨ap, _, ae⟩ := Finset.mem_image.mp ha
    obtain ⟨bp, _, be⟩ := Finset.mem_image.mp hb
    exact neq (List.cons.inj (ae.trans be.symm)).1
  change (fiber i j n m r e).card = ∑ s ∈ valid, (tail s).card
  rw [decomposition, Finset.card_biUnion disjoint]
  exact Finset.sum_congr rfl fun s _ =>
    Finset.card_image_of_injective _ (fun _ _ eq => (List.cons.inj eq).2)

/-- Theorem 2, the rank formula counts discrete energy ties once. -/
theorem swap_overlap {X : Type*} [Fintype X] (cost : X → ℝ) (β γ : ℝ)
    (ord : β ≤ γ) :
    swapMean cost β γ =
      ∑ x, ∑ y, gibbs cost β x * gibbs cost γ y *
        (if cost x < cost y then 2 else if cost x = cost y then 1 else 0) := by
  classical
  let mass (x y : X) := gibbs cost β x * gibbs cost γ y
  let rank (x y : X) : ℝ := mass x y *
    (if cost x < cost y then 2 else if cost x = cost y then 1 else 0)
  have smaller (x y : X) (h : cost x ≤ cost y) : mass x y ≤ mass y x := by
    have exp_ge : 1 ≤ Real.exp ((γ - β) * (cost y - cost x)) :=
      Real.one_le_exp (mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr h))
    change gibbs cost β x * gibbs cost γ y ≤ gibbs cost β y * gibbs cost γ x
    rw [← exchanged_weight cost β γ x y]
    exact le_mul_of_one_le_right (mul_nonneg (gibbs_nonneg _ _ _) (gibbs_nonneg _ _ _)) exp_ge
  have pair (x y : X) : rank x y + rank y x = 2 * min (mass x y) (mass y x) := by
    rcases lt_trichotomy (cost x) (cost y) with lo | eq | hi
    · simp [rank, lo, lo.ne', not_lt_of_gt lo, min_eq_left (smaller x y lo.le), mul_comm]
    · have e : mass x y = mass y x :=
        le_antisymm (smaller x y eq.le) (smaller y x eq.ge)
      simp [rank, eq, e]
      ring
    · simp [rank, hi, hi.ne', not_lt_of_gt hi, min_eq_right (smaller y x hi.le), mul_comm]
  unfold swapMean
  simp_rw [exchanged_min]
  change ∑ x, ∑ y, min (mass x y) (mass y x) = ∑ x, ∑ y, rank x y
  have flip : (∑ x, ∑ y, rank y x) = ∑ x, ∑ y, rank x y := Finset.sum_comm
  have summed := congrArg (fun f : X → X → ℝ => ∑ x, ∑ y, f x y)
    (funext fun x => funext fun y => pair x y)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, flip] at summed
  linarith

/-- Theorem 2, probabilistic overlap independent of degeneracy of energies. -/
theorem swap_total_variation {X : Type*} [Fintype X] [Nonempty X]
    (cost : X → ℝ) (β γ : ℝ) :
    swapMean cost β γ = 1 - twoLawTV (gibbs cost β) (gibbs cost γ) := by
  let p := gibbs cost β
  let q := gibbs cost γ
  have norm (a b : X → ℝ) (ha : ∑ x, a x = 1) (hb : ∑ y, b y = 1) :
      ∑ x, ∑ y, a x * b y = 1 := by
    simp only [← Finset.mul_sum, hb, mul_one, ha]
  have id (x y : X) :
      min (p x * q y) (q x * p y) = (p x * q y + q x * p y - |p x * q y - q x * p y|) / 2 := by
    rcases le_total (p x * q y) (q x * p y) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  unfold swapMean twoLawTV
  simp_rw [exchanged_min]
  have converter (x y : X) : min (p x * q y) (p y * q x) =
      (p x * q y + q x * p y - |p x * q y - q x * p y|) / 2 :=
    by simpa only [mul_comm (p y) (q x)] using id x y
  change (∑ x, ∑ y, min (p x * q y) (p y * q x)) = _
  simp_rw [converter, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    norm p q (gibbs_normalizes _ _) (gibbs_normalizes _ _),
    norm q p (gibbs_normalizes _ _) (gibbs_normalizes _ _)]
  change (1 + 1 - ∑ x, ∑ y, |p x * q y - q x * p y|) / 2 =
    1 - (1 / 2) * ∑ x, ∑ y, |p x * q y - q x * p y|
  ring

/-- Theorem 2, the greedy algorithm reaches the last candidate and uses the fewest rungs. -/
theorem greedy_grid_optimal (eligible : ℕ → ℕ → Prop) (last : ℕ)
    (monotoneHot : ∀ i j k, i ≤ j → j < k → eligible i k → eligible j k)
    (path : List ℕ) (hfirst : path.head? = some 0) (hlast : path.getLast? = some last)
    (hpath : feasibleGrid eligible last path) :
    ∃ grid : List ℕ, grid.head? = some 0 ∧ grid.getLast? = some last ∧
      greedyGrid eligible last grid ∧ grid.length ≤ path.length := by
  classical
  have extend (tail : List ℕ) :
      ∀ (start pos : ℕ), start ≤ pos → pos ≤ last →
      (start :: tail).getLast? = some last → feasibleGrid eligible last (start :: tail) →
      ∃ grid : List ℕ, grid.head? = some pos ∧ grid.getLast? = some last ∧
        greedyGrid eligible last grid ∧ grid.length ≤ (start :: tail).length := by
    induction tail with
    | nil =>
      intro start pos hs hp hend _
      simp at hend
      have heq : pos = last := by omega
      exact ⟨[pos], rfl, by simp [heq], trivial, le_rfl⟩
    | cons next tail ih =>
      intro start pos hs hp hend feasible
      obtain ⟨_, hnend, edge, rest⟩ := feasible
      have hend' : (next :: tail).getLast? = some last := by simpa using hend
      by_cases hnext : next ≤ pos
      · obtain ⟨grid, first, ending, hgrid, hl⟩ := ih next pos hnext hp hend' rest
        exact ⟨grid, first, ending, hgrid, hl.trans (by simp)⟩
      · let candidates := (Finset.Icc (pos + 1) last).filter (eligible pos)
        have admissible : next ∈ candidates :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnend⟩,
            monotoneHot _ _ _ hs (lt_of_not_ge hnext) edge⟩
        have exists_candidate : candidates.Nonempty := ⟨next, admissible⟩
        let largest := candidates.max' exists_candidate
        have largest_mem : largest ∈ candidates := Finset.max'_mem _ _
        have reaches : next ≤ largest := Finset.le_max' _ _ admissible
        have ⟨range, linked⟩ := Finset.mem_filter.mp largest_mem
        obtain ⟨low, high⟩ := Finset.mem_Icc.mp range
        have farthest : ∀ other, largest < other → other ≤ last → ¬ eligible pos other := by
          intro other farther bound would_reach
          have member : other ∈ candidates := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, bound⟩, would_reach⟩
          exact (not_le_of_gt farther) (Finset.le_max' _ _ member)
        obtain ⟨grid, first, ending, greedy, bound⟩ := ih next largest reaches high hend' rest
        cases grid with
        | nil => simp at first
        | cons x xs =>
          have eq : x = largest := by simpa using first
          subst x
          refine ⟨pos :: largest :: xs, rfl, by simpa using ending, ?_, ?_⟩
          · exact ⟨by omega, high, linked, farthest, greedy⟩
          · simpa using bound
  cases path with
  | nil => simp at hfirst
  | cons first tail =>
    have eq : first = 0 := by simpa using hfirst
    subst first
    exact extend tail 0 0 le_rfl (Nat.zero_le _) hlast hpath

private theorem registers_aa_bound (n i j : ℕ) (p : List Step) :
    (registers n i j p).1 ≤ 2 * n - j := by
  induction p generalizing i j with
  | nil => simp [registers]
  | cons s p ih =>
    cases s with
    | h => exact ih _ _
    | v =>
      have h := ih i (j + 1)
      exact h.trans (by omega)
    | d =>
      have h := ih (i + 1) (j + 1)
      simp only [registers]
      split <;> omega

private theorem registers_ww_bound (n i j : ℕ) (p : List Step) :
    (registers n i j p).2 ≤ n - i := by
  induction p generalizing i j with
  | nil => simp [registers]
  | cons s p ih =>
    cases s with
    | v => exact ih _ _
    | h =>
      have h := ih (i + 1) j
      exact h.trans (by omega)
    | d =>
      have h := ih (i + 1) (j + 1)
      simp only [registers]
      split <;> omega

private theorem registers_disjoint (n i j : ℕ) (p : List Step) :
    (registers n i j p).1 = 0 ∨ (registers n i j p).2 = 0 := by
  induction p generalizing i j with
  | nil => simp [registers]
  | cons s p ih =>
    cases s with
    | h => exact ih _ _
    | v => exact ih _ _
    | d =>
      simp only [registers]
      have h₁ := registers_aa_bound n (i + 1) (j + 1) p
      have h₂ := registers_ww_bound n (i + 1) (j + 1) p
      rcases ih (i + 1) (j + 1) with h | h <;> split_ifs <;> omega

private theorem registers_append (n i j : ℕ) (a b : List Step) :
    registers n i j (a ++ b) =
      ((registers n i j a).1 + (registers n (i + offsetX a) (j + offsetY a) b).1,
       (registers n i j a).2 + (registers n (i + offsetX a) (j + offsetY a) b).2) := by
  induction a generalizing i j with
  | nil => simp [registers, offsetX, offsetY]
  | cons s a ih =>
    cases s <;> simp [registers, ih, offsetX, offsetY, stepX, stepY, Nat.add_assoc]
    all_goals omega

private theorem edit_registers (n i j : ℕ) {a b : List Step} (edit : PairEdit a b) :
    offsetX a = offsetX b ∧ offsetY a = offsetY b ∧
      ((registers n i j a).2 = 0 → 0 < (registers n i j b).2 → (registers n i j a).1 = 0) := by
  cases edit <;> simp [offsetX, offsetY, stepX, stepY, registers] <;> split_ifs <;> omega

/-- Section 4, every one-step exit from the basin starts in the gate. -/
theorem gate_necessary (n : ℕ) {x y : Route n} (hlocal : PairNeighbor x.val y.val)
    (hx : ww n x.val = 0) (hy : 0 < ww n y.val) :
    aa n x.val = 0 := by
  obtain ⟨pre, a, b, post, left, right, edit⟩ := hlocal
  have info := edit_registers n (offsetX pre) (offsetY pre) edit
  have noBoth := registers_disjoint n 0 0 y.val
  have noAA := noBoth.resolve_right (Nat.ne_of_gt hy)
  simp only [ww, left, right, registers_append, zero_add] at hx hy
  simp only [right, registers_append, zero_add] at noAA
  simp only [aa, left, registers_append, zero_add]
  have endX : offsetX (pre ++ a) = offsetX (pre ++ b) := by
    simpa only [offsetX, List.map_append, List.sum_append] using
      congrArg (fun k => offsetX pre + k) info.1
  have endY : offsetY (pre ++ a) = offsetY (pre ++ b) := by
    simpa only [offsetY, List.map_append, List.sum_append] using
      congrArg (fun k => offsetY pre + k) info.2.1
  rw [endX, endY] at hx ⊢
  have old : (registers n (offsetX pre) (offsetY pre) a).2 = 0 := by omega
  have new : 0 < (registers n (offsetX pre) (offsetY pre) b).2 := by omega
  have gate := info.2.2 old new
  omega

/-- Theorem 4, every swap with the indicated spacing has constant acceptance. -/
theorem pointwise_swap (n : ℕ) {x y : Route n} {β γ : ℝ}
    (hn : 0 < n) (hβγ : β ≤ γ) (hstep : γ - β ≤ 1 / (23 * (n : ℝ))) :
    Real.exp (-1) ≤ swapAccept β γ (pamCost n x.val) (pamCost n y.val) := by
  have span (z : List Step) : -5 * (n : ℝ) ≤ pamCost n z ∧ pamCost n z ≤ 18 * (n : ℝ) := by
    have a_bound : (aa n z : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (show aa n z ≤ 2 * n from registers_aa_bound n 0 0 z)
    have w_bound : (ww n z : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show ww n z ≤ n from registers_ww_bound n 0 0 z)
    have a_nonneg : 0 ≤ (aa n z : ℝ) := by positivity
    have w_nonneg : 0 ≤ (ww n z : ℝ) := by positivity
    rcases registers_disjoint n 0 0 z with gone | gone
    · have eq : (aa n z : ℝ) = 0 := by exact_mod_cast gone
      unfold pamCost
      constructor <;> linarith
    · have eq : (ww n z : ℝ) = 0 := by exact_mod_cast gone
      unfold pamCost
      constructor <;> linarith
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have ex : pamCost n y.val - pamCost n x.val ≥ - (23 * (n : ℝ)) := by
    linarith [(span y.val).1, (span x.val).2]
  have step : (γ - β) * (23 * (n : ℝ)) ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 23 * (n : ℝ))).mp hstep
    linarith
  unfold swapAccept
  apply le_min (Real.exp_le_one_iff.mpr (by norm_num))
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left ex (sub_nonneg.mpr hβγ)
  linarith

end PolymerTempering
