module

public import QuartetLog.Defs

public section
namespace QuartetLog

theorem bad_resolved (xv yv xy : Rel) (h : ¬ realizable xv yv xy) :
    pivotPrediction xv yv ≠ none := by
  cases xv <;> cases yv <;> cases xy <;> revert h <;> decide

theorem mismatch_bad (xv yv xy p : Rel) (h : pivotPrediction xv yv = some p)
    (diff : p ≠ xy) : ¬ realizable xv yv xy := by
  cases xv <;> cases yv <;> cases xy <;> cases p <;> revert diff h <;> decide

theorem affordable_pivot {α : Type} (s : Finset α) (ne : s.Nonempty)
    (cost mass : α → ℚ) (h : ∑ v ∈ s, cost v ≤ 3 * ∑ v ∈ s, mass v) :
    ∃ v ∈ s, cost v ≤ 3 * mass v := by
  by_contra! hall
  obtain ⟨v₀, hv₀⟩ := ne
  have hlt : (∑ v ∈ s, 3 * mass v) < ∑ v ∈ s, cost v :=
    Finset.sum_lt_sum (fun v hv => (hall v hv).le) ⟨v₀, hv₀, hall v₀ hv₀⟩
  rw [← Finset.mul_sum] at hlt
  exact (not_lt_of_ge h) hlt

theorem cover_total {α : Type} (nodes : Finset α) (cost mass : α → ℚ)
    (h : ∀ i ∈ nodes, cost i ≤ 3 * mass i) :
    ∑ i ∈ nodes, cost i ≤ 3 * ∑ i ∈ nodes, mass i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

theorem mismatch_triangle {α : Type} [DecidableEq α] (x y z : α) :
    mismatch x z ≤ mismatch x y + mismatch y z := by
  unfold mismatch
  split_ifs <;> simp_all

theorem table_triangle {α β : Type} [DecidableEq β] (rows : Finset α)
    (f g h : α → β) : ∑ i ∈ rows, mismatch (f i) (h i) ≤
    (∑ i ∈ rows, mismatch (f i) (g i)) + ∑ i ∈ rows, mismatch (g i) (h i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => mismatch_triangle _ _ _)

theorem spine_by_comparisons (x y z : Nat) :
    spineRow (relation x y) (relation x z) (relation y z) = rowFromRanks x y z := by
  unfold spineRow rowFromRanks relation
  split_ifs <;> simp_all <;> omega

theorem forced_agreement (x y z a b c : Nat) (hxy : relation x y = relation a b)
    (hxz : relation x z = relation a c) (hyz : relation y z = relation b c) :
    rowFromRanks x y z = rowFromRanks a b c := by
  rw [← spine_by_comparisons, ← spine_by_comparisons, hxy, hxz, hyz]

theorem small_shape_balanced (t : Shape) (cap : Nat) (h : t.size ≤ cap) :
    t.balancedCount cap = t.size := by
  induction t with
  | leaf => rfl
  | fork l r ihl ihr =>
    change l.size + r.size ≤ cap at h
    have hl : l.size ≤ cap := by omega
    have hr : r.size ≤ cap := by omega
    simp [Shape.balancedCount, Shape.size, hl, hr, ihl hl, ihr hr]

theorem many_balanced (t : Shape) (cap : Nat) (large : cap < t.size)
    (upper : t.size ≤ 2 * cap + 1) : cap < t.balancedCount cap := by
  induction t with
  | leaf => exact large
  | fork l r ihl ihr =>
    change cap < l.size + r.size at large
    change l.size + r.size ≤ 2 * cap + 1 at upper
    by_cases hl : l.size ≤ cap
    · by_cases hr : r.size ≤ cap
      · simpa [Shape.balancedCount, hl, hr, small_shape_balanced l cap hl,
          small_shape_balanced r cap hr] using large
      · have hh := ihr (by omega) (by omega)
        simpa [Shape.balancedCount, hl, hr] using hh
    · have hr : r.size ≤ cap := by omega
      have hh := ihl (by omega) (by omega)
      simpa [Shape.balancedCount, hl, hr] using hh

theorem cheap_balanced {α : Type} (s : Finset α) (ne : s.Nonempty)
    (errors : α → ℚ) (m k : ℚ) (positive : 0 < m) (nonneg : 0 ≤ k)
    (large : 3*m ≤ 4*(s.card : ℚ)) (budget : ∑ r ∈ s, errors r ≤ 3*k) :
    ∃ r ∈ s, m * errors r ≤ 4*k := by
  by_contra! hall
  obtain ⟨r₀, hr₀⟩ := ne
  have lower : (∑ _r ∈ s, 4*k) < ∑ r ∈ s, m*errors r :=
    Finset.sum_lt_sum (fun r hr => (hall r hr).le) ⟨r₀, hr₀, hall r₀ hr₀⟩
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at lower
  nlinarith [mul_nonneg (sub_nonneg.mpr large) nonneg,
    mul_nonneg positive.le (sub_nonneg.mpr budget)]

theorem fit_radius (m k e d factor : ℚ) (hm : 0 ≤ m) (ha : 0 ≤ factor+1)
    (pivot : m*e ≤ 4*k) (fit : d ≤ (factor+1)*e) :
    m*d ≤ 4*(factor+1)*k := by
  nlinarith [mul_nonneg hm (sub_nonneg.mpr fit), mul_nonneg ha (sub_nonneg.mpr pivot)]

theorem small_square_sum {α : Type} (blocks : Finset α) (u : α → ℚ)
    (a : ℚ) (nonneg : ∀ i ∈ blocks, 0 ≤ u i) (maximum : ∀ i ∈ blocks, u i ≤ a) :
    (∑ i ∈ blocks, (u i)^2) ≤ a * ∑ i ∈ blocks, u i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  nlinarith [mul_nonneg (nonneg i hi) (sub_nonneg.mpr (maximum i hi))]

theorem packing_small (b a c d : ℚ) (bpos : 0 ≤ b) (small : 2*a ≤ b)
    (incidence : b*b-b*a ≤ 2*d) : c*(b-c) ≤ d := by
  nlinarith [mul_nonneg bpos (sub_nonneg.mpr small), sq_nonneg (b-2*c)]

theorem packing_large (b a c d : ℚ) (large : b ≤ 2*a) (cap : a ≤ c)
    (cross : a*(b-a) ≤ d) : c*(b-c) ≤ d := by
  have hh : 0 ≤ a+c-b := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr cap) hh]

theorem packing_gap (m b d : ℚ) (positive : 0 < m) (oversize : 7*m < 8*b)
    (packing : (3*m/4)*(b-3*m/4) ≤ d) : 3*m^2 < 32*d := by
  nlinarith [mul_pos positive (sub_pos.mpr oversize)]

theorem rejected_cost (m k d rows factor : ℚ) (hm : 0 < m)
    (packing : 3*m^2 < 32*d) (fit : m*d ≤ 4*(factor+1)*k)
    (table : 6*rows ≤ m^3) : 9*rows < 64*(factor+1)*k := by
  nlinarith [mul_pos hm (sub_pos.mpr packing)]

theorem fractional_charge (cost k : ℚ) (hk : 0 ≤ k)
    (cases' : cost ≤ (1+4*(3+1))*k ∨ 9*cost < 64*(3+1)*k) :
    cost ≤ 29*k := by
  rcases cases' with hg | hb <;> linarith

theorem integral_charge (cost k : ℚ) (hk : 0 ≤ k)
    (cases' : cost ≤ (1+4*(9+1))*k ∨ 9*cost < 64*(9+1)*k) :
    cost ≤ 72*k := by
  rcases cases' with hg | hb <;> linarith

theorem level_charging {α : Type} (nodes : Finset α) (cost errors : α → ℚ)
    (C k : ℚ) (hC : 0 ≤ C) (localBound : ∀ i ∈ nodes, cost i ≤ C*errors i)
    (budget : ∑ i ∈ nodes, errors i ≤ k) : ∑ i ∈ nodes, cost i ≤ C*k := by
  calc
    _ ≤ ∑ i ∈ nodes, C*errors i := Finset.sum_le_sum localBound
    _ = C*(∑ i ∈ nodes, errors i) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left budget hC

theorem rooted_charging (levels : Nat) (cost : Fin levels → ℚ) (C k : ℚ)
    (perLevel : ∀ i, cost i ≤ C*k) : ∑ i, cost i ≤ levels*(C*k) := by
  calc
    _ ≤ ∑ _i : Fin levels, C*k := Finset.sum_le_sum (fun i _ => perLevel i)
    _ = _ := by simp

theorem path_decay (sizes : Nat → ℚ) (shrink : ∀ i, 8*sizes (i+1) ≤ 7*sizes i)
    (d : Nat) : (8:ℚ)^d * sizes d ≤ (7:ℚ)^d * sizes 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      _ = (8:ℚ)^d * (8*sizes (d+1)) := by rw [pow_succ]; ring
      _ ≤ (8:ℚ)^d * (7*sizes d) := mul_le_mul_of_nonneg_left (shrink d) (by positivity)
      _ = 7*((8:ℚ)^d*sizes d) := by ring
      _ ≤ 7*((7:ℚ)^d*sizes 0) := by linarith
      _ = _ := by rw [pow_succ]; ring

theorem anchor_transfer (n k e f returned : ℚ) (size : 4 ≤ n) (hf : 0 ≤ f)
    (cheap : n*e ≤ 4*k) (loss : returned ≤ k+(n-3)*(1+f)*e) :
    n*returned ≤ (n+4*(n-3)*(1+f))*k := by
  have nc : 0 ≤ (n-3)*(1+f) := mul_nonneg (by linarith) (by linarith)
  calc
    _ ≤ n*(k+(n-3)*(1+f)*e) := mul_le_mul_of_nonneg_left loss (by linarith)
    _ = n*k+(n-3)*(1+f)*(n*e) := by ring
    _ ≤ n*k+(n-3)*(1+f)*(4*k) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left cheap nc) _
    _ = _ := by ring

theorem dense_reports (full baseline representative k f : ℚ) (hf : 0 ≤ f)
    (base : baseline ≤ k) (opt : representative ≤ k)
    (returned : full ≤ baseline+f*representative) : full ≤ (f+1)*k := by
  nlinarith [mul_nonneg hf (sub_nonneg.mpr opt)]

/-- The full comparison fitter on pair reports at an actual tree pivot. -/
theorem ordered_fit (n : Nat) (how : Method) (q : RootTable n) (valid : rootValid q)
    (X : Labels n) (r : Fin n) (outside : r ∉ X) (b : Blocks n) (hb : partitions b X) :
    let p := observed q r
    let fitted := fitBlocks how p X
    partitions fitted X ∧ orderCost p X fitted ≤ how.fitFactor * orderCost p X b := by
  sorry

/-- Theorem 1 on actual restricted complete rooted tables. The comparison
tree may be any binary tree carrying each label of X exactly once. -/
theorem rooted_algorithm (n : Nat) (how : Method) (q : RootTable n)
    (X : Labels n) (large : 1 ≤ X.card) (valid : ∀ s ⊆ X, s.card = 3 → q s ∈ s)
    (spare : Fin n) (ref : LTree n) (href : ref.on X) (fuel : Nat) (hFuel : X.card ≤ fuel) :
    let t := rootedSolve how q spare fuel X
    t.on X ∧ rootCost q X t ≤ how.localFactor * levelLimit X.card * rootCost q X ref := by
  sorry

/-- Theorem 1 on complete quartet tables. The displayed polynomial inequality
is the published G factor after multiplying by the positive denominator n. -/
theorem quartet_algorithm (n : Nat) (large : 4 ≤ n) (how : Method)
    (q : QuartetTable n) (valid : quartetValid q) (spare : Fin n)
    (ref : LTree n) (href : ref.on Finset.univ) :
    let t := quartetSolve how q spare
    t.on Finset.univ ∧ n * quartetCost q Finset.univ t ≤
      (n + 4*(n-3)*(1+how.localFactor*levelLimit (n-1))) * quartetCost q Finset.univ ref := by
  sorry

end QuartetLog
