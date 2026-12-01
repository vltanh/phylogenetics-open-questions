module

public import AstralRatio.SmallCharts
public import AstralRatio.Arithmetic

@[expose] public section

namespace AstralRatio

/-- A choice of r leaves from an n-leaf block. -/
abbrev Pick (n r : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard r)

theorem card_pick (n r : ℕ) : Fintype.card (Pick n r) = n.choose r := by
  simp [Pick, Finset.card_powersetCard]

/-- A quartet support is specified by its four block choices. This is the
    usual four-element-subset model, written in disjoint-block coordinates. -/
abbrev CountVector := Fin 5 × Fin 5 × Fin 5 × Fin 5

def countTotal (v : CountVector) : ℕ :=
  v.1.val + v.2.1.val + v.2.2.1.val + v.2.2.2.val

abbrev Distribution := {v : CountVector // countTotal v = 4}

abbrev SupportFiber (k H M : ℕ) (v : Distribution) :=
  Pick k v.1.1.val × Pick H v.1.2.1.val ×
    Pick M v.1.2.2.1.val × Pick M v.1.2.2.2.val

abbrev Support (k H M : ℕ) := Σ v : Distribution, SupportFiber k H M v

theorem fiber_card (k H M : ℕ) (v : Distribution) :
    Fintype.card (SupportFiber k H M v) =
      (k.choose v.1.1.val) * (H.choose v.1.2.1.val) *
        (M.choose v.1.2.2.1.val) * (M.choose v.1.2.2.2.val) := by
  simp [SupportFiber, Fintype.card_prod, card_pick]
  ring

def supportErrors (k H M : ℕ) (q : Support k H M) : ℕ :=
  distributionErrors q.1.1.1.val q.1.1.2.1.val q.1.1.2.2.1.val q.1.1.2.2.2.val

theorem support_errors_le_two (k H M : ℕ) (q : Support k H M) :
    supportErrors k H M q ≤ 2 := by
  apply errors_at_most_two
  exact q.1.2

def supportKind (k H M : ℕ) (q : Support k H M) : SiteKind :=
  if supportErrors k H M q = 0 then .fixed else
  if supportErrors k H M q = 1 then .single else .double

theorem support_kind_errors (k H M : ℕ) (q : Support k H M) :
    errorCount (supportKind k H M q) = (supportErrors k H M q : ℚ) := by
  have hb := support_errors_le_two k H M q
  unfold supportKind
  split_ifs with h0 h1
  · simp [errorCount, h0]
  · simp [errorCount, h1]
  · have h2 : supportErrors k H M q = 2 := by omega
    simp [errorCount, h2]

/-- The finite block-distribution sum, with all 35 possible distributions
    represented inside the fixed 5^4 box. Coefficients are exact cardinalities. -/
def distributionSum (k H M : ℕ) : ℚ :=
  ∑ p : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
    if p.val + b.val + c.val + d.val = 4 then
      (distributionErrors p.val b.val c.val d.val : ℚ) *
        (k.choose p.val : ℚ) * (H.choose b.val : ℚ) *
        (M.choose c.val : ℚ) * (M.choose d.val : ℚ)
    else 0

theorem distribution_sum_formula (k H M : ℕ) :
    distributionSum k H M = instanceOpt k H M := by
  norm_num [distributionSum, distributionErrors, Fin.sum_univ_succ,
    Nat.choose_zero_right, Nat.choose_one_right]
  unfold instanceOpt
  simp_rw [choose_two_cast]
  ring

/-- Sum over all four block subsets, not a sampling calculation. -/
theorem support_baseline (k H M : ℕ) :
    baselineCost (supportKind k H M) = instanceOpt k H M := by
  classical
  unfold baselineCost
  simp_rw [support_kind_errors]
  rw [Fintype.sum_sigma]
  simp only [supportErrors, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [fiber_card]
  push_cast
  have hcoords : (∑ v : Distribution,
      ((k.choose v.1.1.val : ℚ) * (H.choose v.1.2.1.val : ℚ) *
        (M.choose v.1.2.2.1.val : ℚ) * (M.choose v.1.2.2.2.val : ℚ)) *
          (distributionErrors v.1.1.val v.1.2.1.val v.1.2.2.1.val v.1.2.2.2.val : ℚ))
      = distributionSum k H M := by
    let F : CountVector → ℚ := fun v =>
      ((k.choose v.1.val : ℚ) * (H.choose v.2.1.val : ℚ) *
        (M.choose v.2.2.1.val : ℚ) * (M.choose v.2.2.2.val : ℚ)) *
        (distributionErrors v.1.val v.2.1.val v.2.2.1.val v.2.2.2.val : ℚ)
    change (∑ v : {v : CountVector // countTotal v = 4}, F v.1) = _
    rw [← Finset.sum_subtype
      (Finset.univ.filter (fun v : CountVector => countTotal v = 4))
      (fun v => by simp) F, Finset.sum_filter]
    simp only [Fintype.sum_prod_type]
    simp [distributionSum, F, countTotal, mul_assoc, mul_comm, mul_left_comm]
  rw [hcoords, distribution_sum_formula]

/-- For a fixed moved leaf there are H M² stationary-partner supports and
    (k−1) M² other-movable-partner supports. These product types are the exact
    coordinates forced by its crossing split. -/
abbrev ForcedSingle (H M : ℕ) := Fin H × Fin M × Fin M
abbrev ForcedDouble (k M : ℕ) (i : Fin k) := {j : Fin k // j ≠ i} × Fin M × Fin M

theorem forced_single_card (H M : ℕ) :
    Fintype.card (ForcedSingle H M) = H * M^2 := by
  simp [ForcedSingle, Fintype.card_prod, pow_two]

theorem forced_double_card (k M : ℕ) (i : Fin k) :
    Fintype.card (ForcedDouble k M i) = (k - 1) * M^2 := by
  have hc : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
    classical
    simpa using Fintype.card_subtype_compl (p := fun j : Fin k => j = i)
  simp [ForcedDouble, Fintype.card_prod, hc, pow_two]

end AstralRatio
