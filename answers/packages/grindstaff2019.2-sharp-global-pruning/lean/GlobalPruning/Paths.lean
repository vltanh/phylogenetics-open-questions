import GlobalPruning.Linear

namespace GlobalPruning
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

 theorem Chain.length_nonneg {x y : Weight α} (p : Chain x y) : 0 ≤ p.length := by
  induction p with
  | nil => exact le_rfl
  | cons hx hy hxy p ih => exact add_nonneg dist_nonneg ih

 theorem Chain.ambient_le {x y : Weight α} (p : Chain x y) : dist x y ≤ p.length := by
  induction p with
  | nil => simp [Chain.length]
  | @cons x y z hx hy hxy p ih =>
    exact (dist_triangle x y z).trans (add_le_add_right ih _)

/-- Every tree pair admits the two-segment route through the star tree. -/
noncomputable def coneChain {x y : Weight α} (hx : IsTree x) (hy : IsTree y) : Chain x y :=
  .cons hx zero_isTree (sameOrthant_zero hx)
    (.cons zero_isTree hy ((sameOrthant_comm).mp (sameOrthant_zero hy)) (.nil y hy))

 theorem chainCosts_nonempty {x y : Weight α} (hx : IsTree x) (hy : IsTree y) :
    (Set.range (fun p : Chain x y => p.length)).Nonempty :=
  ⟨(coneChain hx hy).length, ⟨coneChain hx hy, rfl⟩⟩

 theorem chainCosts_bddBelow (x y : Weight α) :
    BddBelow (Set.range (fun p : Chain x y => p.length)) := by
  refine ⟨0, ?_⟩
  rintro r ⟨p, rfl⟩
  exact p.length_nonneg

 theorem bhv_le_length {x y : Weight α} (p : Chain x y) : bhv x y ≤ p.length :=
  csInf_le (chainCosts_bddBelow x y) ⟨p, rfl⟩

 theorem ambient_le_bhv {x y : Weight α} (hx : IsTree x) (hy : IsTree y) :
    dist x y ≤ bhv x y := by
  apply le_csInf (chainCosts_nonempty hx hy)
  rintro r ⟨p, rfl⟩
  exact p.ambient_le

 theorem bhv_nonnegative {x y : Weight α} (hx : IsTree x) (hy : IsTree y) :
    0 ≤ bhv x y := dist_nonneg.trans (ambient_le_bhv hx hy)

/-- Euclidean distances agree exactly with the intrinsic metric on an orthant. -/
 theorem bhv_sameOrthant {x y : Weight α} (hx : IsTree x) (hy : IsTree y)
    (hxy : SameOrthant x y) : bhv x y = dist x y := by
  apply le_antisymm
  · simpa [Chain.length] using
      bhv_le_length (Chain.cons hx hy hxy (Chain.nil y hy))
  · exact ambient_le_bhv hx hy

/-- Pruning is applied to every vertex, retaining every topology change. -/
noncomputable def Chain.pruned (L : Finset α) {x y : Weight α} (p : Chain x y) :
    Chain (prune L x) (prune L y) := by
  induction p with
  | nil x hx => exact .nil _ (prune_isTree L hx)
  | cons hx hy hxy p ih =>
    exact .cons (prune_isTree L hx) (prune_isTree L hy) (prune_sameOrthant L hxy) ih

/-- Uniform global path distortion, with no restriction on visited orthants. -/
 theorem Chain.pruned_length_le (L : Finset α) {x y : Weight α} (p : Chain x y) :
    (p.pruned L).length ≤ Real.sqrt (missing L + 1) * p.length := by
  induction p with
  | nil x hx => simp [Chain.pruned, Chain.length]
  | cons hx hy hxy p ih =>
    simpa only [Chain.pruned, Chain.length, mul_add] using
      add_le_add (prune_segment_le L hxy) ih

/-- Sharp universal Lipschitz constant for ordinary length-summing leaf pruning. -/
 theorem global_pruning_lipschitz (L : Finset α) {x y : Weight α}
    (hx : IsTree x) (hy : IsTree y) :
    bhv (prune L x) (prune L y) ≤ Real.sqrt (missing L + 1) * bhv x y := by
  have hc : 0 < Real.sqrt (missing L + 1 : ℝ) := by positivity
  have hdiv : bhv (prune L x) (prune L y) / Real.sqrt (missing L + 1) ≤ bhv x y := by
    apply le_csInf (chainCosts_nonempty hx hy)
    rintro r ⟨p, rfl⟩
    apply (div_le_iff₀ hc).mpr
    simpa only [mul_comm] using
      (bhv_le_length (p.pruned L)).trans (p.pruned_length_le L)
  simpa only [mul_comm] using (div_le_iff₀ hc).mp hdiv

/-- An immediately usable necessary bound for an extension pair. -/
 theorem fiber_distance_certificate (L : Finset α) {x y t u : Weight α}
    (hx : IsTree x) (hy : IsTree y) (hxt : prune L x = t) (hyu : prune L y = u) :
    bhv t u / Real.sqrt (missing L + 1) ≤ bhv x y := by
  have hc : 0 < Real.sqrt (missing L + 1 : ℝ) := by positivity
  apply (div_le_iff₀ hc).mpr
  simpa [hxt, hyu, mul_comm] using global_pruning_lipschitz L hx hy

 theorem coordinate_le_bhv {x y : Weight α} (hx : IsTree x) (hy : IsTree y)
    (s : Finset α) : |x s - y s| ≤ bhv x y := by
  have h : |x s - y s| ≤ dist x y := by
    simpa only [Real.dist_eq] using PiLp.dist_apply_le x y s
  exact h.trans (ambient_le_bhv hx hy)

end GlobalPruning
