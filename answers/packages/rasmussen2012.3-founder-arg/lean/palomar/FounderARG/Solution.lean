import FounderARG.Core

open scoped BigOperators Topology
open Filter

namespace FounderARG

noncomputable section

variable {p l : ℕ} {S : Type*} [DecidableEq S] [Fintype S]

theorem ancestry_mass_bound {xs ys : List (Carrier p l)}
    (h : AncestryStep xs ys) : mass ys ≤ mass xs := by
  sorry

theorem kingman_merger_rate (xs : List (Carrier p l)) (e : Fin p) (rate : ℝ) :
    pairRate xs e rate = (Nat.choose (mergeable e xs) 2 : ℝ) * rate := by
  sorry

theorem next_normalizes (K : Matrix S S ℝ) (rest : List (Matrix S S ℝ))
    (h : S → ℝ) (x : S) (hp : 0 < continuation (K :: rest) h x) :
    ∑ y, conditionalNext K rest h x y = 1 := by
  sorry

theorem truncation_bound (slices : List (Slice S × ℕ)) (x z : S) :
    let h := continuation (slices.map (fun sm => kernel sm.1)) (terminal z) x
    let hCut := continuation (slices.map (fun sm => truncated sm.1 sm.2)) (terminal z) x
    let eps := (slices.map (fun sm => tail sm.1 sm.2)).sum
    0 ≤ h - hCut ∧ h - hCut ≤ eps ∧
      (0 < hCut → (h - hCut) / h ≤ min 1 (eps / h)) := by
  sorry

theorem two_site_marginal_shift (c r u : ℝ) (hc : 0 < c) (hr : 0 < r)
    (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun t => (marginalCDF c r t u - kingmanCDF c t u) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (r * u * (1-u) / 2)) := by
  sorry

end
end FounderARG
