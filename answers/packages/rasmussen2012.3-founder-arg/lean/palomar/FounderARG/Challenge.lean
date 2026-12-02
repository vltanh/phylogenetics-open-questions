import FounderARG.Core

open scoped BigOperators Topology
open Filter

namespace FounderARG

noncomputable section

variable {p l : ℕ} {S : Type*} [DecidableEq S] [Fintype S]

theorem ancestry_mass_bound {crossovers : Bool} {xs ys : List (Carrier p l)}
    (h : AncestryStep crossovers xs ys) : mass ys ≤ mass xs := by
  sorry

theorem kingman_merger_rate (xs : List (Carrier p l)) (e : Fin p) (rate : ℝ) :
    pairRate xs e rate = (Nat.choose (mergeable e xs) 2 : ℝ) * rate := by
  sorry

theorem next_normalizes (K : Matrix S S ℝ) (rest : List (Matrix S S ℝ))
    (h : S → ℝ) (x : S) (hp : 0 < continuation (K :: rest) h x) :
    ∑ y, conditionalNext K rest h x y = 1 := by
  sorry

theorem zero_crossover_full_masks {xs ys : List (Carrier p l)}
    (h : AncestryStep false xs ys) (hfull : ∀ x ∈ xs, x.sites = Finset.univ) :
    ys.length + 1 = xs.length ∧ ∀ y ∈ ys, y.sites = Finset.univ := by
  sorry

theorem positive_founder_path (ks : List (Matrix S S ℝ)) (x z : S)
    (hn : ∀ K ∈ ks, ∀ i j, 0 ≤ K i j) (ys : List S)
    (hlen : ys.length = ks.length) (hz : ys.getLastD x = z)
    (hw : 0 < traceWeight ks x ys) :
    0 < continuation ks (terminal z) x := by
  sorry

theorem conditional_trace_exact (ks : List (Matrix S S ℝ)) (x z : S)
    (hn : ∀ K ∈ ks, ∀ i j, 0 ≤ K i j) (ys : List S) (hlen : ys.length = ks.length)
    (hpos : 0 < continuation ks (terminal z) x) :
    conditionalTraceWeight (terminal z) ks x ys =
      traceWeight ks x ys * terminal z (ys.getLastD x) / continuation ks (terminal z) x := by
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
