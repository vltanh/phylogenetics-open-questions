module
public import FounderARG.Main

public section

namespace FounderARGChallenge
open FounderARG FounderARG.TwoSites
open scoped BigOperators

variable {p l : ℕ} {S : Type*} [DecidableEq S] [Fintype S]

theorem ancestry_mass_bound {crossovers : Bool} {xs ys : List (Carrier p l)}
    (h : AncestryStep crossovers xs ys) : mass ys ≤ mass xs := by
  exact FounderARG.ancestry_mass_bound h

theorem ancestry_preserves_site_union {crossovers : Bool} {xs ys : List (Carrier p l)}
    (h : AncestryStep crossovers xs ys) (site : Fin l) :
    visible xs site ↔ visible ys site := by
  exact FounderARG.ancestry_preserves_site_union h site

theorem kingman_merger_rate (xs : List (Carrier p l)) (e : Fin p) (rate : ℝ) :
    pairRate xs e rate = (Nat.choose (mergeable e xs) 2 : ℝ) * rate := by
  exact FounderARG.kingman_merger_rate xs e rate

theorem zero_crossover_full_masks {xs ys : List (Carrier p l)}
    (h : AncestryStep false xs ys) (hfull : ∀ x ∈ xs, x.sites = Finset.univ) :
    ys.length + 1 = xs.length ∧ ∀ y ∈ ys, y.sites = Finset.univ := by
  exact FounderARG.zero_crossover_full_masks h hfull

omit [DecidableEq S] in
theorem next_normalizes (K : Matrix S S ℝ) (rest : List (Matrix S S ℝ))
    (h : S → ℝ) (x : S) (hp : 0 < continuation (K :: rest) h x) :
    ∑ y, conditionalNext K rest h x y = 1 := by
  exact FounderARG.next_normalizes K rest h x hp

theorem positive_founder_path (ks : List (Matrix S S ℝ)) (x z : S)
    (hn : ∀ K ∈ ks, ∀ i j, 0 ≤ K i j) (ys : List S)
    (hlen : ys.length = ks.length) (hz : ys.getLastD x = z)
    (hw : 0 < traceWeight ks x ys) :
    0 < continuation ks (terminal z) x := by
  exact FounderARG.positive_founder_path ks x z hn ys hlen hz hw

theorem conditional_trace_exact (ks : List (Matrix S S ℝ)) (x z : S)
    (hn : ∀ K ∈ ks, ∀ i j, 0 ≤ K i j) (ys : List S) (hlen : ys.length = ks.length)
    (hpos : 0 < continuation ks (terminal z) x) :
    conditionalTraceWeight (terminal z) ks x ys =
      traceWeight ks x ys * terminal z (ys.getLastD x) / continuation ks (terminal z) x := by
  exact FounderARG.conditional_trace_exact ks x z hn ys hlen hpos

theorem kernel_stochastic (sl : Slice S) : IsStochastic (kernel sl) := by
  exact FounderARG.kernel_stochastic sl

theorem truncation_bound (slices : List (Slice S × ℕ)) (x z : S) :
    let h := continuation (slices.map (fun sm => kernel sm.1)) (terminal z) x
    let hCut := continuation (slices.map (fun sm => truncated sm.1 sm.2)) (terminal z) x
    let eps := (slices.map (fun sm => tail sm.1 sm.2)).sum
    0 ≤ h - hCut ∧ h - hCut ≤ eps ∧
      (0 < hCut → (h - hCut) / h ≤ min 1 (eps / h)) := by
  exact FounderARG.truncation_bound slices x z

theorem two_site_generator_terms (c r : ℝ) :
    let Q : Matrix TwoSites TwoSites ℝ := Matrix.of (twoGenerator c r)
    Q ff f = c ∧ (Q * Q) ff f = -c * (c + 3*r) ∧
      (∑ x ∈ siteOneCoalesced, Q ff x * Q x f) = -(c*r) := by
  exact FounderARG.two_site_generator_terms c r

theorem two_site_ratio_coefficient (c r u : ℝ) (hc : 0 < c) :
    let Q : Matrix TwoSites TwoSites ℝ := Matrix.of (twoGenerator c r)
    let denom1 := Q ff f
    let denom2 := (Q * Q) ff f / 2
    let numer1 := u * denom1
    let numer2 := u^2 * denom2 + u*(1-u) * (∑ x ∈ siteOneCoalesced, Q ff x * Q x f)
    (numer2 - numer1 * denom2 / denom1) / denom1 - c*u*(1-u)/2 = r*u*(1-u)/2 := by
  exact FounderARG.two_site_ratio_coefficient c r u hc

end FounderARGChallenge
