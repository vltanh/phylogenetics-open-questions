module
public import QuartetApprox.Models
public import QuartetApprox.Trees
public import QuartetApprox.Charging
public section
namespace QuartetApprox

/-- Paper theorem 1, including a polynomial-time algorithm on complete inputs. -/
theorem anchored_approx (f : Nat → ℚ) (hf : ∀ n,1≤f n) (rooted : polyApprox 3 f) :
    polyApprox 4 (fun n => if n<4 then 1 else
      1+4*((n:ℚ)-3)*(1+f (n-1))/n) := by
  -- Use the rooted machine once per anchor. quartet_witness, cover_bound,
  -- low_anchor and transfer give the ratio; the machine simulation remains.
  sorry

/-- Paper lemma 2, stated on an actual labeled comparator tree, error profile
and the executable two-anchor prediction rule. -/
theorem good_backbone (m b : Nat) (hb : 2≤b) (hm : 2*b≤m) (t : Tree Nat)
    (valid : onLabels m t) (data : Profile) :
    ∃ A ⊆ Finset.range m, A.card=b ∧ ∃ B : Tree Nat,
      prune (fun x => decide (x∈A)) t=some B ∧
      (∀ e∈edgeNames B, ((Finset.range m \ A).filter (fun x => truePlace A x t=e)).card
        ≤ 4*((m+b-1)/b)) ∧
      m^2*((Finset.range m \ A).filter (fun x => predict data B x ≠ truePlace A x t)).card
        ≤ 12*b^2*score 3 m data t := by
  -- Construct the consecutive block sample in the DFS order. edge_interval,
  -- pair_samples and repair_sample give the numerical estimates.
  sorry

/-- Paper lemma 3, independence of the weighted losses in genuine decorated trees. -/
theorem weighted_decomposition (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (unique : (labels B).Nodup) (apart : Disjoint extra (clade B))
    (inEdges : ∀ x∈extra, loc x∈edgeNames B) (requests : List (Request Nat))
    (proper : ∀ r∈requests, [r.close₁,r.close₂,r.far].Nodup ∧
      ∀ x∈[r.close₁,r.close₂,r.far], x∈extra∪clade B) :
    ∃ (C : Nat) (objective : Finset Nat → List (Request (Option Nat))),
      ∀ U : Finset Nat → Tree (Option Nat),
      (∀ e∈edgeNames B,(labels (U e)).Perm
        (none::((extra.filter (fun x => loc x=e)).toList.map some))) →
      tripleLoss (install U B) requests =
        C + ((edgeNames B).map (fun e => tripleLoss (U e) (objective e))).sum := by
  -- Route each request once by its occupancy, folding subtree substitutions
  -- with substitution and edge_stability; see checks/trees.py.
  sorry

/-- Paper theorem 4, all fixed positive linear coefficients in the rooted problem. -/
theorem dense_rooted (ε : ℚ) (pos : 0<ε) :
    polyApprox 3 (fun m => max 1 (ε*m)) := by
  -- Enumerate the backbone placements promised by good_backbone; accumulate
  -- weighted_decomposition using the proven chain_charge and local_sum bounds.
  sorry

/-- Paper theorem 5, with a deterministic uniform machine for each coefficient. -/
theorem quartet_linear (c : ℚ) (pos : 0<c) :
    polyApprox 4 (fun n => max 1 (c*n)) := by
  -- Apply anchored_approx to dense_rooted (c/8). For the finitely many small
  -- inputs, choose exact enumeration. literal_factor is the published n case.
  sorry

end QuartetApprox
