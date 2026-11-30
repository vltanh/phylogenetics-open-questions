import RFEnvelopes.Main

/-! Claimed draft proofs of the standalone Challenge statements. Source-reviewed,
uncompiled. The RF statements explicitly quantify over decomposition certificates. -/
namespace RFEnvelopesChallenge
open RFEnvelopes RFEnvelopes.Tree

-- BEGIN TARGET energy
 theorem energy {α : Type*} [DecidableEq α] (g s : Tree α) (h : SameTaxa g s) :
    intermediates s g + depthSum s g + 2 * g.size - 2 = s.sackin + equalEdges s g := by
  exact same_energy g s h
-- END TARGET energy

-- BEGIN TARGET component_bounds
 theorem component_bounds {α : Type*} [DecidableEq α] (c : Component α) :
    2 * intermediates c.species c.gene ≤ (c.gene.size : ℤ)^2 - c.gene.size - 2 ∧
    2 * crossings c.species c.gene ≤ (c.gene.size : ℤ)^2 - c.gene.size - 2 ∧
    2 * loss c.species c.gene ≤ (c.gene.size : ℤ)^2 + c.gene.size - 6 := by
  exact ⟨component_M_bound c, component_C_bound c, component_L_bound c⟩
-- END TARGET component_bounds

-- BEGIN TARGET component_equality
 theorem component_equality {α : Type*} [DecidableEq α] (c : Component α) :
    (2 * intermediates c.species c.gene = (c.gene.size : ℤ)^2 - c.gene.size - 2 ↔
      MaximalComponent c) ∧
    (2 * crossings c.species c.gene = (c.gene.size : ℤ)^2 - c.gene.size - 2 ↔
      MaximalComponent c) ∧
    (2 * loss c.species c.gene = (c.gene.size : ℤ)^2 + c.gene.size - 6 ↔
      MaximalComponent c) ∧
    (MaximalComponent c → doubleDup c.species c.gene = 0 ∧
      duplicates c.species c.gene = c.gene.size - 2 ∧
      oneDup c.species c.gene = c.gene.size - 2) := by
  exact ⟨component_M_eq_iff c, component_C_eq_iff c, component_L_eq_iff c,
    component_max_counts c⟩
-- END TARGET component_equality

-- BEGIN TARGET rf_bounds
 theorem rf_bounds {α : Type*} [DecidableEq α] (g s : Tree α)
    (d : RFDecomposition g s) :
    2 * intermediates s g ≤ (halfRF g s : ℤ) * (halfRF g s + 3) ∧
    2 * crossings s g ≤ (halfRF g s : ℤ) * (halfRF g s + 3) ∧
    2 * loss s g ≤ (halfRF g s : ℤ) * (halfRF g s + 5) := by
  exact rf_upper_bounds g s d
-- END TARGET rf_bounds

-- BEGIN TARGET rf_equality
 theorem rf_equality {α : Type*} [DecidableEq α] (g s : Tree α)
    (d : RFDecomposition g s) (hk : 0 < halfRF g s) :
    (2 * intermediates s g = (halfRF g s : ℤ) * (halfRF g s + 3) ↔ SingleMaximal g s d) ∧
    (2 * crossings s g = (halfRF g s : ℤ) * (halfRF g s + 3) ↔ SingleMaximal g s d) ∧
    (2 * loss s g = (halfRF g s : ℤ) * (halfRF g s + 5) ↔ SingleMaximal g s d) := by
  exact rf_upper_equality g s d hk
-- END TARGET rf_equality

-- BEGIN TARGET sharpness
 theorem sharpness (k m : ℕ) :
    SameTaxa (pad k m (markedComb (k+1) k)) (pad k m (comb (k+1))) ∧
    (pad k m (markedComb (k+1) k)).size = k+2+m ∧
    halfRF (pad k m (markedComb (k+1) k)) (pad k m (comb (k+1))) = k ∧
    2 * intermediates (pad k m (comb (k+1))) (pad k m (markedComb (k+1) k)) =
      (k : ℤ)*(k+3) ∧
    2 * crossings (pad k m (comb (k+1))) (pad k m (markedComb (k+1) k)) =
      (k : ℤ)*(k+3) ∧
    2 * loss (pad k m (comb (k+1))) (pad k m (markedComb (k+1) k)) =
      (k : ℤ)*(k+5) := by
  exact padded_upper_witness k m
-- END TARGET sharpness

-- BEGIN TARGET pendant
 theorem pendant (g s : Tree ℕ) (h : SameTaxa g s) (x : ℕ) (hx : x ∉ s.labels) :
    SameTaxa (fork (leaf x) g) (fork (leaf x) s) ∧
    intermediates (fork (leaf x) s) (fork (leaf x) g) = intermediates s g ∧
    crossings (fork (leaf x) s) (fork (leaf x) g) = crossings s g ∧
    loss (fork (leaf x) s) (fork (leaf x) g) = loss s g ∧
    halfRF (fork (leaf x) g) (fork (leaf x) s) = halfRF g s := by
  exact common_pendant_invariance g s h x hx
-- END TARGET pendant

end RFEnvelopesChallenge
