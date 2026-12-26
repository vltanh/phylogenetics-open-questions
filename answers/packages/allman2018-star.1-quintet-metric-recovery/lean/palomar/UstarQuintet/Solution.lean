import UstarQuintet.Main

namespace UstarQuintetChallenge

open UstarQuintet

/-- Theorem 1. -/
theorem recover_ustar (q : Data) (hq : total q = 2) :
    recoverSplits (ustar q) = q := by
  exact UstarQuintet.recover_ustar q hq

/-- Theorem 1. -/
theorem ustar_injective (q q' : Data) (hq : total q = 2) (hq' : total q' = 2)
    (h : ustar q = ustar q') : q = q' := by
  exact UstarQuintet.ustar_injective q q' hq hq' h

/-- Theorem 1. -/
theorem recover_lipschitz (ε : ℝ) (d d' : Data) (h : Within ε d d') :
    Within (3*ε/2) (recoverSplits d) (recoverSplits d') := by
  exact UstarQuintet.recover_lipschitz ε d d' h

/-- Theorem 1. -/
theorem recover_weighted_gene_distances (w : Fin 15 → ℝ) (hw : ∑ t, w t = 1) :
    recoverSplits (weightedData w geneDistances) = weightedData w geneSplits := by
  exact UstarQuintet.recover_weighted_gene_distances w hw

/-- Theorem 2(a). -/
theorem caterpillar_inverse (p : Parameters) (hx : p.x ≠ 0) (hy : p.y ≠ 0) :
    catX (caterpillar p) = p.x ∧ catY (caterpillar p) = p.y ∧
    catZ6 (caterpillar p) = p.z^6 := by
  exact UstarQuintet.caterpillar_inverse p hx hy

/-- Theorem 2(b). -/
theorem balanced_inverse (p : Parameters)
    (hx : p.x ≠ 0) (hy : p.y ≠ 0) (hz : p.z ≠ 0) :
    balX (balanced p) = p.x ∧ balY2 (balanced p) = p.y^2 ∧
    balZ2 (balanced p) = p.z^2 := by
  exact UstarQuintet.balanced_inverse p hx hy hz

/-- Theorem 2(c). -/
theorem pseudo_inverse (p : Parameters) (hx : 0 < p.x) (hy : 0 < p.y) :
    pcX (pseudo p) = p.x ∧ pcY (pseudo p) = p.y ∧
    pcZ6 (pseudo p) = p.z^6 := by
  exact UstarQuintet.pseudo_inverse p hx hy

/-- Theorem 2, logarithmic conversion. -/
theorem length_from_power (t : ℝ) (k : ℕ) (hk : k ≠ 0) :
    -Real.log ((Real.exp (-t))^k) / (k : ℝ) = t := by
  exact UstarQuintet.length_from_power t k hk

/-- Proposition 3, caterpillar. -/
theorem caterpillar_three_identifies (p q : Parameters) (hp : Positive p) (hq : Positive q)
    (h0 : caterpillar p 0 = caterpillar q 0)
    (h1 : caterpillar p 1 = caterpillar q 1)
    (h7 : caterpillar p 7 = caterpillar q 7) : p = q := by
  exact UstarQuintet.caterpillar_three_identifies p q hp hq h0 h1 h7

/-- Proposition 3, balanced. -/
theorem balanced_three_identifies (p q : Parameters) (hp : Positive p) (hq : Positive q)
    (h0 : balanced p 0 = balanced q 0)
    (h1 : balanced p 1 = balanced q 1)
    (h2 : balanced p 2 = balanced q 2) : p = q := by
  exact UstarQuintet.balanced_three_identifies p q hp hq h0 h1 h2

/-- Proposition 3, pseudocaterpillar. -/
theorem pseudo_three_identifies (p q : Parameters) (hp : Positive p) (hq : Positive q)
    (h0 : pseudo p 0 = pseudo q 0)
    (h2 : pseudo p 2 = pseudo q 2)
    (h9 : pseudo p 9 = pseudo q 9) : p = q := by
  exact UstarQuintet.pseudo_three_identifies p q hp hq h0 h2 h9

/-- Proposition 4. -/
theorem model_signature (r : Root) (p : Parameters) (hp : Positive p) :
    RootSignature r (model r p) := by
  exact UstarQuintet.model_signature r p hp

/-- Proposition 4. -/
theorem signature_unique (r s : Root) (q : Data)
    (hr : RootSignature r q) (hs : RootSignature s q) : r = s := by
  exact UstarQuintet.signature_unique r s q hr hs

/-- Theorem 5. -/
theorem metric_identifiable (r s : Root) (p q : Parameters)
    (hp : Positive p) (hq : Positive q)
    (h : ustar (model r p) = ustar (model s q)) : r = s ∧ p = q := by
  exact UstarQuintet.metric_identifiable r s p q hp hq h

/-- Proposition 6. -/
theorem signal_distance_formulas (d : Data) :
    leftSignal (recoverSplits d) = (d 2 + d 3 - d 5 - d 6)/2 ∧
    rightSignal (recoverSplits d) = (d 2 + d 5 - d 3 - d 6)/2 ∧
    middleSignal (recoverSplits d) = (3*d 0 + d 1 + d 4 - d 7 - d 8 - 3*d 9)/2 := by
  exact UstarQuintet.signal_distance_formulas d

/-- Proposition 6. -/
theorem signal_distance_bounds (ε : ℝ) (d d' : Data) (h : Within ε d d') :
    |leftSignal (recoverSplits d) - leftSignal (recoverSplits d')| ≤ 2*ε ∧
    |rightSignal (recoverSplits d) - rightSignal (recoverSplits d')| ≤ 2*ε ∧
    |middleSignal (recoverSplits d) - middleSignal (recoverSplits d')| ≤ 5*ε := by
  exact UstarQuintet.signal_distance_bounds ε d d' h

/-- Proposition 7, literal tree validity. -/
theorem witness_labels :
    (∀ t : Fin 3, (firstLaw t).labels.Perm [0,1,2,3,4]) ∧
    (∀ t : Fin 3, (secondLaw t).labels.Perm [0,1,2,3,4]) := by
  exact UstarQuintet.witness_labels

/-- Proposition 7, equal distances. -/
theorem six_taxon_equal_distances :
    ∀ a b : Fin 6, distanceSum firstLaw a b = distanceSum secondLaw a b := by
  exact UstarQuintet.six_taxon_equal_distances

/-- Proposition 7, different split probabilities. -/
theorem six_taxon_different_splits :
    cherry13Count firstLaw = 1 ∧ cherry13Count secondLaw = 0 := by
  exact UstarQuintet.six_taxon_different_splits

end UstarQuintetChallenge
