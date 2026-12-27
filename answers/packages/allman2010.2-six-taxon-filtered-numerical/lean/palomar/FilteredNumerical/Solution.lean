module

public import FilteredNumerical.Results

public section

namespace FilteredNumericalChallenge

open FilteredNumerical

/-- Lemma 1. The pivot is nonsingular and determines the target from its margins. -/
theorem edge_tube_completion {n m k : ℕ} (t : Tree n m) (p : Parameters m k)
    (ht : t.IsPhylo) (hp : p.admissible t) (S : Finset (Fin n)) (hS : t.edgeSide S)
    (hZ : 0 < retention (joint t p))
    (mask target : Pattern n k) (i j : Fin n) (hi : i ∈ S) (hj : j ∉ S) :
    let q := scaled (joint t p)
    let U := pivot q S mask i j
    U.det ≠ 0 ∧ q target = ∑ a : Fin k, ∑ b : Fin k,
      q (joinWords S target (overwrite mask j a)) * (U⁻¹) a b *
      q (joinWords S (overwrite mask i b) target) := by
  exact FilteredNumerical.edge_tube_completion t p ht hp S hS hZ mask target i j hi hj

/-- Theorem 2, scaled completion and normalization on the original tree. -/
theorem three_state_joint {m : ℕ} (t : Tree 6 m) (p p' : Parameters m 3)
    (ht : t.IsPhylo) (hp : p.admissible t) (hp' : p'.admissible t)
    (h : filtered (joint t p) = filtered (joint t p')) : joint t p = joint t p' := by
  exact FilteredNumerical.three_state_joint t p p' ht hp hp' h

/-- Theorem 2, numerical general-Markov conclusion at a fixed root. -/
theorem three_state_parameters {m : ℕ} (t : Tree 6 m) (p p' : Parameters m 3)
    (ht : t.IsPhylo) (hp : p.admissible t) (hp' : p'.admissible t)
    (h : filtered (joint t p) = filtered (joint t p')) : sameInternalLabels t p p' := by
  exact FilteredNumerical.three_state_parameters t p p' ht hp hp' h

/-- Theorem 2, positive finite three-state Mk fidelities on each edge. -/
theorem three_state_symmetric {m : ℕ} (t : Tree 6 m) (f g : Fin m → ℝ)
    (ht : t.IsPhylo)
    (hf : ∀ v, v ≠ t.root → 0 < f v ∧ f v < 1)
    (hg : ∀ v, v ≠ t.root → 0 < g v ∧ g v < 1)
    (h : filtered (joint t (symmetricParameters (k := 3) f)) =
      filtered (joint t (symmetricParameters (k := 3) g))) :
    ∀ v, v ≠ t.root → f v = g v := by
  exact FilteredNumerical.three_state_symmetric t f g ht hf hg h

/-- Theorem 3, admissibility, exact collisions and strictly ordered determinants. -/
theorem binary_star_fibre :
    (∀ r ∈ Set.Ioo (1/4 : ℝ) (1/2), (starFibre r).admissible sixStar) ∧
    (∀ r ∈ Set.Ioo (1/4 : ℝ) (1/2), ∀ s ∈ Set.Ioo (1/4 : ℝ) (1/2),
      filtered (joint sixStar (starFibre r)) = filtered (joint sixStar (starFibre s))) ∧
    (∀ i : Fin 6,
      StrictMonoOn (fun r => ((starFibre r).transition (sixStar.leaf i)).det)
        (Set.Ioo (1/4 : ℝ) (1/2))) ∧
    (∀ i : Fin 6, ∀ r ∈ Set.Ioo (1/4 : ℝ) (1/2),
      0 < ((starFibre r).transition (sixStar.leaf i)).det) ∧
    (∀ a : Fin 2, ContinuousOn (fun r => (starFibre r).rootWeight a)
      (Set.Ioo (1/4 : ℝ) (1/2))) ∧
    (∀ i : Fin 6, ∀ a b : Fin 2,
      ContinuousOn (fun r => (starFibre r).transition (sixStar.leaf i) a b)
        (Set.Ioo (1/4 : ℝ) (1/2))) := by
  exact FilteredNumerical.binary_star_fibre

/-- Theorem 4. The six pendant fidelities without an equality restriction are identified. -/
theorem binary_symmetric_star (f g : Fin 6 → ℝ)
    (hf : ∀ i, 0 < f i ∧ f i < 1) (hg : ∀ i, 0 < g i ∧ g i < 1)
    (h : filtered (joint sixStar (starSymmetric f)) =
      filtered (joint sixStar (starSymmetric g))) : f = g := by
  exact FilteredNumerical.binary_symmetric_star f g hf hg h

end FilteredNumericalChallenge
