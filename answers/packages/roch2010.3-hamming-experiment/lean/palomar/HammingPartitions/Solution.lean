module

public import HammingPartitions.Results

@[expose] public noncomputable section

open HammingPartitions

namespace HammingPartitionsChallenge

variable {m n k r : ℕ}

theorem hamming_identifies_partitions (x : Alignment n k r)
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hx : good x) : identified x := by
  exact HammingPartitions.hamming_identifies_partitions x hk hr hx

theorem local_obstruction (v : Coefficient k r) (hk : 1 ≤ k)
    (hv : ¬ ∀ w, bit (ev v w)) :
    ∃ s t : Fin k, ∀ w : Word k r, ∃ w', outside s t w' = outside s t w ∧ ¬ bit (ev v w') := by
  exact HammingPartitions.local_obstruction v hk hv

theorem test_bound (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hs : spread p order γ)
    (i : Fin m) (z : Alignment m k r) (v : Coefficient k r) (hk : 1 ≤ k)
    (hv : ¬ ∀ w, bit (ev v w)) :
    mass p (fun x => history order i.val z x ∧ bit (ev v (x (order i)))) ≤
      (1 - γ) * mass p (history order i.val z) := by
  exact HammingPartitions.test_bound p hp order γ hs i z v hk hv

theorem orbit_likelihood (p : Alignment n k r → ℝ) (hp : orbitInvariant p)
    (x : Alignment n k r) (hx : identified x) :
    mass p (fun y => hamming x = hamming y) =
      mass (fun _ => 1) (fun y => sameOrbit x y) * p x := by
  exact HammingPartitions.orbit_likelihood p hp x hx

theorem hamming_risk_transfer (n k r : ℕ) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
      ∀ p : Alignment n k r → ℝ, law p → orbitInvariant p →
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ mass p (fun x => ¬ identified x) := by
  exact HammingPartitions.hamming_risk_transfer n k r hr

theorem randomized_span_rigidity (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hs : spread p order γ) (hk : 1 ≤ k) :
    mass p (fun x => ¬ good x) ≤ errorBound m k r γ := by
  exact HammingPartitions.randomized_span_rigidity p hp order γ hγ h1 hs hk

theorem hamming_decoder_probability (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hs : spread p order γ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    mass p (fun x => ¬ identified x) ≤ errorBound m k r γ := by
  exact HammingPartitions.hamming_decoder_probability p hp order γ hγ h1 hs hk hr

theorem hamming_experiment (n k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
      ∀ p : Alignment n k r → ℝ, law p → orbitInvariant p →
      ∀ (m : ℕ) (order : Fin m → Fin n) (γ : ℝ), 0 < γ → γ ≤ 1 → spread p order γ →
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ errorBound m k r γ := by
  exact HammingPartitions.hamming_experiment n k r hk hr

end HammingPartitionsChallenge
