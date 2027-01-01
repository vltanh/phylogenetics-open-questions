module

public import HammingPartitions.Tree
public import HammingPartitions.Product
public import HammingPartitions.Anchor

@[expose] public noncomputable section

open HammingPartitions

namespace HammingPartitionsChallenge

variable {m n e k r : ℕ}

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

theorem iid_experiment (q : Column n r → ℝ) (hq : law q) (hs : symmetric q)
    (k : ℕ) (order : Fin m → Fin n) (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hf : freshLaw q order δ) :
    law (iid k q) ∧ orbitInvariant (iid k q) ∧ spread (iid k q) order (δ ^ 2) := by
  exact HammingPartitions.iid_experiment q hq hs k order δ hδ h1 hf

theorem mask_independence (u : Fin e → ℝ) (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) :
    law (maskMass u) ∧
    ∀ (S : Finset (Fin e)) (f : Mask e → ℝ),
      (∀ b c : Mask e, (∀ a ∉ S, b a = c a) → f b = f c) →
      (∑ b, if (∀ a ∈ S, b a = false) then maskMass u b * f b else 0) =
        (∏ a ∈ S, (1 - u a)) * (∑ b, maskMass u b * f b) := by
  exact HammingPartitions.mask_independence u hu

theorem symmetric_tree (path : Paths n e) (u : Fin e → ℝ)
    (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) (hr : 2 ≤ r)
    (order : Fin m → Fin n) (τ : ℝ) (hf : freshPaths path u order τ) :
    law (columnLaw path u r) ∧ symmetric (columnLaw path u r) ∧
      freshLaw (columnLaw path u r) order (τ / r) := by
  exact HammingPartitions.symmetric_tree path u hu hr order τ hf

theorem tree_experiment (n k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
    ∀ (e : ℕ) (path : Paths n e) (u : Fin e → ℝ), (∀ a, u a ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (m : ℕ) (order : Fin m → Fin n) (τ : ℝ), 0 < τ → τ ≤ 1 →
      freshPaths path u order τ →
      let p := iid k (columnLaw path u r)
      law p ∧ mass p (fun x => ¬ identified x) ≤ errorBound m k r ((τ / r) ^ 2) ∧
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ errorBound m k r ((τ / r) ^ 2) := by
  exact HammingPartitions.tree_experiment n k r hk hr

theorem hard_prior {Θ X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (G : Θ → X → A → ℝ) (s : ℝ) (h : ¬ guarantee G s) :
    ∃ S : Finset Θ, ∃ π : S → ℝ, law π ∧
      ∀ g : X → A, (∑ θ : S, π θ * ∑ x, G θ x (g x)) < s := by
  exact HammingPartitions.hard_prior G s h

theorem amplify {Θ X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (G : Θ → X → A → ℝ) (hG : ∀ θ x a, 0 ≤ G θ x a)
    (M : ℕ) (s b : ℝ) (hs : 0 ≤ s) (hb : s ^ M < b)
    (hj : guarantee (parallelGame M G) b) : guarantee G s := by
  exact HammingPartitions.amplify G hG M s b hs hb hj

theorem anchor_simulation {n k r : ℕ} (p : Alignment n k r → ℝ)
    (hp : orbitInvariant p) (i : Fin n) (z : Word k r) (y : Alignment n k r) :
    mass p (fun x => anchorChange i z x = y) =
      if y i = z then (r : ℝ) ^ k * p y else 0 := by
  exact HammingPartitions.anchor_simulation p hp i z y

end HammingPartitionsChallenge
