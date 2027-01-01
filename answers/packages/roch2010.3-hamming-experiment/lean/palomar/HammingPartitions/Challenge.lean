module

public import Mathlib

/-! Finite experiments on words. A witness to spread is an order of some of the
observations. Neither the observed matrix nor the simulation kernel includes this order. -/

@[expose] public noncomputable section

namespace HammingPartitions

open Classical

variable {m n k r : ℕ}

abbrev Word (k r : ℕ) := Fin k → Fin r
abbrev Alignment (n k r : ℕ) := Fin n → Word k r
abbrev Counts (n : ℕ) := Fin n → Fin n → ℕ
abbrev Coefficient (k r : ℕ) := (Fin k × Fin r) → ℝ

def hamming (x : Alignment n k r) : Counts n :=
  fun i j => (Finset.univ.filter fun t => x i t ≠ x j t).card

def sameOrbit (x y : Alignment n k r) : Prop :=
  ∃ sites : Fin k ≃ Fin k, ∃ relabel : Fin k → (Fin r ≃ Fin r),
    ∀ i t, y i t = relabel t (x i (sites t))

def identified (x : Alignment n k r) : Prop :=
  ∀ y, hamming x = hamming y → sameOrbit x y

def orbitInvariant (p : Alignment n k r → ℝ) : Prop :=
  ∀ x y, sameOrbit x y → p x = p y

def ev (v : Coefficient k r) (w : Word k r) : ℝ := ∑ t, v (t, w t)

def bit (a : ℝ) : Prop := a = 0 ∨ a = 1

def good (x : Alignment n k r) : Prop :=
  ∀ v, (∀ i, bit (ev v (x i))) → ∀ w, bit (ev v w)

def mass {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (C : Ω → Prop) : ℝ :=
  ∑ x, if C x then p x else 0

def law {Ω : Type} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def history (order : Fin m → Fin n) (i : ℕ) (z : Alignment m k r)
    (x : Alignment n k r) : Prop := ∀ j : Fin m, j.val < i → x (order j) = z j

def outside (s t : Fin k) (w : Word k r) : Fin k → Option (Fin r) :=
  fun u => if u = s ∨ u = t then none else some (w u)

/-- Every completion at the selected positions, conditional on the history and
the complementary positions, has probability at least γ. -/
def spread (p : Alignment n k r → ℝ) (order : Fin m → Fin n) (γ : ℝ) : Prop :=
  ∀ (i : Fin m) (z : Alignment m k r) (s t : Fin k) (w : Word k r),
    γ * mass p (fun x => history order i.val z x ∧
      outside s t (x (order i)) = outside s t w) ≤
      mass p (fun x => history order i.val z x ∧ x (order i) = w)

def errorBound (m k r : ℕ) (γ : ℝ) : ℝ :=
  (4 / γ) ^ (k * r) * (1 - γ / 2) ^ m

def kernel (K : Counts n → Alignment n k r → ℝ) : Prop := ∀ h, law (K h)

def riskGap (p : Alignment n k r → ℝ) (K : Counts n → Alignment n k r → ℝ)
    (loss : Alignment n k r → ℝ) : ℝ :=
  |(∑ x, p x * (∑ y, K (hamming x) y * loss y)) - (∑ x, p x * loss x)|

end HammingPartitions

namespace HammingPartitions

open Classical

variable {m n e k r : ℕ}

abbrev Column (n r : ℕ) := Fin n → Fin r

def iid (k : ℕ) (q : Column n r → ℝ) (x : Alignment n k r) : ℝ :=
  ∏ t, q (fun i => x i t)

def symmetric (q : Column n r → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin r)) (x : Column n r), q (σ ∘ x) = q x

def past (order : Fin m → Fin n) (i : Fin m) (y : Column m r)
    (x : Column n r) : Prop := ∀ j, j < i → x (order j) = y j

def freshLaw (q : Column n r → ℝ) (order : Fin m → Fin n) (δ : ℝ) : Prop :=
  ∀ (i : Fin m) (y : Column m r) (a : Fin r),
    δ * mass q (past order i y) ≤
      mass q (fun x => past order i y x ∧ x (order i) = a)

abbrev Paths (n e : ℕ) := Fin n → List (Fin e)
abbrev Mask (e : ℕ) := Fin e → Bool
abbrev Colors (e r : ℕ) := Option (Fin e) → Fin r

def maskMass (u : Fin e → ℝ) (b : Mask e) : ℝ :=
  ∏ j, if b j then u j else 1 - u j

def origin (path : Paths n e) (b : Mask e) (i : Fin n) : Option (Fin e) :=
  (path i).find? b

def columnLaw (path : Paths n e) (u : Fin e → ℝ) (r : ℕ) (x : Column n r) : ℝ :=
  ∑ b, maskMass u b *
    mass (fun _ : Colors e r => (Fintype.card (Colors e r) : ℝ)⁻¹)
      (fun c => c ∘ origin path b = x)

/-- Each selected tip has an initial path segment disjoint from earlier paths.
It contains a refresh with probability at least τ. -/
def freshPaths (path : Paths n e) (u : Fin e → ℝ)
    (order : Fin m → Fin n) (τ : ℝ) : Prop :=
  ∀ i, ∃ A B : List (Fin e), path (order i) = A ++ B ∧
    (∀ j, j < i → ∀ a ∈ A, a ∉ path (order j)) ∧
      τ ≤ 1 - ∏ a ∈ A.toFinset, (1 - u a)

end HammingPartitions

namespace HammingPartitions

open Classical

variable {Θ X A : Type} [Fintype X] [Fintype A] {n k r : ℕ}

def guarantee (G : Θ → X → A → ℝ) (s : ℝ) : Prop :=
  ∃ d : (X → A) → ℝ, law d ∧
    ∀ θ, s ≤ ∑ g, d g * ∑ x, G θ x (g x)

def parallelGame (M : ℕ) (G : Θ → X → A → ℝ)
    (θ : Fin M → Θ) (x : Fin M → X) (a : Fin M → A) : ℝ :=
  ∏ i, G (θ i) (x i) (a i)

def anchorChange (i : Fin n) (z : Word k r) (x : Alignment n k r) : Alignment n k r :=
  fun j t => Equiv.swap (x i t) (z t) (x j t)

end HammingPartitions

open HammingPartitions

namespace HammingPartitionsChallenge

open Filter Topology

variable {m n e k r : ℕ}

theorem hamming_identifies_partitions (x : Alignment n k r)
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hx : good x) : identified x := by
  sorry

theorem local_obstruction (v : Coefficient k r) (hk : 1 ≤ k)
    (hv : ¬ ∀ w, bit (ev v w)) :
    ∃ s t : Fin k, ∀ w : Word k r, ∃ w', outside s t w' = outside s t w ∧ ¬ bit (ev v w') := by
  sorry

theorem test_bound (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hs : spread p order γ)
    (i : Fin m) (z : Alignment m k r) (v : Coefficient k r) (hk : 1 ≤ k)
    (hv : ¬ ∀ w, bit (ev v w)) :
    mass p (fun x => history order i.val z x ∧ bit (ev v (x (order i)))) ≤
      (1 - γ) * mass p (history order i.val z) := by
  sorry

theorem orbit_likelihood (p : Alignment n k r → ℝ) (hp : orbitInvariant p)
    (x : Alignment n k r) (hx : identified x) :
    mass p (fun y => hamming x = hamming y) =
      mass (fun _ => 1) (fun y => sameOrbit x y) * p x := by
  sorry

theorem hamming_risk_transfer (n k r : ℕ) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
      ∀ p : Alignment n k r → ℝ, law p → orbitInvariant p →
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ mass p (fun x => ¬ identified x) := by
  sorry

theorem randomized_span_rigidity (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hs : spread p order γ) (hk : 1 ≤ k) :
    mass p (fun x => ¬ good x) ≤ errorBound m k r γ := by
  sorry

theorem hamming_decoder_probability (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hs : spread p order γ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    mass p (fun x => ¬ identified x) ≤ errorBound m k r γ := by
  sorry

theorem hamming_experiment (n k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
      ∀ p : Alignment n k r → ℝ, law p → orbitInvariant p →
      ∀ (m : ℕ) (order : Fin m → Fin n) (γ : ℝ), 0 < γ → γ ≤ 1 → spread p order γ →
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ errorBound m k r γ := by
  sorry

theorem iid_experiment (q : Column n r → ℝ) (hq : law q) (hs : symmetric q)
    (k : ℕ) (order : Fin m → Fin n) (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hf : freshLaw q order δ) :
    law (iid k q) ∧ orbitInvariant (iid k q) ∧ spread (iid k q) order (δ ^ 2) := by
  sorry

theorem mask_independence (u : Fin e → ℝ) (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) :
    law (maskMass u) ∧
    ∀ (S : Finset (Fin e)) (f : Mask e → ℝ),
      (∀ b c : Mask e, (∀ a ∉ S, b a = c a) → f b = f c) →
      (∑ b, if (∀ a ∈ S, b a = false) then maskMass u b * f b else 0) =
        (∏ a ∈ S, (1 - u a)) * (∑ b, maskMass u b * f b) := by
  sorry

theorem symmetric_tree (path : Paths n e) (u : Fin e → ℝ)
    (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) (hr : 2 ≤ r)
    (order : Fin m → Fin n) (τ : ℝ) (hf : freshPaths path u order τ) :
    law (columnLaw path u r) ∧ symmetric (columnLaw path u r) ∧
      freshLaw (columnLaw path u r) order (τ / r) := by
  sorry

theorem tree_experiment (n k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
    ∀ (e : ℕ) (path : Paths n e) (u : Fin e → ℝ), (∀ a, u a ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (m : ℕ) (order : Fin m → Fin n) (τ : ℝ), 0 < τ → τ ≤ 1 →
      freshPaths path u order τ →
      let p := iid k (columnLaw path u r)
      law p ∧ mass p (fun x => ¬ identified x) ≤ errorBound m k r ((τ / r) ^ 2) ∧
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ errorBound m k r ((τ / r) ^ 2) := by
  sorry

theorem hard_prior {Θ X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (G : Θ → X → A → ℝ) (s : ℝ) (h : ¬ guarantee G s) :
    ∃ S : Finset Θ, ∃ π : S → ℝ, law π ∧
      ∀ g : X → A, (∑ θ : S, π θ * ∑ x, G θ x (g x)) < s := by
  sorry

theorem amplify {Θ X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (G : Θ → X → A → ℝ) (hG : ∀ θ x a, 0 ≤ G θ x a)
    (M : ℕ) (s b : ℝ) (hs : 0 ≤ s) (hb : s ^ M < b)
    (hj : guarantee (parallelGame M G) b) : guarantee G s := by
  sorry

theorem anchor_simulation {n k r : ℕ} (p : Alignment n k r → ℝ)
    (hp : orbitInvariant p) (i : Fin n) (z : Word k r) (y : Alignment n k r) :
    mass p (fun x => anchorChange i z x = y) =
      if y i = z then (r : ℝ) ^ k * p y else 0 := by
  sorry

theorem pendant_paths (path : Paths n e) (u : Fin e → ℝ)
    (leaf : Fin n → Fin e) (τ : ℝ)
    (hp : ∀ i, ∃ B, path i = leaf i :: B)
    (hl : ∀ i j, leaf i ∈ path j → i = j) (hu : ∀ i, τ ≤ u (leaf i)) :
    freshPaths path u id τ := by
  sorry

theorem parent_paths (path : Paths n e) (u : Fin e → ℝ)
    (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1)
    (leaf parent : Fin n → Fin e) (τ : ℝ) (d : ℕ)
    (hp : ∀ i, ∃ B, path i = leaf i :: parent i :: B)
    (hl : ∀ i j, leaf i ∈ path j → i = j)
    (ha : ∀ i j, parent i ∈ path j → parent i ≤ parent j)
    (hf : ∀ i, τ ≤ u (parent i))
    (hd : ∀ a, (Finset.univ.filter fun i => parent i = a).card ≤ d) :
    ∃ (m : ℕ) (order : Fin m → Fin n), n ≤ d * m ∧ freshPaths path u order τ := by
  sorry

theorem error_exponential (r : ℕ) (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hk : Tendsto (fun i => (k i : ℝ) / (m i : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ i in atTop, errorBound (m i) (k i) r γ ≤ Real.exp (-(γ / 4 * m i))) ∧
      Tendsto (fun i => errorBound (m i) (k i) r γ) atTop (𝓝 0) := by
  sorry

theorem scaffold_length (M : ℕ) (hM : 3 ≤ M) (c c' : ℝ) (hc : 0 < c) (h : c < c') :
    ∀ᶠ n : ℕ in atTop,
      ⌈c * Real.log (M * ((n - 1 : ℕ) : ℝ))⌉₊ ≤ ⌈c' * Real.log n⌉₊ := by
  sorry

theorem confidence_amplification
    {Θ A : ℕ → Type} {X : ℕ → ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    [∀ n k, Fintype (X n k)]
    (G : ∀ n k, Θ n → X n k → A n → ℝ) (hG : ∀ n k θ x a, 0 ≤ G n k θ x a)
    (attach : ∀ n M k k' b, 4 ≤ n → 3 ≤ M → k ≤ k' →
      guarantee (G (M * (n - 1)) k) b → guarantee (parallelGame M (G n k')) b)
    (c c' b : ℝ) (hc : 0 < c) (h : c < c') (hb : 0 < b)
    (hbig : ∀ᶠ n in atTop, guarantee (G n ⌈c * Real.log n⌉₊) b) :
    ∀ s : ℝ, 0 ≤ s → s < 1 → ∀ᶠ n in atTop, guarantee (G n ⌈c' * Real.log n⌉₊) s := by
  sorry

theorem internal_experiment (n k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
    ∀ (e : ℕ) (path : Paths n e) (u : Fin e → ℝ), (∀ a, u a ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (leaf parent : Fin n → Fin e) (τ : ℝ) (d : ℕ), 0 < τ → τ ≤ 1 → 0 < d →
      (∀ i, ∃ B, path i = leaf i :: parent i :: B) →
      (∀ i j, leaf i ∈ path j → i = j) →
      (∀ i j, parent i ∈ path j → parent i ≤ parent j) →
      (∀ i, τ ≤ u (parent i)) →
      (∀ a, (Finset.univ.filter fun i => parent i = a).card ≤ d) →
      let p := iid k (columnLaw path u r)
      law p ∧ mass p (fun x => ¬ identified x) ≤ errorBound (n / d) k r ((τ / r) ^ 2) ∧
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ errorBound (n / d) k r ((τ / r) ^ 2) := by
  sorry

end HammingPartitionsChallenge
