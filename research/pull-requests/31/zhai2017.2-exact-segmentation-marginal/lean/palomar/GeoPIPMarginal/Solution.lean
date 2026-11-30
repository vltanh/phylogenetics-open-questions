import GeoPIPMarginal.Main

namespace GeoPIPMarginalChallenge

-- BEGIN COPIED DEFINITIONS

open scoped BigOperators

abbrev Code := ℕ × List (ℕ × ℕ)

/-- A positive length is stored one less than its actual value. -/
def decodeTail : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (a, r) :: xs => (a + 1) :: (List.replicate r 0 ++ decodeTail xs)

/-- The initial zero run, then positive blocks and their following zero runs. -/
def decode (c : Code) : List ℕ := List.replicate c.1 0 ++ decodeTail c.2

def encode : List ℕ → Code
  | [] => (0, [])
  | 0 :: xs => ((encode xs).1 + 1, (encode xs).2)
  | (a + 1) :: xs => (0, (a, (encode xs).1) :: (encode xs).2)

def emptyCount (c : Code) : ℕ := c.1 + (c.2.map Prod.snd).sum

def visibleProduct (b : ℕ → ℕ → ℝ) : ℕ → List (ℕ × ℕ) → ℝ
  | _, [] => 1
  | i, (a, _) :: xs => b i (a + 1) * visibleProduct b (i + (a + 1)) xs

def rawProduct (e : ℝ) (b : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | i, 0 :: xs => e * rawProduct e b i xs
  | i, (a + 1) :: xs => b i (a + 1) * rawProduct e b (i + (a + 1)) xs

/-- The original geometric prior on a nonempty list of latent blocks. -/
def rawWeight (rho e : ℝ) (b : ℕ → ℕ → ℝ) (i : ℕ) (xs : List ℕ) : ℝ :=
  if xs = [] then 0 else
    rho * (1 - rho) ^ (xs.length - 1) * rawProduct e b i xs

/-- `Runs k` records k+1 zero-run lengths around k positive blocks. -/
def Runs : ℕ → Type
  | 0 => ℕ
  | k + 1 => ℕ × Runs k

def runCount : (k : ℕ) → Runs k → ℕ
  | 0, r => r
  | k + 1, r => r.1 + runCount k r.2

def runWeight (s : ℝ) : (k : ℕ) → Runs k → ℝ
  | 0, r => s ^ r
  | k + 1, r => s ^ r.1 * runWeight s k r.2

/-- Construct a concrete code from positive lengths-minus-one and zero runs. -/
def codeOf : (xs : List ℕ) → Runs xs.length → Code
  | [], r => (r, [])
  | a :: xs, r => (r.1, (a, (codeOf xs r.2).1) :: (codeOf xs r.2).2)

def blockProduct (b : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | i, a :: xs => b i a * blockProduct b (i + a) xs

/-- The finite nonempty segmentation sum; each composition has positive blocks. -/
noncomputable def visibleSum (b : ℕ → ℕ → ℝ) (t : ℝ) (i n : ℕ) : ℝ :=
  ∑ c : Composition n, t ^ c.length * blockProduct b i c.blocks

/-- First visible-block-count moment of the finite positive segmentation sum. -/
noncomputable def visibleMoment (b : ℕ → ℕ → ℝ) (t : ℝ) (i n : ℕ) : ℝ :=
  ∑ c : Composition n, (c.length : ℝ) * t ^ c.length * blockProduct b i c.blocks

/-- Exact likelihood in the canonical latent-state coordinates. -/
noncomputable def marginal (rho e : ℝ) (b : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then ∑' z : ℕ, rho * (1 - rho) ^ z * e ^ (z + 1)
  else ∑ c : Composition n,
    ∑' r : Runs (c.blocks.map (· - 1)).length,
      rawWeight rho e b 0 (decode (codeOf (c.blocks.map (· - 1)) r))

noncomputable def closure (rho e : ℝ) : ℝ := (1 - (1 - rho) * e)⁻¹

/-- Posterior mass of the empty runs, conditional on k visible blocks. -/
def gapPosterior (s : ℝ) (k : ℕ) (r : Runs k) : ℝ :=
  (1 - s) ^ (k + 1) * runWeight s k r

/-- A general finite weighted posterior expectation. -/
noncomputable def average {α : Type*} [Fintype α] (p f : α → ℝ) : ℝ :=
  ∑ x, p x * f x

-- END COPIED DEFINITIONS

theorem mixture_factorization {α β : Type*} [Fintype α] [Fintype β]
    (w : α → β → ℝ) :
    (∑ r : α → β, ∏ i, w i (r i)) = ∏ i, ∑ a, w i a := by
  exact GeoPIPMarginal.mixture_factorization w

theorem mixture_empty_bounds {α : Type*} [Fintype α] (w e : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1)
    (he0 : ∀ a, 0 ≤ e a) (he1 : ∀ a, e a ≤ 1) :
    0 ≤ ∑ a, w a * e a ∧ (∑ a, w a * e a) ≤ 1 := by
  exact GeoPIPMarginal.mixture_empty_bounds w e hw hsum he0 he1

theorem decode_encode (xs : List ℕ) : decode (encode xs) = xs := by
  exact GeoPIPMarginal.decode_encode xs

theorem encode_decode (c : Code) : encode (decode c) = c := by
  exact GeoPIPMarginal.encode_decode c

theorem raw_history_has_canonical {n : ℕ} (xs : List ℕ) (hx : xs.sum = n) :
    ∃ (c : Composition n) (r : Runs (c.blocks.map (· - 1)).length),
      decode (codeOf (c.blocks.map (· - 1)) r) = xs := by
  exact GeoPIPMarginal.raw_history_has_canonical xs hx

theorem raw_history_unique_composition {n : ℕ} (c d : Composition n)
    (r : Runs (c.blocks.map (· - 1)).length)
    (s : Runs (d.blocks.map (· - 1)).length)
    (h : decode (codeOf (c.blocks.map (· - 1)) r) =
      decode (codeOf (d.blocks.map (· - 1)) s)) : c = d := by
  exact GeoPIPMarginal.raw_history_unique_composition c d r s h

theorem canonical_runs_injective (xs : List ℕ) :
    Function.Injective (fun r : Runs xs.length => decode (codeOf xs r)) := by
  exact GeoPIPMarginal.canonical_runs_injective xs

theorem canonical_sum {n : ℕ} (c : Composition n) (r : Runs (c.blocks.map (· - 1)).length) :
    (decode (codeOf (c.blocks.map (· - 1)) r)).sum = n := by
  exact GeoPIPMarginal.canonical_sum c r

theorem conditional_gaplaw (rho e : ℝ) (b : ℕ → ℕ → ℝ) (i : ℕ)
    (xs : List ℕ) (hx : xs ≠ []) (r : Runs xs.length)
    (ha : rho * (1 - rho) ^ (xs.length - 1) * blockProduct b i (xs.map (· + 1)) ≠ 0) :
    rawWeight rho e b i (decode (codeOf xs r)) /
      (rho * (1 - rho) ^ (xs.length - 1) * blockProduct b i (xs.map (· + 1)) *
        closure rho e ^ (xs.length + 1)) =
      gapPosterior ((1 - rho) * e) xs.length r := by
  exact GeoPIPMarginal.conditional_gaplaw rho e b i xs hx r ha

theorem hasSum_rawWeight (rho e : ℝ) (b : ℕ → ℕ → ℝ) (i : ℕ)
    (xs : List ℕ) (hx : xs ≠ [])
    (hr0 : 0 < rho) (hr1 : rho ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    HasSum (fun r : Runs xs.length => rawWeight rho e b i (decode (codeOf xs r)))
      (rho * (1 - rho) ^ (xs.length - 1) *
        blockProduct b i (xs.map (· + 1)) * closure rho e ^ (xs.length + 1)) := by
  exact GeoPIPMarginal.hasSum_rawWeight rho e b i xs hx hr0 hr1 he0 he1

theorem marginal_empty (rho e : ℝ) (b : ℕ → ℕ → ℝ)
    (hr0 : 0 < rho) (hr1 : rho ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    marginal rho e b 0 = rho * e * closure rho e := by
  exact GeoPIPMarginal.marginal_empty rho e b hr0 hr1 he0 he1

theorem marginal_nonempty (rho e : ℝ) (b : ℕ → ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hr0 : 0 < rho) (hr1 : rho ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    marginal rho e b n = ∑ c : Composition n,
      rho * (1 - rho) ^ (c.length - 1) * closure rho e ^ (c.length + 1) *
        blockProduct b 0 c.blocks := by
  exact GeoPIPMarginal.marginal_nonempty rho e b hn hr0 hr1 he0 he1

theorem visibleSum_zero (b : ℕ → ℕ → ℝ) (t : ℝ) (i : ℕ) :
    visibleSum b t i 0 = 1 := by
  exact GeoPIPMarginal.visibleSum_zero b t i

theorem visibleSum_succ (b : ℕ → ℕ → ℝ) (t : ℝ) (i n : ℕ) :
    visibleSum b t i (n + 1) =
      ∑ k : Fin (n + 1), t * b i (k.val + 1) *
        visibleSum b t (i + (k.val + 1)) (n - k.val) := by
  exact GeoPIPMarginal.visibleSum_succ b t i n

theorem recurrence_unique (b : ℕ → ℕ → ℝ) (t : ℝ) (f : ℕ → ℕ → ℝ)
    (h0 : ∀ i, f i 0 = 1)
    (hs : ∀ i n, f i (n + 1) =
      ∑ k : Fin (n + 1), t * b i (k.val + 1) * f (i + (k.val + 1)) (n - k.val)) :
    ∀ i n, f i n = visibleSum b t i n := by
  exact GeoPIPMarginal.recurrence_unique b t f h0 hs

theorem marginal_dp (rho e : ℝ) (b : ℕ → ℕ → ℝ) (n : ℕ)
    (hr0 : 0 < rho) (hr1 : rho ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    marginal rho e b (n + 1) = rho * closure rho e ^ 2 *
      ∑ k : Fin (n + 1), b 0 (k.val + 1) *
        visibleSum b ((1 - rho) * closure rho e) (k.val + 1) (n - k.val) := by
  exact GeoPIPMarginal.marginal_dp rho e b n hr0 hr1 he0 he1

theorem visibleMoment_zero (b : ℕ → ℕ → ℝ) (t : ℝ) (i : ℕ) :
    visibleMoment b t i 0 = 0 := by
  exact GeoPIPMarginal.visibleMoment_zero b t i

theorem visibleMoment_succ (b : ℕ → ℕ → ℝ) (t : ℝ) (i n : ℕ) :
    visibleMoment b t i (n + 1) =
      ∑ k : Fin (n + 1), t * b i (k.val + 1) *
        (visibleSum b t (i + (k.val + 1)) (n - k.val) +
          visibleMoment b t (i + (k.val + 1)) (n - k.val)) := by
  exact GeoPIPMarginal.visibleMoment_succ b t i n

theorem hasSum_gapPosterior {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    HasSum (gapPosterior s k) 1 := by
  exact GeoPIPMarginal.hasSum_gapPosterior hs0 hs1 k

theorem hasSum_gapCount {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    HasSum (fun r : Runs k => (runCount k r : ℝ) * gapPosterior s k r)
      (((k + 1 : ℕ) : ℝ) * s / (1 - s)) := by
  exact GeoPIPMarginal.hasSum_gapCount hs0 hs1 k

theorem hasSum_empty_posterior_count {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum (fun u : ℕ => ((u + 1 : ℕ) : ℝ) * ((1 - s) * s ^ u)) (1 - s)⁻¹ := by
  exact GeoPIPMarginal.hasSum_empty_posterior_count hs0 hs1

theorem normalized_weights_sum {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : (∑ a, w a) ≠ 0) : (∑ a, w a / ∑ b, w b) = 1 := by
  exact GeoPIPMarginal.normalized_weights_sum w hw

theorem posterior_mean_ratio {α : Type*} [Fintype α] (w f : α → ℝ) :
    average (fun a => w a / ∑ b, w b) f =
      (∑ a, w a * f a) / ∑ b, w b := by
  exact GeoPIPMarginal.posterior_mean_ratio w f

theorem visible_first_moment_dp (rho e : ℝ) (b : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ c : Composition (n + 1), (c.length : ℝ) *
      (rho * (1 - rho) ^ (c.length - 1) * closure rho e ^ (c.length + 1) *
        blockProduct b 0 c.blocks)) =
      rho * closure rho e ^ 2 * ∑ k : Fin (n + 1), b 0 (k.val + 1) *
        (visibleSum b ((1 - rho) * closure rho e) (k.val + 1) (n - k.val) +
          visibleMoment b ((1 - rho) * closure rho e) (k.val + 1) (n - k.val)) := by
  exact GeoPIPMarginal.visible_first_moment_dp rho e b n

theorem total_blocks_mean {α : Type*} [Fintype α] (p : α → ℝ) (k : α → ℕ)
    (s : ℝ) (hs : s < 1) (hp : ∑ a, p a = 1) :
    average p (fun a => (k a : ℝ) + ((k a : ℝ) + 1) * s / (1 - s)) =
      (average p (fun a => (k a : ℝ)) + s) / (1 - s) := by
  exact GeoPIPMarginal.total_blocks_mean p k s hs hp

theorem rho_one_nonempty (e : ℝ) (b : ℕ → ℕ → ℝ) (n : ℕ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    marginal 1 e b (n + 1) = b 0 (n + 1) := by
  exact GeoPIPMarginal.rho_one_nonempty e b n he0 he1

end GeoPIPMarginalChallenge
