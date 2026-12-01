import Mathlib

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
  | 0, r => s ^ (show ℕ from r)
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


open scoped BigOperators

/-- Every concrete weak composition decodes from its canonical code. -/
theorem decode_encode (xs : List ℕ) : decode (encode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | zero => simpa [encode, decode, List.replicate_succ] using congrArg (List.cons 0) ih
    | succ a =>
      simpa [encode, decode, decodeTail] using congrArg (List.cons (a + 1)) ih

theorem encode_zero_prefix (r : ℕ) (xs : List ℕ) :
    encode (List.replicate r 0 ++ xs) = ((encode xs).1 + r, (encode xs).2) := by
  induction r with
  | zero => simp [encode]
  | succ r ih => simp [List.replicate_succ, encode, ih, Nat.add_assoc]

theorem encode_decodeTail (xs : List (ℕ × ℕ)) :
    encode (decodeTail xs) = (0, xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨a, r⟩
    simp [decodeTail, encode, encode_zero_prefix, ih]

/-- Canonical codes neither omit nor duplicate raw latent segmentations. -/
theorem encode_decode (c : Code) : encode (decode c) = c := by
  rcases c with ⟨r, xs⟩
  simp [decode, encode_zero_prefix, encode_decodeTail]

def codeEquiv : List ℕ ≃ Code where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

theorem decodeTail_length (xs : List (ℕ × ℕ)) :
    (decodeTail xs).length = xs.length + (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp [decodeTail]
  | cons a xs ih =>
    rcases a with ⟨a, r⟩
    simp [decodeTail, ih]
    omega

theorem decode_length (c : Code) : (decode c).length = c.2.length + emptyCount c := by
  simp [decode, decodeTail_length, emptyCount]
  omega

theorem decode_sum (c : Code) :
    (decode c).sum = (c.2.map (fun a => a.1 + 1)).sum := by
  rcases c with ⟨r, xs⟩
  have h : (decodeTail xs).sum = (xs.map (fun a => a.1 + 1)).sum := by
    induction xs with
    | nil => simp [decodeTail]
    | cons a xs ih =>
      rcases a with ⟨a, s⟩
      simp [decodeTail, ih]
  simpa [decode] using h

theorem rawProduct_zero_prefix (e : ℝ) (b : ℕ → ℕ → ℝ) (i r : ℕ) (xs : List ℕ) :
    rawProduct e b i (List.replicate r 0 ++ xs) = e ^ r * rawProduct e b i xs := by
  induction r with
  | zero => simp [rawProduct]
  | succ r ih => simp [List.replicate_succ, rawProduct, ih, pow_succ]; ring

theorem rawProduct_decodeTail (e : ℝ) (b : ℕ → ℕ → ℝ)
    (i : ℕ) (xs : List (ℕ × ℕ)) :
    rawProduct e b i (decodeTail xs) =
      e ^ (xs.map Prod.snd).sum * visibleProduct b i xs := by
  induction xs generalizing i with
  | nil => simp [decodeTail, rawProduct, visibleProduct]
  | cons a xs ih =>
    rcases a with ⟨a, r⟩
    simp [decodeTail, rawProduct, rawProduct_zero_prefix, ih, visibleProduct, pow_add]
    ring

theorem rawProduct_decode (e : ℝ) (b : ℕ → ℕ → ℝ) (i : ℕ) (c : Code) :
    rawProduct e b i (decode c) = e ^ emptyCount c * visibleProduct b i c.2 := by
  simp [decode, rawProduct_zero_prefix, rawProduct_decodeTail, emptyCount, pow_add]
  ring

/-- The geometric exponent counts every latent block, including zero-length ones. -/
theorem rawWeight_factor (rho e : ℝ) (b : ℕ → ℕ → ℝ) (i : ℕ)
    (c : Code) (hc : c.2 ≠ []) :
    rawWeight rho e b i (decode c) =
      (rho * (1 - rho) ^ (c.2.length - 1) * visibleProduct b i c.2) *
        ((1 - rho) * e) ^ emptyCount c := by
  have hk : 0 < c.2.length := List.length_pos_iff.mpr hc
  have hd : decode c ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [decode_length] at hlen
    simp only [List.length_nil] at hlen
    omega
  have hexp : (decode c).length - 1 = (c.2.length - 1) + emptyCount c := by
    rw [decode_length]
    omega
  rw [rawWeight, if_neg hd, hexp, rawProduct_decode, pow_add, mul_pow]
  ring

theorem codeOf_tail_length (xs : List ℕ) (r : Runs xs.length) :
    (codeOf xs r).2.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [codeOf] using congrArg Nat.succ (ih r.2)

theorem codeOf_blocks (xs : List ℕ) (r : Runs xs.length) :
    (codeOf xs r).2.map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [codeOf, ih r.2]

theorem codeOf_emptyCount (xs : List ℕ) (r : Runs xs.length) :
    emptyCount (codeOf xs r) = runCount xs.length r := by
  induction xs with
  | nil =>
    change Nat.add r 0 = r
    exact Nat.add_zero _
  | cons a xs ih =>
    change r.1 + ((codeOf xs r.2).1 + ((codeOf xs r.2).2.map Prod.snd).sum) =
      r.1 + runCount xs.length r.2
    have h := ih r.2
    exact congrArg (r.1 + ·) h

theorem runWeight_power (s : ℝ) (k : ℕ) (r : Runs k) :
    runWeight s k r = s ^ runCount k r := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runWeight, runCount, ih, pow_add]

/-- Surjectivity for each raw code supplies its positive skeleton and all zero runs. -/
theorem codeOf_surjective (c : Code) :
    ∃ (xs : List ℕ) (r : Runs xs.length), codeOf xs r = c := by
  rcases c with ⟨r, ps⟩
  induction ps generalizing r with
  | nil => exact ⟨[], r, rfl⟩
  | cons p ps ih =>
    rcases p with ⟨a, s⟩
    obtain ⟨xs, z, hz⟩ := ih s
    refine ⟨a :: xs, (r, z), ?_⟩
    simp [codeOf, hz]

/-- Once the positive skeleton is fixed, the zero-run coordinates are unique. -/
theorem codeOf_injective (xs : List ℕ) : Function.Injective (codeOf xs) := by
  induction xs with
  | nil => intro r s h; exact congrArg Prod.fst h
  | cons a xs ih =>
    intro r s h
    have h0 : r.1 = s.1 := congrArg (fun c : Code => c.1) h
    have htail := congrArg Prod.snd h
    change (a, (codeOf xs r.2).1) :: (codeOf xs r.2).2 =
      (a, (codeOf xs s.2).1) :: (codeOf xs s.2).2 at htail
    have hp := List.cons.inj htail
    have hc : codeOf xs r.2 = codeOf xs s.2 :=
      Prod.ext (congrArg Prod.snd hp.1) hp.2
    exact Prod.ext h0 (ih hc)

theorem visibleProduct_codeOf (b : ℕ → ℕ → ℝ) (i : ℕ)
    (xs : List ℕ) (r : Runs xs.length) :
    visibleProduct b i (codeOf xs r).2 =
      blockProduct b i (xs.map (· + 1)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih => simp [codeOf, visibleProduct, blockProduct, ih]

theorem map_pred_succ (xs : List ℕ) (h : ∀ a ∈ xs, 0 < a) :
    (xs.map (· - 1)).map (· + 1) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha : 0 < a := h a (by simp)
    have hx : ∀ x ∈ xs, 0 < x := fun x hx => h x (by simp [hx])
    simp only [List.map_cons, ih hx]
    congr 1
    omega

theorem pred_succ_blocks {n : ℕ} (c : Composition n) :
    (c.blocks.map (· - 1)).map (· + 1) = c.blocks :=
  map_pred_succ c.blocks (fun _ h => c.blocks_pos h)

/-- A canonical history has exactly the observed total length. -/
theorem canonical_sum {n : ℕ} (c : Composition n) (r : Runs (c.blocks.map (· - 1)).length) :
    (decode (codeOf (c.blocks.map (· - 1)) r)).sum = n := by
  calc
    (decode (codeOf (c.blocks.map (· - 1)) r)).sum =
        (((codeOf (c.blocks.map (· - 1)) r).2.map Prod.fst).map (· + 1)).sum := by
          simp only [decode_sum, List.map_map, Function.comp_def]
    _ = ((c.blocks.map (· - 1)).map (· + 1)).sum := by rw [codeOf_blocks]
    _ = n := by rw [pred_succ_blocks, c.blocks_sum]

/-- Every weak composition of the observed length has canonical positive blocks and zero runs. -/
theorem raw_history_has_canonical {n : ℕ} (xs : List ℕ) (hx : xs.sum = n) :
    ∃ (c : Composition n) (r : Runs (c.blocks.map (· - 1)).length),
      decode (codeOf (c.blocks.map (· - 1)) r) = xs := by
  obtain ⟨sk, r, hr⟩ := codeOf_surjective (encode xs)
  have hdecode : decode (codeOf sk r) = xs := by rw [hr, decode_encode]
  have hsum : (sk.map (· + 1)).sum = n := by
    have hb := congrArg (fun z : List ℕ => (z.map (· + 1)).sum) (codeOf_blocks sk r)
    have hc : (decode (codeOf sk r)).sum = (sk.map (· + 1)).sum := by
      simpa only [decode_sum, List.map_map, Function.comp_def] using hb
    rw [← hc, hdecode, hx]
  let c : Composition n := {
    blocks := sk.map (· + 1)
    blocks_pos := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨z, _, rfl⟩
      omega
    blocks_sum := hsum }
  have hblocks : c.blocks.map (· - 1) = sk := by
    simp [c, List.map_map, Function.comp_def]
  refine ⟨c, ?_⟩
  rw [hblocks]
  exact ⟨r, hdecode⟩

/-- Two canonical encodings of one raw history have the same positive composition. -/
theorem raw_history_unique_composition {n : ℕ} (c d : Composition n)
    (r : Runs (c.blocks.map (· - 1)).length)
    (s : Runs (d.blocks.map (· - 1)).length)
    (h : decode (codeOf (c.blocks.map (· - 1)) r) =
      decode (codeOf (d.blocks.map (· - 1)) s)) : c = d := by
  have hc := congrArg encode h
  simp only [encode_decode] at hc
  have hb := congrArg (fun z : Code => z.2.map Prod.fst) hc
  simp only [codeOf_blocks] at hb
  have hp := congrArg (List.map (fun a : ℕ => a + 1)) hb
  rw [pred_succ_blocks, pred_succ_blocks] at hp
  exact Composition.ext hp

/-- A fixed positive composition gives a one-to-one parametrization by empty runs. -/
theorem canonical_runs_injective (xs : List ℕ) :
    Function.Injective (fun r : Runs xs.length => decode (codeOf xs r)) := by
  intro r s h
  apply codeOf_injective xs
  have hc := congrArg encode h
  simpa only [encode_decode] using hc



open scoped BigOperators

/-- Independent categorical labels can be summed out before the empty-block reduction. -/
theorem mixture_factorization {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (w : α → β → ℝ) :
    (∑ r : α → β, ∏ i, w i (r i)) = ∏ i, ∑ a, w i a :=
  (Fintype.prod_sum w).symm

/-- The empty-block probability is a probability-weighted mixture. -/
theorem mixture_empty_bounds {α : Type*} [Fintype α] (w e : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1)
    (he0 : ∀ a, 0 ≤ e a) (he1 : ∀ a, e a ≤ 1) :
    0 ≤ ∑ a, w a * e a ∧ (∑ a, w a * e a) ≤ 1 := by
  classical
  constructor
  · exact Finset.sum_nonneg (fun a _ => mul_nonneg (hw a) (he0 a))
  · calc
      (∑ a, w a * e a) ≤ ∑ a, w a * 1 :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (he1 a) (hw a))
      _ = 1 := by simpa using hsum

theorem ratio_bounds {rho e : ℝ} (hr0 : 0 < rho) (hr1 : rho ≤ 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    0 ≤ (1 - rho) * e ∧ (1 - rho) * e < 1 := by
  constructor
  · exact mul_nonneg (by linarith) he0
  · have h := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 1 - rho by linarith)
    nlinarith

theorem runWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (k : ℕ) (r : Runs k) :
    0 ≤ runWeight s k r := by
  induction k with
  | zero => exact pow_nonneg hs r
  | succ k ih => exact mul_nonneg (pow_nonneg hs r.1) (ih r.2)

/-- Absolute convergence and exact mass of all k+1 zero-run choices. -/
theorem hasSum_runWeight {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    HasSum (runWeight s k) ((1 - s)⁻¹ ^ (k + 1)) := by
  have hg : HasSum (fun z : ℕ => s ^ z) (1 - s)⁻¹ :=
    hasSum_geometric_of_abs_lt_one (by simpa [abs_of_nonneg hs0] using hs1)
  induction k with
  | zero =>
    change HasSum (fun z : ℕ => s ^ z) ((1 - s)⁻¹ ^ (0 + 1))
    simpa only [Nat.zero_add, pow_one] using hg
  | succ k ih =>
    have hm := hg.summable.mul_of_nonneg ih.summable
      (fun z => pow_nonneg hs0 z) (fun r => runWeight_nonneg hs0 k r)
    change HasSum (fun r : ℕ × Runs k => s ^ r.1 * runWeight s k r.2) _
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hg.mul ih hm

/-- The canonical raw-history weight factors pointwise into an ordinary scalar and zero-run weights. -/
theorem rawWeight_as_runWeight (rho e : ℝ) (b : ℕ → ℕ → ℝ) (i : ℕ)
    (xs : List ℕ) (hx : xs ≠ []) (r : Runs xs.length) :
    rawWeight rho e b i (decode (codeOf xs r)) =
      (rho * (1 - rho) ^ (xs.length - 1) * blockProduct b i (xs.map (· + 1))) *
        runWeight ((1 - rho) * e) xs.length r := by
  have hc : (codeOf xs r).2 ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [codeOf_tail_length] at hlen
    exact hx (List.length_eq_zero_iff.mp hlen)
  rw [rawWeight_factor rho e b i _ hc, codeOf_tail_length,
    visibleProduct_codeOf, runWeight_power, codeOf_emptyCount]

/-- Normalizing a positive-composition fiber gives precisely the product geometric law. -/
theorem conditional_gaplaw (rho e : ℝ) (b : ℕ → ℕ → ℝ) (i : ℕ)
    (xs : List ℕ) (hx : xs ≠ []) (r : Runs xs.length)
    (ha : rho * (1 - rho) ^ (xs.length - 1) * blockProduct b i (xs.map (· + 1)) ≠ 0) :
    rawWeight rho e b i (decode (codeOf xs r)) /
      (rho * (1 - rho) ^ (xs.length - 1) * blockProduct b i (xs.map (· + 1)) *
        closure rho e ^ (xs.length + 1)) =
      gapPosterior ((1 - rho) * e) xs.length r := by
  rw [rawWeight_as_runWeight rho e b i xs hx]
  rw [mul_div_mul_left _ _ ha]
  simp only [closure, gapPosterior, div_eq_mul_inv, inv_pow, inv_inv]
  ring

/-- Literal raw weights, not an assumed recurrence, sum to the geometric closure. -/
theorem hasSum_rawWeight (rho e : ℝ) (b : ℕ → ℕ → ℝ) (i : ℕ)
    (xs : List ℕ) (hx : xs ≠ [])
    (hr0 : 0 < rho) (hr1 : rho ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    HasSum (fun r : Runs xs.length => rawWeight rho e b i (decode (codeOf xs r)))
      (rho * (1 - rho) ^ (xs.length - 1) *
        blockProduct b i (xs.map (· + 1)) * closure rho e ^ (xs.length + 1)) := by
  obtain ⟨hs0, hs1⟩ := ratio_bounds hr0 hr1 he0 he1
  have heq : (fun r : Runs xs.length => rawWeight rho e b i (decode (codeOf xs r))) =
      fun r => (rho * (1 - rho) ^ (xs.length - 1) *
        blockProduct b i (xs.map (· + 1))) * runWeight ((1 - rho) * e) xs.length r := by
    funext r
    have hc : (codeOf xs r).2 ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      rw [codeOf_tail_length] at hlen
      exact hx (List.length_eq_zero_iff.mp hlen)
    rw [rawWeight_factor rho e b i _ hc, codeOf_tail_length,
      visibleProduct_codeOf, runWeight_power, codeOf_emptyCount]
  rw [heq]
  simpa [closure] using
    (hasSum_runWeight hs0 hs1 xs.length).mul_left
      (rho * (1 - rho) ^ (xs.length - 1) * blockProduct b i (xs.map (· + 1)))

/-- The observation with zero columns still has at least one latent segment. -/
theorem marginal_empty (rho e : ℝ) (b : ℕ → ℕ → ℝ)
    (hr0 : 0 < rho) (hr1 : rho ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    marginal rho e b 0 = rho * e * closure rho e := by
  obtain ⟨hs0, hs1⟩ := ratio_bounds hr0 hr1 he0 he1
  have hg := (hasSum_runWeight hs0 hs1 0).mul_left (rho * e)
  change HasSum (fun z : ℕ => rho * e * ((1 - rho) * e) ^ z)
    (rho * e * ((1 - (1 - rho) * e)⁻¹ ^ (0 + 1))) at hg
  have h : HasSum (fun z : ℕ => rho * (1 - rho) ^ z * e ^ (z + 1))
      (rho * e * closure rho e) := by
    convert hg using 1
    · funext z
      simp [runWeight, pow_succ, mul_pow]
      ring
    · simp [closure]
  simpa [marginal] using h.tsum_eq

/-- Infinite latent-segmentation summation reduces to a finite positive-composition sum. -/
theorem marginal_nonempty (rho e : ℝ) (b : ℕ → ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hr0 : 0 < rho) (hr1 : rho ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    marginal rho e b n = ∑ c : Composition n,
      rho * (1 - rho) ^ (c.length - 1) * closure rho e ^ (c.length + 1) *
        blockProduct b 0 c.blocks := by
  classical
  rw [marginal, if_neg (Nat.ne_of_gt hn)]
  apply Finset.sum_congr rfl
  intro c _
  have hx : c.blocks.map (· - 1) ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_map, List.length_nil] at hlen
    have hpos := c.length_pos_iff.mpr hn
    change 0 < c.blocks.length at hpos
    omega
  have h := (hasSum_rawWeight rho e b 0 (c.blocks.map (· - 1)) hx
    hr0 hr1 he0 he1).tsum_eq
  simp only [List.length_map, pred_succ_blocks] at h
  rw [h]
  ring

/-- Conditional on k positive blocks, the k+1 empty runs form a normalized product law. -/
theorem hasSum_gapPosterior {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    HasSum (gapPosterior s k) 1 := by
  have h := (hasSum_runWeight hs0 hs1 k).mul_left ((1 - s) ^ (k + 1))
  have hn : 1 - s ≠ 0 := by linarith
  change HasSum (fun r : Runs k => (1 - s) ^ (k + 1) * runWeight s k r) 1
  simpa only [← mul_pow, mul_inv_cancel₀ hn, one_pow] using h

/-- Unnormalized first moment of the total number of empty blocks. -/
theorem hasSum_runCount_weight {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    HasSum (fun r : Runs k => (runCount k r : ℝ) * runWeight s k r)
      (((k + 1 : ℕ) : ℝ) * s * (1 - s)⁻¹ ^ (k + 2)) := by
  have hn : ‖s‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hs0] using hs1
  have hg := hasSum_geometric_of_norm_lt_one hn
  have hm : HasSum (fun z : ℕ => (z : ℝ) * s ^ z) (s * (1 - s)⁻¹ ^ 2) := by
    simpa [div_eq_mul_inv, inv_pow] using hasSum_coe_mul_geometric_of_norm_lt_one hn
  induction k with
  | zero =>
    change HasSum (fun z : ℕ => (z : ℝ) * s ^ z)
      (((0 + 1 : ℕ) : ℝ) * s * (1 - s)⁻¹ ^ (0 + 2))
    simpa only [Nat.zero_add, Nat.cast_one, one_mul] using hm
  | succ k ih =>
    have ht := hasSum_runWeight hs0 hs1 k
    have hleft := hm.mul ht (hm.summable.mul_of_nonneg ht.summable
      (fun z => mul_nonneg (Nat.cast_nonneg z) (pow_nonneg hs0 z))
      (fun r => runWeight_nonneg hs0 k r))
    have hright := hg.mul ih (hg.summable.mul_of_nonneg ih.summable
      (fun z => pow_nonneg hs0 z)
      (fun r => mul_nonneg (Nat.cast_nonneg _) (runWeight_nonneg hs0 k r)))
    change HasSum (fun r : ℕ × Runs k =>
      (((r.1 + runCount k r.2 : ℕ) : ℝ)) * (s ^ r.1 * runWeight s k r.2)) _
    convert hleft.add hright using 1
    · funext r
      simp only [Pi.add_apply, Nat.cast_add]
      ring
    · simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      ring

/-- Exact posterior mean of the empty-block count for a fixed positive skeleton. -/
theorem hasSum_gapCount {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    HasSum (fun r : Runs k => (runCount k r : ℝ) * gapPosterior s k r)
      (((k + 1 : ℕ) : ℝ) * s / (1 - s)) := by
  have h := (hasSum_runCount_weight hs0 hs1 k).mul_left ((1 - s) ^ (k + 1))
  have hn : 1 - s ≠ 0 := by linarith
  have hcancel : (1 - s) ^ (k + 1) * (1 - s)⁻¹ ^ (k + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hn]
    simp
  convert h using 1
  · funext r
    simp only [gapPosterior]
    ring
  · symm
    calc
      (1 - s) ^ (k + 1) * (↑(k + 1) * s * (1 - s)⁻¹ ^ (k + 2)) =
          (↑(k + 1) * s * (1 - s)⁻¹) *
            ((1 - s) ^ (k + 1) * (1 - s)⁻¹ ^ (k + 1)) := by
              rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
              ring
      _ = ↑(k + 1) * s / (1 - s) := by rw [hcancel]; simp [div_eq_mul_inv]

/-- An empty observation has at least one latent block: the mean is C, not s C. -/
theorem hasSum_empty_posterior_count {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum (fun u : ℕ => ((u + 1 : ℕ) : ℝ) * ((1 - s) * s ^ u)) (1 - s)⁻¹ := by
  have hn : ‖s‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hs0] using hs1
  have hg := hasSum_geometric_of_norm_lt_one hn
  have hm := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h := (hm.add hg).mul_left (1 - s)
  have hne : 1 - s ≠ 0 := by linarith
  convert h using 1
  · funext u
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  · field_simp [hne]
    ring

/-- Normalized finite weights have total mass one. -/
theorem normalized_weights_sum {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : (∑ a, w a) ≠ 0) : (∑ a, w a / ∑ b, w b) = 1 := by
  rw [← Finset.sum_div, div_self hw]

/-- The finite posterior mean is the ratio of its first moment to its mass. -/
theorem posterior_mean_ratio {α : Type*} [Fintype α] (w f : α → ℝ) :
    average (fun a => w a / ∑ b, w b) f =
      (∑ a, w a * f a) / ∑ b, w b := by
  simp only [average, div_mul_eq_mul_div]
  rw [Finset.sum_div]

/-- Mixing the exact conditional means over the finite visible posterior. -/
theorem total_blocks_mean {α : Type*} [Fintype α] (p : α → ℝ) (k : α → ℕ)
    (s : ℝ) (hs : s < 1) (hp : ∑ a, p a = 1) :
    average p (fun a => (k a : ℝ) + ((k a : ℝ) + 1) * s / (1 - s)) =
      (average p (fun a => (k a : ℝ)) + s) / (1 - s) := by
  have hn : 1 - s ≠ 0 := by linarith
  have hpoint (a : α) : (k a : ℝ) + ((k a : ℝ) + 1) * s / (1 - s) =
      ((k a : ℝ) + s) / (1 - s) := by field_simp; ring
  simp_rw [average, hpoint, ← mul_div_assoc, mul_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]



open scoped BigOperators

/-- Add the first positive block to a composition of the remaining columns. -/
def joinFirst (n : ℕ) (p : Σ k : Fin (n + 1), Composition (n - k.val)) :
    Composition (n + 1) where
  blocks := (p.1.val + 1) :: p.2.blocks
  blocks_pos := by
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a; omega
    · exact p.2.blocks_pos h
  blocks_sum := by
    simp only [List.sum_cons, Composition.blocks_sum]
    have h := p.1.isLt
    omega

theorem joinFirst_injective (n : ℕ) : Function.Injective (joinFirst n) := by
  rintro ⟨k, c⟩ ⟨l, d⟩ h
  have hb := congrArg Composition.blocks h
  change (k.val + 1) :: c.blocks = (l.val + 1) :: d.blocks at hb
  have hk : k = l := Fin.ext (by have := (List.cons.inj hb).1; omega)
  subst l
  have hc : c = d := by
    apply Composition.ext
    exact (List.cons.inj hb).2
  subst d
  rfl

theorem joinFirst_surjective (n : ℕ) : Function.Surjective (joinFirst n) := by
  rintro ⟨xs, hp, hs⟩
  cases xs with
  | nil => simp at hs
  | cons a xs =>
    have ha : 0 < a := hp (by simp)
    have hsum : a + xs.sum = n + 1 := by simpa using hs
    let k : Fin (n + 1) := ⟨a - 1, by omega⟩
    let c : Composition (n - k.val) := {
      blocks := xs
      blocks_pos := by intro b hb; exact hp (by simp [hb])
      blocks_sum := by dsimp [k]; omega }
    refine ⟨⟨k, c⟩, ?_⟩
    apply Composition.ext
    change ((a - 1) + 1) :: xs = a :: xs
    congr 1
    omega

noncomputable def firstEquiv (n : ℕ) :
    (Σ k : Fin (n + 1), Composition (n - k.val)) ≃ Composition (n + 1) :=
  Equiv.ofBijective (joinFirst n) ⟨joinFirst_injective n, joinFirst_surjective n⟩

/-- The unique zero-column positive composition is the empty list. -/
theorem visibleSum_zero (b : ℕ → ℕ → ℝ) (t : ℝ) (i : ℕ) :
    visibleSum b t i 0 = 1 := by
  classical
  have hz (c : Composition 0) : c.blocks = [] := c.blocks_eq_nil.mpr rfl
  simp [visibleSum, Composition.length, hz, blockProduct, composition_card]

/-- Exact finite dynamic-programming recurrence, with no fixed length bound. -/
theorem visibleSum_succ (b : ℕ → ℕ → ℝ) (t : ℝ) (i n : ℕ) :
    visibleSum b t i (n + 1) =
      ∑ k : Fin (n + 1), t * b i (k.val + 1) *
        visibleSum b t (i + (k.val + 1)) (n - k.val) := by
  classical
  unfold visibleSum
  rw [← (firstEquiv n).sum_comp (fun c => t ^ c.length * blockProduct b i c.blocks)]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change t ^ (c.length + 1) *
    (b i (k.val + 1) * blockProduct b (i + (k.val + 1)) c.blocks) = _
  rw [pow_succ]
  ring

/-- The recurrence and its base condition uniquely determine all values. -/
theorem recurrence_unique (b : ℕ → ℕ → ℝ) (t : ℝ) (f : ℕ → ℕ → ℝ)
    (h0 : ∀ i, f i 0 = 1)
    (hs : ∀ i n, f i (n + 1) =
      ∑ k : Fin (n + 1), t * b i (k.val + 1) * f (i + (k.val + 1)) (n - k.val)) :
    ∀ i n, f i n = visibleSum b t i n := by
  intro i n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    cases n with
    | zero => rw [h0, visibleSum_zero]
    | succ n =>
      rw [hs, visibleSum_succ]
      apply Finset.sum_congr rfl
      intro k _
      rw [ih (n - k.val) (by omega)]

/-- The root likelihood uses an unweighted first positive block, avoiding division by 1-rho. -/
theorem marginal_dp (rho e : ℝ) (b : ℕ → ℕ → ℝ) (n : ℕ)
    (hr0 : 0 < rho) (hr1 : rho ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    marginal rho e b (n + 1) = rho * closure rho e ^ 2 *
      ∑ k : Fin (n + 1), b 0 (k.val + 1) *
        visibleSum b ((1 - rho) * closure rho e) (k.val + 1) (n - k.val) := by
  classical
  rw [marginal_nonempty rho e b (Nat.succ_pos n) hr0 hr1 he0 he1]
  rw [← (firstEquiv n).sum_comp (fun c =>
    rho * (1 - rho) ^ (c.length - 1) * closure rho e ^ (c.length + 1) *
      blockProduct b 0 c.blocks), Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold visibleSum
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change rho * (1 - rho) ^ ((c.length + 1) - 1) *
    closure rho e ^ ((c.length + 1) + 1) *
      (b 0 (k.val + 1) * blockProduct b (0 + (k.val + 1)) c.blocks) = _
  simp only [Nat.add_sub_cancel, zero_add, mul_pow]
  rw [show (c.length + 1) + 1 = c.length + 2 by omega, pow_add]
  ring

theorem visibleMoment_zero (b : ℕ → ℕ → ℝ) (t : ℝ) (i : ℕ) :
    visibleMoment b t i 0 = 0 := by
  classical
  have hz (c : Composition 0) : c.blocks = [] := c.blocks_eq_nil.mpr rfl
  simp [visibleMoment, Composition.length, hz]

/-- Propagating a first-moment accumulator costs only a constant factor. -/
theorem visibleMoment_succ (b : ℕ → ℕ → ℝ) (t : ℝ) (i n : ℕ) :
    visibleMoment b t i (n + 1) =
      ∑ k : Fin (n + 1), t * b i (k.val + 1) *
        (visibleSum b t (i + (k.val + 1)) (n - k.val) +
          visibleMoment b t (i + (k.val + 1)) (n - k.val)) := by
  classical
  unfold visibleMoment visibleSum
  rw [← (firstEquiv n).sum_comp (fun c =>
    (c.length : ℝ) * t ^ c.length * blockProduct b i c.blocks), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change ((c.length + 1 : ℕ) : ℝ) * t ^ (c.length + 1) *
    (b i (k.val + 1) * blockProduct b (i + (k.val + 1)) c.blocks) = _
  simp only [pow_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- The exact visible first moment has the same root extraction as the likelihood. -/
theorem visible_first_moment_dp (rho e : ℝ) (b : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ c : Composition (n + 1), (c.length : ℝ) *
      (rho * (1 - rho) ^ (c.length - 1) * closure rho e ^ (c.length + 1) *
        blockProduct b 0 c.blocks)) =
      rho * closure rho e ^ 2 * ∑ k : Fin (n + 1), b 0 (k.val + 1) *
        (visibleSum b ((1 - rho) * closure rho e) (k.val + 1) (n - k.val) +
          visibleMoment b ((1 - rho) * closure rho e) (k.val + 1) (n - k.val)) := by
  classical
  rw [← (firstEquiv n).sum_comp (fun c => (c.length : ℝ) *
    (rho * (1 - rho) ^ (c.length - 1) * closure rho e ^ (c.length + 1) *
      blockProduct b 0 c.blocks)), Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold visibleSum visibleMoment
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change ((c.length + 1 : ℕ) : ℝ) *
    (rho * (1 - rho) ^ ((c.length + 1) - 1) *
      closure rho e ^ ((c.length + 1) + 1) *
        (b 0 (k.val + 1) * blockProduct b (0 + (k.val + 1)) c.blocks)) = _
  simp only [Nat.add_sub_cancel, zero_add, mul_pow, Nat.cast_add, Nat.cast_one]
  rw [show (c.length + 1) + 1 = c.length + 2 by omega, pow_add]
  ring

/-- At rho=1 the original model has exactly one latent block, including the empty case. -/
theorem rho_one_nonempty (e : ℝ) (b : ℕ → ℕ → ℝ) (n : ℕ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    marginal 1 e b (n + 1) = b 0 (n + 1) := by
  classical
  have hz (i m : ℕ) : visibleSum b 0 i m = if m = 0 then 1 else 0 := by
    cases m with
    | zero => simp [visibleSum_zero]
    | succ m => simp [visibleSum_succ]
  rw [marginal_dp 1 e b n (by norm_num) le_rfl he0 he1]
  simp only [closure, sub_self, zero_mul, sub_zero, inv_one, one_pow,
    one_mul, hz]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro k _ hk
    have hlt : k.val < n := by
      have := k.isLt
      have hne : k.val ≠ n := fun h => hk (Fin.ext h)
      omega
    simp [show n - k.val ≠ 0 by omega]
  · simp

end GeoPIPMarginalChallenge
