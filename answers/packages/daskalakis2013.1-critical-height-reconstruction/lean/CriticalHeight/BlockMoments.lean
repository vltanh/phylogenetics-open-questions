import CriticalHeight.Tensor

noncomputable section
open scoped BigOperators Classical

namespace CriticalHeight

theorem mean_prod_add {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : Law Ω) (q : Law Ξ) (f : Ω → ℝ) (g : Ξ → ℝ) :
    mean (Law.prod p q) (fun z => f z.1 + g z.2) = mean p f + mean q g := by
  rw [mean_add, mean_prod_left, mean_prod_right]

theorem mean_prod_add_square {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : Law Ω) (q : Law Ξ) (f : Ω → ℝ) (g : Ξ → ℝ) :
    mean (Law.prod p q) (fun z => (f z.1 + g z.2) ^ 2) =
      mean p (fun x => f x ^ 2) + 2 * mean p f * mean q g + mean q (fun y => g y ^ 2) := by
  have he : (fun z : Ω × Ξ => (f z.1 + g z.2) ^ 2) =
      (fun z => f z.1 ^ 2 + (f z.1 * g z.2) * 2 + g z.2 ^ 2) := by
    funext z
    ring
  rw [he]
  simp only [mean_add, mean_mul_const, mean_prod p q f g,
    mean_prod_left p q (fun x => f x ^ 2), mean_prod_right p q (fun y => g y ^ 2)]
  ring

theorem mean_prod_add_fourth {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : Law Ω) (q : Law Ξ) (f : Ω → ℝ) (g : Ξ → ℝ)
    (hf : mean p f = 0) (hg : mean q g = 0) :
    mean (Law.prod p q) (fun z => (f z.1 + g z.2) ^ 4) =
      mean p (fun x => f x ^ 4) +
        6 * mean p (fun x => f x ^ 2) * mean q (fun y => g y ^ 2) +
        mean q (fun y => g y ^ 4) := by
  have he : (fun z : Ω × Ξ => (f z.1 + g z.2) ^ 4) =
      (fun z => f z.1 ^ 4 + (f z.1 ^ 3 * g z.2) * 4 +
        (f z.1 ^ 2 * g z.2 ^ 2) * 6 + (f z.1 * g z.2 ^ 3) * 4 + g z.2 ^ 4) := by
    funext z
    ring
  rw [he]
  simp only [mean_add, mean_mul_const, mean_prod p q (fun x => f x ^ 3) g,
    mean_prod p q (fun x => f x ^ 2) (fun y => g y ^ 2),
    mean_prod p q f (fun y => g y ^ 3), mean_prod_left p q (fun x => f x ^ 4),
    mean_prod_right p q (fun y => g y ^ 4), hf, hg]
  ring

theorem mean_prod_add_cross {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : Law Ω) (q : Law Ξ) (f u : Ω → ℝ) (g v : Ξ → ℝ)
    (hf : mean p f = 0) (hu : mean p u = 0)
    (hg : mean q g = 0) (hv : mean q v = 0) :
    mean (Law.prod p q) (fun z => (f z.1 + g z.2) * (u z.1 + v z.2)) =
      mean p (fun x => f x * u x) + mean q (fun y => g y * v y) := by
  have he : (fun z : Ω × Ξ => (f z.1 + g z.2) * (u z.1 + v z.2)) =
      (fun z => f z.1 * u z.1 + f z.1 * v z.2 + u z.1 * g z.2 + g z.2 * v z.2) := by
    funext z
    ring
  rw [he]
  simp only [mean_add, mean_prod p q f v, mean_prod p q u g,
    mean_prod_left p q (fun x => f x * u x), mean_prod_right p q (fun y => g y * v y),
    hf, hu, hg, hv, zero_mul, mul_zero, add_zero]

/-- All seven block identities are derived by induction over actual independent
site draws. No moment of a block is an assumption. -/
theorem independent_block_moments {Ω : Type*} [Fintype Ω]
    (site : Bool → Law Ω) (left right : Ω → ℝ) (κ q : ℝ)
    (hl0 : ∀ b, mean (site b) left = 0)
    (hr0 : ∀ b, mean (site b) right = 0)
    (hl2 : ∀ b, mean (site b) (fun x => left x ^ 2) = 1)
    (hr2 : ∀ b, mean (site b) (fun x => right x ^ 2) = 1)
    (hl4 : ∀ b, mean (site b) (fun x => left x ^ 4) = κ)
    (hr4 : ∀ b, mean (site b) (fun x => right x ^ 4) = κ)
    (hlr : ∀ b, mean (site b) (fun x => left x * right x) = if b then q else 0)
    (paired : List Bool) :
    mean (blockLaw site paired) (blockSum left paired.length) = 0 ∧
    mean (blockLaw site paired) (blockSum right paired.length) = 0 ∧
    mean (blockLaw site paired) (fun x => blockSum left paired.length x ^ 2) = paired.length ∧
    mean (blockLaw site paired) (fun x => blockSum right paired.length x ^ 2) = paired.length ∧
    mean (blockLaw site paired) (fun x => blockSum left paired.length x ^ 4) =
      (paired.length : ℝ) * κ + 3 * paired.length * (paired.length - 1 : ℝ) ∧
    mean (blockLaw site paired) (fun x => blockSum right paired.length x ^ 4) =
      (paired.length : ℝ) * κ + 3 * paired.length * (paired.length - 1 : ℝ) ∧
    mean (blockLaw site paired) (fun x =>
      blockSum left paired.length x * blockSum right paired.length x) = q * sharedCount paired := by
  induction paired with
  | nil => simp [blockLaw, blockSum, sharedCount, mean, Law.unit, Law.weight]
  | cons b bs ih =>
      rcases ih with ⟨hml, hmr, hs2l, hs2r, hs4l, hs4r, hcross⟩
      simp only [blockLaw, blockSum, List.length_cons, Nat.cast_succ, Nat.cast_add, Nat.cast_one]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine (mean_prod_add (site b) (blockLaw site bs) left (blockSum left bs.length)).trans ?_
        rw [hl0, hml, zero_add]
      · refine (mean_prod_add (site b) (blockLaw site bs) right (blockSum right bs.length)).trans ?_
        rw [hr0, hmr, zero_add]
      · refine (mean_prod_add_square (site b) (blockLaw site bs) left (blockSum left bs.length)).trans ?_
        rw [hl2, hl0, hml, hs2l]
        ring
      · refine (mean_prod_add_square (site b) (blockLaw site bs) right (blockSum right bs.length)).trans ?_
        rw [hr2, hr0, hmr, hs2r]
        ring
      · refine (mean_prod_add_fourth (site b) (blockLaw site bs) left (blockSum left bs.length)
          (hl0 b) hml).trans ?_
        rw [hl4, hl2, hs2l, hs4l]
        ring
      · refine (mean_prod_add_fourth (site b) (blockLaw site bs) right (blockSum right bs.length)
          (hr0 b) hmr).trans ?_
        rw [hr4, hr2, hs2r, hs4r]
        ring
      · refine (mean_prod_add_cross (site b) (blockLaw site bs) left right
          (blockSum left bs.length) (blockSum right bs.length) (hl0 b) (hr0 b) hml hmr).trans ?_
        rw [hlr, hcross]
        cases b <;> simp [sharedCount] <;> ring

/-- The site assumptions above are discharged from stationary Markov kernels
and their common eigenfunction, including fresh independent unpaired sites. -/
theorem markov_block_moments {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α) (w : α → ℝ) (qa qb κ : ℝ)
    (hstationaryA : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (hstationaryB : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ) (paired : List Bool) :
    mean (blockLaw (siteLaw π left right) paired) (blockSum (pairLeft w) paired.length) = 0 ∧
    mean (blockLaw (siteLaw π left right) paired) (blockSum (pairRight w) paired.length) = 0 ∧
    mean (blockLaw (siteLaw π left right) paired)
      (fun x => blockSum (pairLeft w) paired.length x ^ 2) = paired.length ∧
    mean (blockLaw (siteLaw π left right) paired)
      (fun x => blockSum (pairRight w) paired.length x ^ 2) = paired.length ∧
    mean (blockLaw (siteLaw π left right) paired)
      (fun x => blockSum (pairLeft w) paired.length x ^ 4) =
      (paired.length : ℝ) * κ + 3 * paired.length * (paired.length - 1 : ℝ) ∧
    mean (blockLaw (siteLaw π left right) paired)
      (fun x => blockSum (pairRight w) paired.length x ^ 4) =
      (paired.length : ℝ) * κ + 3 * paired.length * (paired.length - 1 : ℝ) ∧
    mean (blockLaw (siteLaw π left right) paired) (fun x =>
      blockSum (pairLeft w) paired.length x * blockSum (pairRight w) paired.length x) =
        (qa * qb) * sharedCount paired := by
  apply independent_block_moments (siteLaw π left right) (pairLeft w) (pairRight w) κ (qa * qb)
  · intro b
    exact (site_left_marginal π left right hstationaryA b w).trans hmean
  · intro b
    exact (site_right_marginal π left right hstationaryB b w).trans hmean
  · intro b
    exact (site_left_marginal π left right hstationaryA b (fun a => w a ^ 2)).trans hsecond
  · intro b
    exact (site_right_marginal π left right hstationaryB b (fun a => w a ^ 2)).trans hsecond
  · intro b
    exact (site_left_marginal π left right hstationaryA b (fun a => w a ^ 4)).trans hfourth
  · intro b
    exact (site_right_marginal π left right hstationaryB b (fun a => w a ^ 4)).trans hfourth
  · exact site_cross_moment π left right w qa qb heigenA heigenB hmean hsecond

end CriticalHeight
