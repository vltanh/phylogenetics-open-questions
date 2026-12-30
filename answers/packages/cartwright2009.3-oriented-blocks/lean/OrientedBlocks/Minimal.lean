module

public import OrientedBlocks.Length
public import OrientedBlocks.SharedMass

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} [Fintype σ] {em : Emissions σ} {b : Parameters}
  {count : Mass} {m : ℕ}

theorem pair_coeff (hc : probabilityMass count) (hb : valid b) (he : validEmissions em)
    (hm : minSupport b.deletion m) :
    ∃ a : ℝ, ∀ p : WordPair σ, p.1.length = m → p.2.length = m →
      likelihood count b em p =
        sharedMass count b m * sharedWord em p + a * independentWord em p := by
  have h (n) := repeat_decomp em hm n
  unfold decomposes at h
  choose a ha using h
  refine ⟨∑' n, count n * a n m m,fun p hx hy => ?_⟩
  have hs := (likelihood_sum hc hb he p).sub
    ((shared_sum_count hc hb m).mul_right (sharedWord em p))
  have h' : HasSum (fun n => (count n*a n m m)*independentWord em p)
      (likelihood count b em p - sharedMass count b m * sharedWord em p) := by
    refine hs.congr_fun (fun n => ?_)
    rw [ha n p hx.le hy.le]
    simp [residual,diagonal,hx,hy]
    ring
  have ht := h'.tsum_eq
  rw [tsum_mul_right] at ht
  linarith

/-- `lem:mixture` The shortest shared length isolates the shared block component of the word law. -/
theorem pair_mixture (hc : probabilityMass count) (hb : valid b) (he : validEmissions em)
    (hm : minSupport b.deletion m) (p : WordPair σ) (hx : p.1.length = m)
    (hy : p.2.length = m) :
    likelihood count b em p =
      sharedMass count b m * sharedWord em p +
      (lengthAtom count b em m m - sharedMass count b m) * independentWord em p := by
  obtain ⟨a,ha⟩ := pair_coeff hc hb he hm
  have hs := ((shared_sum he m).mul_left (sharedMass count b m)).add
    ((independent_sum he m).mul_left a)
  have h : lengthAtom count b em m m = sharedMass count b m * 1 + a * 1 := by
    refine (hs.congr_fun ?_).tsum_eq
    intro q
    by_cases h : q.1.length = m ∧ q.2.length = m
    · simp [h.1,h.2,ha q h.1 h.2]
    · simp [h]
  rw [ha p hx hy,h,show sharedMass count b m * 1 + a * 1 - sharedMass count b m = a by ring]

/-- `lem:mixture` The first letters at the minimal length have an explicit positive shared coefficient. -/
theorem minimal_pair_mixture {σ : Type} [Fintype σ] [DecidableEq σ]
    (count : Mass) (hc : probabilityMass count) (hcount : ∃ n > 0, 0 < count n)
    (b : Parameters) (hb : valid b) (em : Emissions σ) (he : validEmissions em)
    (m : ℕ) (hm : minSupport b.deletion m) (x y : σ) :
    0 < sharedMass count b m ∧
    firstLetters count b em m x y =
      sharedMass count b m * em.shared x y +
      (lengthAtom count b em m m - sharedMass count b m) * em.letter x * em.letter y := by
  refine ⟨shared_positive hc hcount hb hm,?_⟩
  cases m with
  | zero => exact (lt_irrefl 0 hm.1).elim
  | succ n =>
    have hs := (head_sum _ n x y (em.shared x y) (fun _ _ => rfl) (shared_sum he n)).mul_left
      (sharedMass count b (n+1))
    have hi := (head_sum _ n x y (em.letter x * em.letter y)
      (fun xs ys => by simp [independentWord,wordWeight];ring) (independent_sum he n)).mul_left
      (lengthAtom count b em (n+1) (n+1) - sharedMass count b (n+1))
    rw [mul_assoc _ (em.letter x)]
    refine ((hs.add hi).congr_fun ?_).tsum_eq
    intro p
    by_cases h : p.1.length = n+1 ∧ p.2.length = n+1 ∧ p.1.head? = some x ∧ p.2.head? = some y
    · simp [h.1,h.2.1,h.2.2.1,h.2.2.2,pair_mixture hc hb he hm p h.1 h.2.1]
    · simp [h]
end OrientedBlocks
