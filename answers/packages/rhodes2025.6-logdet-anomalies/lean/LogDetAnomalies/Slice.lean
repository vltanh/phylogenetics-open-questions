module

public import LogDetAnomalies.Pointers

@[expose] public section

namespace LogDetAnomalies
open Finset

theorem inheritance_slice {H : Type*} [Fintype H] [DecidableEq H]
    (p α : H → ℝ) (h : H) (f : Draw H → ℝ) (q : ℝ) :
    let Y (t : ℝ) := ∑ x, switchProb (Function.update p h t) α x * f x
    Y q = contrast (Y 0) (Y 1) (2*Y 0 + 2*Y 1 - 4*Y (1/2)) q := by
  intro Y
  have fact (t : ℝ) (x : Draw H) :
      switchProb (Function.update p h t) α x =
        localLaw t (α h) (x h) * ∏ v ∈ univ.erase h, localLaw (p v) (α v) (x v) := by
    unfold switchProb
    rw [← mul_prod_erase _ _ (mem_univ h)]
    rw [Function.update_self]
    congr 1
    apply prod_congr rfl
    intro v hv
    rw [Function.update_of_ne (mem_erase.mp hv).1]
  have each (x : Draw H) :
      localLaw q (α h) (x h) = contrast (localLaw 0 (α h) (x h)) (localLaw 1 (α h) (x h))
       (2*localLaw 0 (α h) (x h) + 2*localLaw 1 (α h) (x h) -
        4*localLaw (1/2) (α h) (x h)) q := by
    rcases hx : x h with ⟨a,b⟩
    cases a <;> cases b <;> norm_num [contrast,localLaw,profile] <;> first | ring1 | (left; left; ring)
  unfold Y contrast
  simp only [fact, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [each]
  unfold contrast
  ring

theorem slice_distance {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (a b k : E → ℝ) (s O R : ℝ) (hs : 0 < s) (hk : ∀ e, 0 < k e)
    (hO : 0 < O) (hR : O ≤ Real.exp (-s * R)) (A : Draw H → List E)
    (B C : Draw H → Finset E) (hl : ∀ i, chronological a b R 0 (A i))
    (p α : H → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i, α i ∈ Set.Icc (0:ℝ) 1) (h : H) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    let F (V : Draw H → Finset E) (t : ℝ) :=
      meanValue a b k s O (switchProb (Function.update p h t) α) A V
    let Y (t : ℝ) := F B t - F C t
    populationLogDet (F C q) < populationLogDet (F B q) ↔
      contrast (Y 0) (Y 1) (2*Y 0+2*Y 1-4*Y (1/2)) q < 0 := by
  intro F Y
  have hv (i) : Function.update p h q i ∈ Set.Icc (0:ℝ) 1 := by
    by_cases z : i = h
    · simpa [z] using hq
    · simpa [z] using hp i
  have hw := switch_distribution _ α hv ha
  have pos (V) : 0 < F V q := mean_positive a b k s O R hs hk hO hR _ hw A V hl
  have eq : Y q = contrast (Y 0) (Y 1) (2*Y 0+2*Y 1-4*Y (1/2)) q := by
    have j := inheritance_slice p α h
      (fun x => pathValue a b k s O (B x) (A x) - pathValue a b k s O (C x) (A x)) q
    simpa only [Y, F, meanValue, mul_sub, sum_sub_distrib] using j
  rw [jc_logdet _ (pos B), jc_logdet _ (pos C), jc_order_iff (pos B) (pos C), ← eq]
  exact sub_neg.symm

end LogDetAnomalies
