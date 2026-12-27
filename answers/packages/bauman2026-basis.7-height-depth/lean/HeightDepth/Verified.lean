module

public import HeightDepth.Model
import all HeightDepth.Model

public section

open scoped BigOperators

namespace HeightDepthDraft
open HeightDepth Shape

private theorem leaves_pos (t : Shape) : 0 < leaves t := by
  induction t with
  | leaf => decide
  | fork a b ha hb =>
    rw [leaves]
    omega

private theorem height_lt_leaves (t : Shape) : height t < leaves t := by
  induction t with
  | leaf => decide
  | fork a b ha hb =>
    simp only [height, leaves]
    omega

private theorem depthCount_eq_zero (t : Shape) (d : ℕ) (hd : height t < d) :
    depthCount t d = 0 := by
  induction t generalizing d with
  | leaf =>
    cases d with
    | zero => exact (Nat.not_lt_zero _ hd).elim
    | succ _ => rfl
  | fork a b ha hb =>
    cases d with
    | zero => exact (Nat.not_lt_zero _ hd).elim
    | succ d =>
      simp only [height] at hd
      simp only [depthCount, ha d (by omega), hb d (by omega), add_zero]

private theorem extend_depth_sum {A : Type*} [Semiring A] (w : ℕ → A) (t : Shape)
    (n : ℕ) (hn : leaves t ≤ n) :
    (∑ d ∈ Finset.range n, w d * (depthCount t d : A)) =
      ∑ d ∈ Finset.range (leaves t), w d * (depthCount t d : A) := by
  symm
  apply Finset.sum_subset (Finset.range_mono hn)
  intro d _ hd
  rw [Finset.mem_range, not_lt] at hd
  rw [depthCount_eq_zero t d (lt_of_lt_of_le (height_lt_leaves t) hd), Nat.cast_zero, mul_zero]

private theorem fork_depth_sum {A : Type*} [Semiring A] (w : ℕ → A) (a b : Shape) :
    (∑ d ∈ Finset.range (leaves (.fork a b)), w d * (depthCount (.fork a b) d : A)) =
      (∑ d ∈ Finset.range (leaves a), w (d + 1) * (depthCount a d : A)) +
        ∑ d ∈ Finset.range (leaves b), w (d + 1) * (depthCount b d : A) := by
  have ha := leaves_pos a
  have hb := leaves_pos b
  have hn : leaves a + leaves b = (leaves a + leaves b - 1) + 1 := by omega
  rw [leaves, hn, Finset.sum_range_succ']
  simp only [depthCount, Nat.cast_zero, mul_zero, add_zero, Nat.cast_add, mul_add,
    Finset.sum_add_distrib]
  rw [extend_depth_sum _ a _ (by omega), extend_depth_sum _ b _ (by omega)]

private theorem depth_mass (t : Shape) :
    (∑ d ∈ Finset.range (leaves t), (depthCount t d : ℚ)) = leaves t := by
  induction t with
  | leaf => norm_num [leaves, depthCount]
  | fork a b ha hb =>
    simpa only [one_mul, ha, hb, leaves, Nat.cast_add] using
      (fork_depth_sum (fun _ => (1 : ℚ)) a b)

theorem b_two_depth_coordinates (t : Shape) :
    bTwo t = ∑ d ∈ Finset.range (leaves t),
      ((d : ℚ) * depthCount t d) / 2^d := by
  induction t with
  | leaf => norm_num [bTwo, leaves, depthCount]
  | fork a b ha hb =>
    have expand (s : Shape) :
        (∑ d ∈ Finset.range (leaves s),
          ((d + 1 : ℕ) : ℚ) / 2^(d+1) * depthCount s d) =
        ((∑ d ∈ Finset.range (leaves s), (d : ℚ) / 2^d * depthCount s d) +
          ∑ d ∈ Finset.range (leaves s), (1 : ℚ) / 2^d * depthCount s d) / 2 := by
      rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    have kraft (s : Shape) :
        (∑ d ∈ Finset.range (leaves s), (1 : ℚ) / 2^d * depthCount s d) = 1 := by
      induction s with
      | leaf => norm_num [leaves, depthCount]
      | fork x y hx hy =>
        rw [fork_depth_sum]
        have half (z : Shape) :
            (∑ d ∈ Finset.range (leaves z), (1 : ℚ) / 2^(d+1) * depthCount z d) =
              (∑ d ∈ Finset.range (leaves z), (1 : ℚ) / 2^d * depthCount z d) / 2 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro d _
          rw [pow_succ]
          ring
        rw [half, half, hx, hy]
        norm_num
    simp_rw [← div_mul_eq_mul_div] at ha hb ⊢
    rw [fork_depth_sum, expand, expand, kraft, kraft, bTwo, ha, hb]
    ring

theorem depth_variance_quadratic (t : Shape) :
    depthVariance t =
      depthQuadratic (fun d => (d : ℚ)^2 / leaves t)
        (fun d e => -((d : ℚ) * e) / (leaves t : ℚ)^2) t := by
  unfold depthVariance depthQuadratic depthSum depthSquareSum
  have hlinear :
      (∑ d ∈ Finset.range (leaves t), (d : ℚ)^2 / leaves t * depthCount t d) =
      (∑ d ∈ Finset.range (leaves t), (d : ℚ)^2 * depthCount t d) / leaves t := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hquad :
      (∑ d ∈ Finset.range (leaves t), ∑ e ∈ Finset.range (leaves t),
        -((d : ℚ) * e) / (leaves t : ℚ)^2 * depthCount t d * depthCount t e) =
        -(∑ d ∈ Finset.range (leaves t), (d : ℚ) * depthCount t d)^2 /
          (leaves t : ℚ)^2 := by
    rw [pow_two (∑ d ∈ Finset.range (leaves t), (d : ℚ) * depthCount t d), Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hlinear, hquad, div_pow]
  ring

private def cherry : Shape := fork leaf leaf
private def pitch : Shape := fork leaf cherry
private def balanced : Shape := fork cherry cherry
private def comb : Shape := fork leaf pitch
private def tOne : Shape := fork (fork balanced leaf) leaf
private def tTwo : Shape := fork (fork pitch cherry) leaf
private def tThree : Shape := fork comb cherry
private def tFour : Shape := fork balanced cherry
private def f : Shape := fork balanced leaf
private def g : Shape := fork pitch cherry

theorem same_depth_profile_distinct_b_one :
    ∃ a b : Shape, leaves a = 6 ∧ leaves b = 6 ∧ (∀ d, depthCount a d = depthCount b d) ∧
      bOne a - bOne b = (1/2 : ℚ) := by
  refine ⟨tFour, fork pitch pitch, rfl, rfl, ?_, ?_⟩
  · intro d
    by_cases hd : d ≤ 3
    · interval_cases d <;> decide
    · have h₁ : height tFour = 3 := rfl
      have h₂ : height (fork pitch pitch) = 3 := rfl
      rw [depthCount_eq_zero _ _ (by omega), depthCount_eq_zero _ _ (by omega)]
  · norm_num [bOne, internalInverse, height, tFour, pitch, balanced, cherry]

theorem same_height_profile_distinct_depth_statistics :
    ∃ a b : Shape, leaves a = 11 ∧ leaves b = 11 ∧
      (∀ m h, heightCount m h a = heightCount m h b) ∧
      bTwo a - bTwo b = (1/16 : ℚ) ∧ depthVariance a - depthVariance b = (22/121 : ℚ) := by
  refine ⟨fork (fork f leaf) g, fork (fork g leaf) f, rfl, rfl, ?_, ?_, ?_⟩
  · intro m h
    have hl : leaves f = leaves g := rfl
    have hh : height f = height g := rfl
    simp only [heightCount.eq_2, heightCount.eq_1, leaves.eq_2, height.eq_2, hl, hh]
    omega
  · norm_num [bTwo, f, g, pitch, balanced, cherry]
  · norm_num [depthVariance, depthSquareSum, depthSum, f, g, pitch, balanced, cherry,
      leaves, depthCount, Finset.sum_range_succ]

private def graft : ℕ → Shape → Shape
  | 0, t => t
  | k+1, t => fork (graft k t) leaf

private theorem graft_leaves (k : ℕ) (t : Shape) : leaves (graft k t) = leaves t + k := by
  induction k with
  | zero => simp [graft]
  | succ k ih => simp [graft, leaves, ih, Nat.add_assoc]

private theorem graft_height (k : ℕ) (t : Shape) : height (graft k t) = height t + k := by
  induction k with
  | zero => simp [graft]
  | succ k ih => simp [graft, height, ih]; omega

private theorem graft_balance (k d : ℕ) :
    depthCount (graft k tOne) d + depthCount (graft k tFour) d =
      depthCount (graft k tTwo) d + depthCount (graft k tThree) d := by
  induction k generalizing d with
  | zero =>
    by_cases hd : d ≤ 4
    · interval_cases d <;> decide
    · have ht₁ : height tOne = 4 := rfl
      have ht₂ : height tTwo = 4 := rfl
      have ht₃ : height tThree = 4 := rfl
      have ht₄ : height tFour = 3 := rfl
      simp only [graft, depthCount_eq_zero tOne d (by omega), depthCount_eq_zero tTwo d (by omega),
        depthCount_eq_zero tThree d (by omega), depthCount_eq_zero tFour d (by omega)]
  | succ k ih =>
    cases d with
    | zero => rfl
    | succ d =>
      simp only [graft, depthCount]
      have := ih d
      omega

private theorem graft_sizes (k : ℕ) :
    leaves (graft k tOne) = 6 + k ∧ leaves (graft k tTwo) = 6 + k ∧
      leaves (graft k tThree) = 6 + k ∧ leaves (graft k tFour) = 6 + k := by
  simp only [graft_leaves]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem graft_weight_balance {A : Type*} [Semiring A] (k : ℕ) (w : ℕ → A) :
    (∑ d ∈ Finset.range (6+k), w d * (depthCount (graft k tOne) d : A)) +
      (∑ d ∈ Finset.range (6+k), w d * (depthCount (graft k tFour) d : A)) =
    (∑ d ∈ Finset.range (6+k), w d * (depthCount (graft k tTwo) d : A)) +
      (∑ d ∈ Finset.range (6+k), w d * (depthCount (graft k tThree) d : A)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add, graft_balance]

private theorem graft_affine_balance (k : ℕ) (w : ℕ → ℝ) (c : ℝ) :
    depthAffine w c (graft k tOne) + depthAffine w c (graft k tFour) =
      depthAffine w c (graft k tTwo) + depthAffine w c (graft k tThree) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := graft_sizes k
  simp only [depthAffine, h₁, h₂, h₃, h₄]
  linarith [graft_weight_balance k w]

private theorem fork_leaf_depthSum (t : Shape) :
    depthSum (fork t leaf) = depthSum t + leaves t + 1 := by
  unfold depthSum
  rw [fork_depth_sum]
  push_cast
  simp only [add_mul, Finset.sum_add_distrib, one_mul, depth_mass]
  have hleaf : (∑ d ∈ Finset.range (leaves leaf),
      (d : ℚ) * depthCount leaf d) + leaves leaf = 1 := by
    norm_num [leaves, depthCount]
  rw [hleaf]

private theorem graft_depthSum_shift (k : ℕ) (a b : Shape) (hs : leaves a = leaves b) :
    depthSum (graft k a) - depthSum a = depthSum (graft k b) - depthSum b := by
  induction k with
  | zero => simp [graft]
  | succ k ih =>
    simp only [graft, fork_leaf_depthSum, graft_leaves, hs]
    linarith

private theorem small_depthSums :
    depthSum tOne = 19 ∧ depthSum tTwo = 18 ∧ depthSum tThree = 17 ∧ depthSum tFour = 16 := by
  norm_num [depthSum, tOne, tTwo, tThree, tFour, comb, pitch, balanced, cherry,
    leaves, depthCount, Finset.sum_range_succ]

theorem affine_depth_variance_obstruction (n : ℕ) (hn : 6 ≤ n) (w : ℕ → ℝ) (c : ℝ) :
    ∃ t : Shape, leaves t = n ∧ (depthVariance t : ℝ) ≠ depthAffine w c t := by
  let k := n-6
  have hnk : 6 + k = n := by dsimp [k]; omega
  obtain ⟨h₁, h₂, h₃, h₄⟩ := graft_sizes k
  have vz := graft_weight_balance k (fun d => (d : ℚ)^2)
  have hsquares :
      depthSum (graft k tOne)^2 + depthSum (graft k tFour)^2 -
        depthSum (graft k tTwo)^2 - depthSum (graft k tThree)^2 = 4 := by
    have e₁ : leaves tOne = leaves tFour := rfl
    have e₂ : leaves tTwo = leaves tFour := rfl
    have e₃ : leaves tThree = leaves tFour := rfl
    have s₁ := graft_depthSum_shift k tOne tFour e₁
    have s₂ := graft_depthSum_shift k tTwo tFour e₂
    have s₃ := graft_depthSum_shift k tThree tFour e₃
    obtain ⟨ha,hb,hc,hd⟩ := small_depthSums
    rw [ha, hd] at s₁
    rw [hb, hd] at s₂
    rw [hc, hd] at s₃
    rw [show depthSum (graft k tOne) = depthSum (graft k tFour) + 3 by linarith,
      show depthSum (graft k tTwo) = depthSum (graft k tFour) + 2 by linarith,
      show depthSum (graft k tThree) = depthSum (graft k tFour) + 1 by linarith]
    ring
  have hcontrast :
      depthVariance (graft k tOne) + depthVariance (graft k tFour) -
        depthVariance (graft k tTwo) - depthVariance (graft k tThree) = -4 / (n : ℚ)^2 := by
    have hb :
        depthSquareSum (graft k tOne) + depthSquareSum (graft k tFour) =
          depthSquareSum (graft k tTwo) + depthSquareSum (graft k tThree) := by
      simpa only [depthSquareSum, h₁,h₂,h₃,h₄] using vz
    simp only [depthVariance, h₁,h₂,h₃,h₄,hnk,div_pow]
    linear_combination hb / (n : ℚ) - hsquares / (n : ℚ)^2
  by_contra! opposite
  have ha := opposite (graft k tOne) (h₁.trans hnk)
  have hb := opposite (graft k tTwo) (h₂.trans hnk)
  have hc := opposite (graft k tThree) (h₃.trans hnk)
  have hd := opposite (graft k tFour) (h₄.trans hnk)
  have hzero :
      (depthVariance (graft k tOne) : ℝ) + (depthVariance (graft k tFour) : ℝ) -
        (depthVariance (graft k tTwo) : ℝ) - (depthVariance (graft k tThree) : ℝ) = 0 := by
    linarith [graft_affine_balance k w c]
  have hzeroQ :
      depthVariance (graft k tOne) + depthVariance (graft k tFour) -
        depthVariance (graft k tTwo) - depthVariance (graft k tThree) = 0 := by
    exact_mod_cast hzero
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [hzeroQ] at hcontrast
  exact (div_ne_zero (by norm_num) (pow_ne_zero _ hn0)) hcontrast.symm

theorem affine_depth_height_obstruction (n : ℕ) (hn : 6 ≤ n) (w : ℕ → ℝ) (c : ℝ) :
    ∃ t : Shape, leaves t = n ∧ (height t : ℝ) ≠ depthAffine w c t := by
  let k := n-6
  have hnk : 6 + k = n := by dsimp [k]; omega
  obtain ⟨h₁, h₂, h₃, h₄⟩ := graft_sizes k
  by_contra! opposite
  have ha := opposite (graft k tOne) (h₁.trans hnk)
  have hb := opposite (graft k tTwo) (h₂.trans hnk)
  have hc := opposite (graft k tThree) (h₃.trans hnk)
  have hd := opposite (graft k tFour) (h₄.trans hnk)
  have e₁ : height tOne = 4 := rfl
  have e₂ : height tTwo = 4 := rfl
  have e₃ : height tThree = 4 := rfl
  have e₄ : height tFour = 3 := rfl
  simp only [graft_height, e₁, e₂, e₃, e₄, Nat.cast_add, Nat.cast_ofNat] at ha hb hc hd
  linarith [graft_affine_balance k w c]

private theorem bounded_inverse (t : Shape) (cap : ℕ) (ht : leaves t ≤ cap) :
    (∑ m ∈ Finset.range cap, ∑ h ∈ Finset.Icc 1 cap, (heightCount m h t : ℚ) / h) =
      internalInverse t - (if leaves t = cap then 1 / (height t : ℚ) else 0) := by
  induction t with
  | leaf => simp [heightCount, internalInverse, height]
  | fork a b ha hb =>
    have hpa := leaves_pos a
    have hpb := leaves_pos b
    have hat : leaves a < cap := by rw [leaves] at ht; omega
    have hbt : leaves b < cap := by rw [leaves] at ht; omega
    have hheight : height (fork a b) ∈ Finset.Icc 1 cap := by
      have h := height_lt_leaves (fork a b)
      apply Finset.mem_Icc.mpr
      constructor
      · simp [height]
      · omega
    have toll (m h : ℕ) :
        (heightCount m h (fork a b) : ℚ) / h =
          (heightCount m h a : ℚ) / h + (heightCount m h b : ℚ) / h +
          (if m = leaves (fork a b) then
             if h = height (fork a b) then (1 : ℚ) / h else 0 else 0) := by
      by_cases hm : m = leaves (fork a b) <;> by_cases hh : h = height (fork a b)
      all_goals
        simp only [heightCount, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_div]
        simp [← leaves.eq_2, ← height.eq_2, hm, hh, eq_comm]
    simp_rw [toll, Finset.sum_add_distrib]
    rw [ha hat.le, hb hbt.le]
    simp only [hat.ne, hbt.ne, ite_false, sub_zero, Finset.sum_ite_irrel, Finset.sum_ite_eq',
      hheight, ite_true, Finset.sum_const_zero, Finset.mem_range, internalInverse]
    by_cases heq : leaves (fork a b) = cap
    · simp [heq]
    · simp [heq, lt_of_le_of_ne ht heq]

theorem b_one_height_coordinates (t : Shape) :
    bOne t = ∑ m ∈ Finset.range (leaves t), ∑ h ∈ Finset.Icc 1 (leaves t),
      (heightCount m h t : ℚ) / h := by
  rw [bounded_inverse t (leaves t) le_rfl]
  simp [bOne]

private theorem mem_shapesWithin (t : Shape) (h : ℕ) :
    t ∈ shapesWithin h ↔ height t ≤ h := by
  induction h generalizing t with
  | zero =>
    cases t <;> simp [shapesWithin, height]
  | succ h ih =>
    cases t with
    | leaf => simp [shapesWithin, height]
    | fork a b =>
      simp [shapesWithin, ih, height, Nat.add_comm 1, max_le_iff]

private theorem mem_shapes (t : Shape) (n : ℕ) :
    t ∈ shapes n ↔ leaves t = n := by
  rw [shapes, Finset.mem_filter, mem_shapesWithin]
  exact ⟨And.right, fun ht => ⟨ht ▸ (height_lt_leaves t).le, ht⟩⟩

theorem height_conditioned_root_split {d : ℕ} (v : Shape → Fin d → ℚ)
    (n h : ℕ) (hn : 2 ≤ n) (alpha : Fin d → ℕ) :
    truncatedHeightMoment (rootChildSum v) n (h+1) alpha =
      childPairMean v n h alpha := by
  let atMost (i : ℕ) := (shapes i).filter (fun t => height t ≤ h)
  let splits := (Finset.Icc 1 (n - 1)).sigma (fun i => atMost i ×ˢ atMost (n-i))
  have split_eq :
      ∑ p ∈ splits, mass (.fork p.2.1 p.2.2) *
        evalMoment alpha (v p.2.1 + v p.2.2) =
        truncatedHeightMoment (rootChildSum v) n (h+1) alpha := by
    unfold truncatedHeightMoment
    apply Finset.sum_bij (fun p _ => Shape.fork p.2.1 p.2.2)
    · intro p hp
      rcases p with ⟨i, a, b⟩
      simp only [splits, atMost, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
        mem_shapes, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hi, hin⟩, ⟨ha, hah⟩, ⟨hb, hbh⟩⟩
      simp only [Finset.mem_filter, mem_shapes, leaves, height]
      constructor <;> omega
    · rintro ⟨i,a,b⟩ hp ⟨j,c,e⟩ hq eq
      simp only [splits, atMost, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
        mem_shapes] at hp hq
      simp only [Shape.fork.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have equal : i = j := hp.2.1.1.symm.trans hq.2.1.1
      subst j
      rfl
    · intro t ht
      simp only [Finset.mem_filter, mem_shapes] at ht
      cases t with
      | leaf => have hleaf : leaves leaf = 1 := rfl; omega
      | fork a b =>
        simp only [leaves, height] at ht
        have ha := leaves_pos a
        have hb := leaves_pos b
        refine ⟨⟨leaves a, a, b⟩, ?_, rfl⟩
        simp only [splits, atMost, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
          mem_shapes, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, ⟨True.intro, by omega⟩, ⟨by omega, by omega⟩⟩
    · intro p _
      rfl
  rw [← split_eq]
  unfold splits childPairMean
  simp only [Finset.sum_sigma, Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_Icc] at hi
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  simp only [atMost, Finset.mem_filter, mem_shapes] at ha hb
  have hsum : leaves a + leaves b = n := by omega
  simp only [mass, ← Nat.cast_add, hsum]
  ring

end HeightDepthDraft
