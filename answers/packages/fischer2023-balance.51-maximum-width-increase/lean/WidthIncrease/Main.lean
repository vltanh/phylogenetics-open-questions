module

public import WidthIncrease.TreeBounds
import all WidthIncrease.Defs

public noncomputable section
namespace WidthIncrease
open scoped BigOperators

theorem size_of_mem_allTrees {n : ℕ} {t : Tree} (ht : t ∈ allTrees n) : t.size = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
      cases n with
      | zero => simp [allTrees] at ht
      | succ n =>
          cases n with
          | zero =>
              have he : t = Tree.leaf := by simpa [allTrees] using ht
              simp [he, Tree.size]
          | succ n =>
              rw [allTrees] at ht
              obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
              obtain ⟨⟨l,r⟩, hlr, rfl⟩ := Finset.mem_image.mp hi
              have hpair := Finset.mem_product.mp hlr
              have hib := i.isLt
              rw [Tree.size, ih (i.val+1) (by omega) hpair.1,
                ih (n+1-i.val) (by omega) hpair.2]
              omega

theorem Tree.mem_allTrees (t : Tree) : t ∈ allTrees t.size := by
  induction t with
  | leaf => simp [Tree.size, allTrees]
  | fork l r hl hr =>
      have hL := l.size_pos
      have hR := r.size_pos
      let n := l.size+r.size-2
      have hsum : l.size+r.size = n+2 := by omega
      let i : Fin (n+1) := ⟨l.size-1, by omega⟩
      have hiL : i.val+1 = l.size := by dsimp [i]; omega
      have hiR : n+1-i.val = r.size := by dsimp [i, n]; omega
      rw [Tree.size, hsum, allTrees]
      apply Finset.mem_biUnion.mpr
      refine ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨(l,r), ?_, rfl⟩⟩
      exact Finset.mem_product.mpr ⟨by simpa only [hiL] using hl, by simpa only [hiR] using hr⟩

theorem cap_step (M : Model) (n c : ℕ) (hc : 1 ≤ c) :
    (capCount M n c : ℝ) - (capCount M n (c-1) : ℝ) =
      ∑ t ∈ allTrees n, (if t.gain = c then (t.weight M : ℝ) else 0) := by
  unfold capCount
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases he : t.gain = c
  · have hz : ¬ c ≤ c-1 := by omega
    simp [he, hz]
  · by_cases hl : t.gain < c
    · have ha : t.gain ≤ c := by omega
      have hb : t.gain ≤ c-1 := by omega
      simp [he, ha, hb]
    · have ha : ¬ t.gain ≤ c := by omega
      have hb : ¬ t.gain ≤ c-1 := by omega
      simp [he, ha, hb]

theorem raw_eq_average (M : Model) (n p : ℕ) (hn : 2 ≤ n) :
    raw M n p = average M n (fun t => (t.gain : ℝ)^p) := by
  unfold raw average
  congr 1
  calc
    _ = ∑ c ∈ Finset.Icc 1 (n/2), ∑ t ∈ allTrees n,
        (c : ℝ)^p * (if t.gain = c then (t.weight M : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [cap_step M n c (Finset.mem_Icc.mp hc).1, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      have hs := size_of_mem_allTrees ht
      have hg := support t (by omega)
      have hg' : t.gain ∈ Finset.Icc 1 (n/2) := Finset.mem_Icc.mpr ⟨hg.1, by omega⟩
      rw [Finset.sum_eq_single_of_mem t.gain hg']
      · simp [mul_comm]
      · intro c _ hne
        simp [Ne.symm hne]
theorem moments (M : Model) (n : ℕ) (hn : 2 ≤ n) :
    mean M n = raw M n 1 ∧ variance M n = raw M n 2 - (raw M n 1)^2 := by
  rw [raw_eq_average M n 1 hn, raw_eq_average M n 2 hn]
  simp only [pow_one]
  have havg : mean M n = average M n (fun t => (t.gain : ℝ)) := rfl
  refine ⟨havg, ?_⟩
  unfold variance
  let S₁ := ∑ t ∈ allTrees n, (t.weight M : ℝ) * (t.gain : ℝ)
  let S₂ := ∑ t ∈ allTrees n, (t.weight M : ℝ) * (t.gain : ℝ)^2
  let A : ℝ := total M n
  have hSum : (∑ t ∈ allTrees n, (t.weight M : ℝ)) = A := by simp [A,total]
  have hMean : mean M n = S₁/A := rfl
  change (∑ t ∈ allTrees n, (t.weight M : ℝ) * ((t.gain : ℝ) - mean M n)^2) / A =
        S₂/A - (S₁/A)^2
  have hv : (∑ t ∈ allTrees n, (t.weight M : ℝ) * ((t.gain : ℝ) - mean M n)^2) =
      S₂ - 2*(mean M n)*S₁ + (mean M n)^2*A := by
    rw [← hSum]
    simp only [S₁, S₂, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [hv,hMean]
  by_cases hA : A = 0
  · simp [hA]
  · field_simp [hA]
    <;> ring

/-- The disjoint ordered root splits separate the weight sums. -/
theorem total_split (M : Model) (n : ℕ) :
    total M (n+2) =
      ∑ i : Fin (n+1), branchWeight M (n+2) (i.val+1) *
        total M (i.val+1) * total M (n+1-i.val) := by
  unfold total
  rw [allTrees, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_image (by
      intro p _ q _ h
      exact Prod.ext (Tree.fork.inj h).1 (Tree.fork.inj h).2)]
    rw [show (∑ p ∈ (allTrees (i.val+1)).product (allTrees (n+1-i.val)),
        (Tree.fork p.1 p.2).weight M) =
          ∑ l ∈ allTrees (i.val+1), ∑ r ∈ allTrees (n+1-i.val), (Tree.fork l r).weight M from
        Finset.sum_product _ _ (fun p : Tree × Tree => (Tree.fork p.1 p.2).weight M)]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro r hr
    have hls := size_of_mem_allTrees hl
    have hrs := size_of_mem_allTrees hr
    have hs : r.size + l.size = n+2 := by have := i.isLt; omega
    rw [Tree.weight, hs, hrs]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t hti htj
    obtain ⟨⟨l,r⟩, hp, rfl⟩ := Finset.mem_image.mp hti
    obtain ⟨⟨l',r'⟩, hq, he⟩ := Finset.mem_image.mp htj
    have hleft := (Tree.fork.inj he).1
    have hi := size_of_mem_allTrees (Finset.mem_product.mp hp).1
    have hj := size_of_mem_allTrees (Finset.mem_product.mp hq).1
    have hsize := congrArg Tree.size hleft
    apply hij
    apply Fin.ext
    omega

theorem uniform_total (n : ℕ) : total .uniform (n+1) = catalan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp [total, allTrees, Tree.weight]
      | succ n =>
          rw [total_split, catalan_succ]
          apply Finset.sum_congr rfl
          intro i _
          have hi := i.isLt
          have he : n+1-i.val = (n-i.val)+1 := by omega
          rw [ih i.val (by omega), he, ih (n-i.val) (by omega)]
          simp [branchWeight]

theorem yule_total (n : ℕ) : total .yule (n+1) = n.factorial := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp [total, allTrees, Tree.weight]
      | succ n =>
          rw [total_split, Nat.factorial_succ]
          calc
            _ = ∑ _ : Fin (n+1), n.factorial := by
              apply Finset.sum_congr rfl
              intro i _
              have hi := i.isLt
              have he : n+1-i.val = (n-i.val)+1 := by omega
              rw [ih i.val (by omega), he, ih (n-i.val) (by omega)]
              simpa [branchWeight] using Nat.choose_mul_factorial_mul_factorial (show i.val ≤ n by omega)
            _ = _ := by simp

theorem model_counts (n : ℕ) (hn : 2 ≤ n) :
    total .yule n = (n-1).factorial ∧ total .uniform n * n = (2*n-2).choose (n-1) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  constructor
  · simpa using yule_total n
  · rw [uniform_total, Nat.mul_comm]
    have he : 2*(n+1)-2 = 2*n := by omega
    simpa [Nat.centralBinom, he] using succ_mul_catalan_eq_centralBinom n

theorem four_leaf_caps (M : Model) (c : ℕ) (hc : c ≤ 2) :
    capCount M 4 c = if c = 0 then 0 else if c = 1 then 4 else
      if M = .uniform then 5 else 6 := by
  cases M <;> interval_cases c <;> decide +kernel

theorem four_leaves :
    mean .uniform 4 = 6/5 ∧ variance .uniform 4 = 4/25 ∧
    mean .yule 4 = 4/3 ∧ variance .yule 4 = 2/9 := by
  have hU := moments .uniform 4 (by decide)
  have hY := moments .yule 4 (by decide)
  rw [hU.1,hU.2,hY.1,hY.2]
  have hc : Finset.Icc (1:ℕ) (4/2) = {1,2} := by decide
  have hUtotal : total .uniform 4 = 5 := by decide +kernel
  have hYtotal : total .yule 4 = 6 := by decide +kernel
  norm_num [raw, hc, hUtotal, hYtotal]
  simp (disch := omega) [four_leaf_caps]
  norm_num

theorem uniform_transfer_four (c : ℕ) (hc : c ≤ 2) :
    slots c 4 1 3 = capCount .uniform 4 c := by
  interval_cases c <;> decide +kernel

theorem frontier_fails_over_cap (M : Model) (c fuel : ℕ) (pending emitted : List ℕ)
    (original : ℕ) (h : 2 * original + c < 2 * emitted.length) :
    frontier M c fuel false pending emitted original = 0 := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      cases pending with
      | nil => rw [frontier.eq_3, if_pos h]
      | cons s rest => rw [frontier.eq_4, if_pos h]

end WidthIncrease
