module

public import NegativeComplexity.Entropy

@[expose] public section

namespace NegativeComplexity

open Filter Finset
open scoped BigOperators Topology

private noncomputable def average (a b : ℝ) : ℝ := (a+b)/2

private noncomputable def pairInfo (a b : ℝ) : ℝ :=
  (a*Real.log (a/average a b)+b*Real.log (b/average a b))/2

private noncomputable def mix (lambda a b : ℝ) : ℝ :=
  ((1+lambda)*a+(1-lambda)*b)/2

private theorem pair_entropy {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairInfo a b = (weightedLog a+weightedLog b)/2-weightedLog (average a b) := by
  by_cases hs : average a b = 0
  · have hsum : a+b = 0 := by dsimp [average] at hs; linarith
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, pairInfo, weightedLog, average]
  · have hh (x : ℝ) : x*Real.log (x/average a b) = weightedLog x-x*Real.log (average a b) := by
      by_cases hx : x = 0
      · simp [hx, weightedLog]
      · rw [Real.log_div hx hs, weightedLog]
        ring
    rw [pairInfo, hh a, hh b]
    unfold weightedLog average
    ring

private theorem pair_mag {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairInfo a b = average a b * entropyGap ((a-b)/(a+b)) := by
  by_cases hh : a+b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, pairInfo, average]
  · have h1 : a/average a b = 1+(a-b)/(a+b) := by unfold average; field_simp; ring
    have h2 : b/average a b = 1-(a-b)/(a+b) := by unfold average; field_simp; ring
    unfold pairInfo entropyGap weightedLog
    rw [← h1, ← h2]
    have hd : average a b ≠ 0 := by unfold average; positivity
    field_simp

private theorem mix_nonneg (lambda a b : ℝ) (hl : |lambda| ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ mix lambda a b :=
  div_nonneg (add_nonneg (mul_nonneg (by linarith [(abs_le.mp hl).1]) ha)
    (mul_nonneg (by linarith [(abs_le.mp hl).2]) hb)) (by norm_num)

private theorem mix_pair (lambda a b : ℝ) (hl : |lambda| ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairInfo (mix lambda a b) (mix lambda b a) ≤ lambda^2*pairInfo a b := by
  rw [pair_mag (mix_nonneg lambda a b hl ha hb) (mix_nonneg lambda b a hl hb ha), pair_mag ha hb]
  have he : average (mix lambda a b) (mix lambda b a) = average a b := by
    unfold mix average
    ring
  have hsum : mix lambda a b + mix lambda b a = a+b := by unfold mix; ring
  have hdiff : mix lambda a b - mix lambda b a = lambda*(a-b) := by unfold mix; ring
  rw [he, hsum, hdiff, mul_div_assoc]
  have hm : |(a-b)/(a+b)| ≤ 1 := by
    by_cases h : a+b = 0
    · simp [h]
    · have hp : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
      exact abs_le.mpr ⟨(le_div_iff₀ hp).mpr (by linarith),
        (div_le_iff₀ hp).mpr (by linarith)⟩
  calc
    _ ≤ average a b * (lambda^2 * entropyGap ((a-b)/(a+b))) :=
      mul_le_mul_of_nonneg_left (binary_entropy_contraction _ _ hm hl) (by unfold average; positivity)
    _ = _ := by ring

private noncomputable def wordProd {J A : Type} [Fintype J] (p : J → A → ℝ) (s : J → A) : ℝ :=
  ∏ j, p j (s j)

private theorem sum_wordProd {J A : Type} [Fintype J] [DecidableEq J] [Fintype A] (p : J → A → ℝ) :
    (∑ s, wordProd p s) = ∏ j, ∑ a, p j a := by
  classical
  exact (Fintype.prod_sum p).symm

private theorem wordProd_mass {J A : Type} [Fintype J] [DecidableEq J] [Fintype A]
    (p : J → A → ℝ) (hp : ∀ j, (∑ a, p j a) = 1) :
    (∑ s, wordProd p s) = 1 := by simp [sum_wordProd, hp]

private theorem product_marginal {J A : Type} [Fintype J] [DecidableEq J] [Fintype A]
    (p : J → A → ℝ) (hp : ∀ j, (∑ a, p j a) = 1) (i : J) (g : A → ℝ) :
    (∑ s, wordProd p s * g (s i)) = ∑ a, p i a * g a := by
  classical
  let q (j : J) (a : A) := p j a * if j = i then g a else 1
  have hpoint (s : J → A) : wordProd p s * g (s i) = wordProd q s := by
    simp only [wordProd, q, Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true]
  simp_rw [hpoint, sum_wordProd]
  have hsum (j : J) : (∑ a, q j a) = if j = i then (∑ a, p j a * g a) else 1 := by
    by_cases h : j = i <;> simp [q, h, hp]
  simp [hsum, Finset.prod_ite_eq']

private theorem prod_entropy {J A : Type} [Fintype J] [DecidableEq J] [Fintype A]
    (p : J → A → ℝ) (hp : ∀ j, (∑ a, p j a) = 1) :
    (∑ s, weightedLog (wordProd p s)) = ∑ j, ∑ a, weightedLog (p j a) := by
  classical
  have hpoint (s : J → A) : weightedLog (wordProd p s) =
      ∑ j, wordProd p s * Real.log (p j (s j)) := by
    by_cases h : wordProd p s = 0
    · simp [h, weightedLog]
    · have hnonzero (j : J) (_ : j ∈ Finset.univ) : p j (s j) ≠ 0 := by
        intro hz
        exact h (Finset.prod_eq_zero (Finset.mem_univ j) hz)
      rw [weightedLog, wordProd, Real.log_prod hnonzero, Finset.mul_sum]
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact product_marginal p hp i (fun a => Real.log (p i a))

private theorem product_pair_information {J A : Type} [Fintype J] [DecidableEq J] [Fintype A]
    (p q : J → A → ℝ) (hp : ∀ j a, 0 ≤ p j a) (hq : ∀ j a, 0 ≤ q j a)
    (hpm : ∀ j, (∑ a, p j a) = 1) (hqm : ∀ j, (∑ a, q j a) = 1) :
    (∑ s, pairInfo (wordProd p s) (wordProd q s)) ≤ ∑ j, ∑ a, pairInfo (p j a) (q j a) := by
  classical
  let marg (j : J) (a : A) := average (p j a) (q j a)
  let combined (s : J → A) := average (wordProd p s) (wordProd q s)
  have hmarg (j : J) : (∑ a, marg j a) = 1 := by
    simp [marg, average, ← Finset.sum_div, Finset.sum_add_distrib, hpm, hqm]
  have hc : (∑ s, combined s) = 1 := by
    simp [combined, average, ← Finset.sum_div, Finset.sum_add_distrib,
      wordProd_mass p hpm, wordProd_mass q hqm]
  have hp0 (s : J → A) : 0 ≤ wordProd p s := Finset.prod_nonneg fun j _ => hp j (s j)
  have hq0 (s : J → A) : 0 ≤ wordProd q s := Finset.prod_nonneg fun j _ => hq j (s j)
  have hm0 (j : J) (a : A) : 0 ≤ marg j a :=
    div_nonneg (add_nonneg (hp j a) (hq j a)) (by norm_num)
  have hpoint (s : J → A) : combined s * (∑ j, Real.log (marg j (s j))) +
      combined s - wordProd marg s ≤ weightedLog (combined s) := by
    have hc0 : 0 ≤ combined s := div_nonneg (add_nonneg (hp0 s) (hq0 s)) (by norm_num)
    by_cases h : combined s = 0
    · rw [h]
      have hz : 0 ≤ wordProd marg s := Finset.prod_nonneg fun j _ => hm0 j (s j)
      simp only [zero_mul, add_zero, zero_sub, weightedLog]
      linarith
    · have hh (j : J) (_ : j ∈ Finset.univ) : marg j (s j) ≠ 0 := by
        intro hz
        have hz' : p j (s j)+q j (s j) = 0 := by dsimp [marg, average] at hz; linarith
        have hz1 : p j (s j) = 0 := by linarith [hp j (s j), hq j (s j)]
        have hz2 : q j (s j) = 0 := by linarith [hp j (s j), hq j (s j)]
        have hpz : wordProd p s = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hz1
        have hqz : wordProd q s = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hz2
        exact h (by simp [combined, average, hpz, hqz])
      have hd : 0 < wordProd marg s := Finset.prod_pos fun j hj =>
        lt_of_le_of_ne (hm0 j (s j)) (hh j hj).symm
      have hlt := Real.log_le_sub_one_of_pos (div_pos hd (lt_of_le_of_ne hc0 (Ne.symm h)))
      have hlogprod : Real.log (wordProd marg s) = ∑ j, Real.log (marg j (s j)) :=
        Real.log_prod hh
      rw [Real.log_div hd.ne' h, hlogprod] at hlt
      have hmul := mul_le_mul_of_nonneg_left hlt hc0
      rw [show combined s * (wordProd marg s / combined s - 1) =
        wordProd marg s - combined s by field_simp [h]] at hmul
      unfold weightedLog
      linarith
  have hlog (j : J) :
      (∑ s, combined s * Real.log (marg j (s j))) = ∑ a, weightedLog (marg j a) := by
    calc
      _ = ((∑ s, wordProd p s * Real.log (marg j (s j))) +
          (∑ s, wordProd q s * Real.log (marg j (s j))))/2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro s _
        unfold combined average
        ring
      _ = _ := by
        rw [product_marginal p hpm j (fun a => Real.log (marg j a)),
          product_marginal q hqm j (fun a => Real.log (marg j a)),
          ← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a _
        unfold weightedLog marg average
        ring
  have hg := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hpoint s)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hc, wordProd_mass marg hmarg,
    add_sub_cancel_right, Finset.mul_sum] at hg
  rw [Finset.sum_comm] at hg
  simp only [hlog] at hg
  simp_rw [pair_entropy (hp0 _) (hq0 _), Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_add_distrib, prod_entropy p hpm, prod_entropy q hqm]
  simp_rw [pair_entropy (hp _ _) (hq _ _), Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_add_distrib]
  have he : (∑ s, weightedLog (average (wordProd p s) (wordProd q s))) =
      ∑ s, weightedLog (combined s) := rfl
  have hm : (∑ j, ∑ a, weightedLog (average (p j a) (q j a))) = ∑ j, ∑ a, weightedLog (marg j a) := rfl
  rw [he, hm]
  exact sub_le_sub_left hg _

private noncomputable def branchLaw (k : ℕ) (lambda : ℝ) (l : ℕ) (x : Bool)
    (s : Boundary k l) : ℝ :=
  mix lambda (broadcastLaw k lambda l x s) (broadcastLaw k lambda l (!x) s)

private theorem broadcast_succ (k l : ℕ) (lambda : ℝ) (x : Bool)
    (s : Fin k → Boundary k l) :
    broadcastLaw k lambda (l+1) x s =
      ∏ j, branchLaw k lambda l x (s j) := by
  change (∏ j, ∑ z : Bool, channel lambda x z * broadcastLaw k lambda l z (s j)) = _
  apply Finset.prod_congr rfl
  intro j _
  cases x <;> simp [channel, spin, branchLaw, mix] <;> ring

private theorem broadcast_valid (k : ℕ) (lambda : ℝ) (hl : |lambda| ≤ 1) (l : ℕ) :
    (∀ x s, 0 ≤ broadcastLaw k lambda l x s) ∧
      (∀ x, (∑ s : Boundary k l, broadcastLaw k lambda l x s) = 1) := by
  induction l with
  | zero =>
      constructor
      · intro x s
        change 0 ≤ (if x = (show Bool from s) then 1 else 0)
        split <;> norm_num
      · intro x
        change (∑ s : Bool, if x = s then (1 : ℝ) else 0) = 1
        cases x <;> simp
  | succ l ih =>
      have hbranch0 (x : Bool) (s : Boundary k l) : 0 ≤ branchLaw k lambda l x s :=
        mix_nonneg _ _ _ hl (ih.1 _ _) (ih.1 _ _)
      have hbranch1 (x : Bool) : ∑ s, branchLaw k lambda l x s = 1 := by
        simp [branchLaw, mix, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ih.2]
      constructor
      · intro x s
        rw [broadcast_succ k l lambda x (show Fin k → Boundary k l from s)]
        exact Finset.prod_nonneg fun j _ => hbranch0 x (s j)
      · intro x
        change (∑ s : Fin k → Boundary k l, broadcastLaw k lambda (l+1) x s) = 1
        simp_rw [broadcast_succ]
        exact wordProd_mass (fun _ : Fin k => branchLaw k lambda l x) fun _ => hbranch1 x

private theorem information_eq (k l : ℕ) (lambda : ℝ) :
    information k lambda l =
      ∑ s : Boundary k l, pairInfo (broadcastLaw k lambda l true s) (broadcastLaw k lambda l false s) := by
  unfold information
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  simp [pairInfo, average, add_comm]

private theorem information_zero (k : ℕ) (lambda : ℝ) :
    information k lambda 0 = Real.log 2 := by
  rw [information_eq]
  change (∑ s : Bool, pairInfo (if true = s then 1 else 0) (if false = s then 1 else 0)) = _
  norm_num [pairInfo, average]

theorem information_one_step (k : ℕ) (lambda : ℝ) (hl : |lambda| ≤ 1) (l : ℕ) :
    information k lambda (l+1) ≤ (k : ℝ)*lambda^2*information k lambda l := by
  obtain ⟨hp0, hp1⟩ := broadcast_valid k lambda hl l
  have hbranch0 (x : Bool) (s : Boundary k l) : 0 ≤ branchLaw k lambda l x s :=
    mix_nonneg _ _ _ hl (hp0 _ _) (hp0 _ _)
  have hbranch1 (x : Bool) : ∑ s, branchLaw k lambda l x s = 1 := by
    simp [branchLaw, mix, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hp1]
  rw [information_eq k (l+1), information_eq k l]
  change (∑ s : Fin k → Boundary k l, _) ≤ _
  simp_rw [broadcast_succ]
  calc
    _ ≤ ∑ j : Fin k, ∑ s : Boundary k l,
        pairInfo (branchLaw k lambda l true s) (branchLaw k lambda l false s) :=
      product_pair_information (fun _ : Fin k => branchLaw k lambda l true)
        (fun _ : Fin k => branchLaw k lambda l false)
        (fun _ => hbranch0 true) (fun _ => hbranch0 false)
        (fun _ => hbranch1 true) (fun _ => hbranch1 false)
    _ ≤ ∑ _ : Fin k, ∑ s : Boundary k l,
        lambda^2*pairInfo (broadcastLaw k lambda l true s) (broadcastLaw k lambda l false s) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro s _
      exact mix_pair _ _ _ hl (hp0 _ _) (hp0 _ _)
    _ = _ := by simp [← Finset.mul_sum, nsmul_eq_mul, mul_assoc]

theorem strict_nonreconstruction (k : ℕ) (lambda : ℝ)
    (hl : |lambda| ≤ 1) (hKS : (k : ℝ) * lambda^2 < 1) :
    (∀ l, information k lambda l ≤ ((k : ℝ) * lambda^2)^l * Real.log 2) ∧
      ¬ reconstructible k lambda := by
  let r := (k : ℝ)*lambda^2
  have hr0 : 0 ≤ r := by positivity
  have hgeom (l : ℕ) : information k lambda l ≤ r^l*Real.log 2 := by
    induction l with
    | zero => simp [information_zero]
    | succ l ih =>
        have h := (information_one_step k lambda hl l).trans (mul_le_mul_of_nonneg_left ih hr0)
        simpa [r, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
  refine ⟨hgeom, ?_⟩
  rintro ⟨c, hc, L, hL⟩
  have hlim : Tendsto (fun l : ℕ => r^l*Real.log 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hr0])).mul_const
      (Real.log 2)
  obtain ⟨l, hl⟩ := ((hlim.eventually_lt_const hc).and (eventually_ge_atTop L)).exists
  exact (hl.1.not_ge ((hL l hl.2).trans (hgeom l))).elim

end NegativeComplexity
