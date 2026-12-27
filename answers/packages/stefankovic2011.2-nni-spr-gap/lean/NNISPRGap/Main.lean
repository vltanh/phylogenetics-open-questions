module

public import NNISPRGap.Defs

@[expose] public section

open scoped BigOperators
open Finset NNISPRGap

noncomputable section

namespace NNISPRGapChallenge

private theorem valid_core_representation (T : Core) (h : validCore T) :
    ∃ a b c d : Leaf, a ≠ b ∧ c ≠ d ∧ Disjoint ({a, b} : Cherry) {c, d} ∧
      T = {{a, b}, {c, d}} := by
  obtain ⟨C, D, hCD, hT⟩ := card_eq_two.mp h.1
  subst T
  have hC : C ∈ ({C, D} : Core) := by simp
  have hD : D ∈ ({C, D} : Core) := by simp
  have hd := h.2.2 C hC D hD hCD
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (h.2.1 C hC)
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.mp (h.2.1 D hD)
  exact ⟨a, b, c, d, hab, hcd, hd, rfl⟩

private def coreAssertions (T : Core) : Prop :=
  (T ≠ mode → coreScore mode < coreScore T) ∧
  (coreNNI trap T → 12 ≤ coreScore T) ∧
  (T ≠ mode → (leafSPR T mode ∧ coreScore mode < coreScore T) ∨
    (validCore bridge ∧ leafSPR T bridge ∧ leafSPR bridge mode ∧
      coreScore mode < coreScore bridge ∧ coreScore bridge < coreScore T))

private instance (T U : Core) : Decidable (coreNNI T U) := by
  unfold coreNNI
  infer_instance

private instance (T U : Core) : Decidable (leafSPR T U) := by
  unfold leafSPR
  infer_instance

private instance (T : Core) : Decidable (validCore T) := by
  unfold validCore
  infer_instance

private instance (T : Core) : Decidable (coreAssertions T) := by
  unfold coreAssertions
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem core_cases :
    ∀ a b c d : Leaf, a ≠ b → c ≠ d → Disjoint ({a, b} : Cherry) {c, d} →
      coreAssertions ({{a, b}, {c, d}} : Core) := by
  decide

theorem five_leaf_trap :
    validCore trap ∧ validCore mode ∧
    coreScore trap = 11 ∧ coreScore mode = 10 ∧ leafSPR trap mode ∧
    (∀ T, validCore T → T ≠ mode → coreScore mode < coreScore T) ∧
    (∀ U, validCore U → coreNNI trap U → 12 ≤ coreScore U) := by
  have endpoints : validCore trap ∧ validCore mode ∧ coreScore trap = 11 ∧
      coreScore mode = 10 ∧ leafSPR trap mode := by
    decide
  refine ⟨endpoints.1, endpoints.2.1, endpoints.2.2.1, endpoints.2.2.2.1,
    endpoints.2.2.2.2, ?_, ?_⟩
  · intro T hT hne
    obtain ⟨a, b, c, d, hab, hcd, hd, rfl⟩ := valid_core_representation T hT
    exact (core_cases a b c d hab hcd hd).1 hne
  · intro T hT hmove
    obtain ⟨a, b, c, d, hab, hcd, hd, rfl⟩ := valid_core_representation T hT
    exact (core_cases a b c d hab hcd hd).2.1 hmove

theorem five_leaf_two_step_descent (T : Core) (h : validCore T) (hT : T ≠ mode) :
    (leafSPR T mode ∧ coreScore mode < coreScore T) ∨
      (validCore bridge ∧ leafSPR T bridge ∧ leafSPR bridge mode ∧
        coreScore mode < coreScore bridge ∧ coreScore bridge < coreScore T) := by
  obtain ⟨a, b, c, d, hab, hcd, hd, rfl⟩ := valid_core_representation T h
  exact (core_cases a b c d hab hcd hd).2.2 hT

theorem strictly_repaired_split {T S : Type} [Fintype S]
    (w : S → ℕ) (cut : T → S → ℕ) (x y : T) (s : S)
    (hw : 0 < w s) (hmono : ∀ j, cut y j ≤ cut x j) (hstrict : cut y s < cut x s) :
    weightedScore w cut y < weightedScore w cut x := by
  unfold weightedScore
  refine sum_lt_sum (fun j _ => Nat.mul_le_mul_left _ (hmono j)) ?_
  exact ⟨s, mem_univ _, Nat.mul_lt_mul_of_pos_left hstrict hw⟩

theorem expanded_scores_order {Ω : Type} (A : Ω → ℕ) (L : Ω → ℝ)
    (base scale error : ℝ) (hscale : 0 < scale) (herror : 2 * error < scale)
    (hL : ∀ x, |L x - (base - scale * (A x : ℝ))| ≤ error)
    (x y : Ω) (hxy : A y < A x) :
    L x < L y := by
  have hxy' : (A y : ℝ) + 1 ≤ (A x : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hxy
  have hgap := mul_le_mul_of_nonneg_left hxy' hscale.le
  have hx := (abs_le.mp (hL x)).2
  have hy := (abs_le.mp (hL y)).1
  nlinarith only [hgap, hx, hy, herror]

theorem log_weight_order {Ω : Type} (L W : Ω → ℝ) (N ε γ : ℝ)
    (hN : 0 < N) (hw : ∀ x, 0 < W x)
    (ha : ∀ x, |Real.log (W x) / N - L x| ≤ ε)
    (x y : Ω) (hgap : 2 * ε + γ ≤ L y - L x) :
    W x / W y ≤ Real.exp (-(γ * N)) := by
  have hx := (abs_le.mp (ha x)).2
  have hy := (abs_le.mp (ha y)).1
  have hs : Real.log (W x) / N - Real.log (W y) / N ≤ -γ := by
    linarith
  apply (Real.log_le_iff_le_exp (div_pos (hw x) (hw y))).mp
  rw [Real.log_div (hw x).ne' (hw y).ne']
  rw [← sub_div] at hs
  have := (div_le_iff₀ hN).mp hs
  linarith

theorem stationary_local_escape_bound {Ω : Type} [Fintype Ω]
    (P : Kernel Ω) (π : Distribution Ω) (hP : stochastic P)
    (hπ : pmf π) (hs : stationary P π)
    (x : Ω) (hx : 0 < π x) (B : Finset Ω) (hxB : x ∉ B) (ξ : ℝ)
    (hlocal : ∀ y, y ≠ x → y ∉ B → P x y = 0)
    (hsmall : ∀ y ∈ B, π y ≤ ξ * π x) :
    1 - P x x ≤ (B.card : ℝ) * ξ := by
  classical
  have htransition (y : Ω) (hy : y ∈ B) : P x y ≤ ξ := by
    apply (le_of_mul_le_mul_left _ hx)
    calc
      π x * P x y ≤ ∑ z, π z * P z y :=
        single_le_sum (fun z _ => mul_nonneg (hπ.1 z) ((hP z).1 y)) (mem_univ x)
      _ = π y := hs y
      _ ≤ π x * ξ := by simpa [mul_comm] using hsmall y hy
  have hdis : Disjoint B {x} := by simpa using hxB
  have hsum : (∑ y ∈ B, P x y) + P x x = 1 := by
    calc
      _ = ∑ y ∈ B ∪ {x}, P x y := by rw [sum_union hdis, sum_singleton]
      _ = ∑ y, P x y := by
        apply sum_subset (subset_univ _)
        intro y _ hy
        simp only [mem_union, mem_singleton, not_or] at hy
        exact hlocal y hy.2 hy.1
      _ = 1 := (hP x).2
  have hb : ∑ y ∈ B, P x y ≤ (B.card : ℝ) * ξ := by
    calc
      _ ≤ ∑ _ ∈ B, ξ := sum_le_sum htransition
      _ = _ := by simp
  linarith

private theorem run_nonnegative {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Kernel Ω) (hP : stochastic P) (x : Ω) :
    ∀ (t : ℕ) (y : Ω), 0 ≤ run P x t y := by
  intro t
  induction t with
  | zero =>
    intro y
    simp [run]
    split <;> norm_num
  | succ t ih =>
    intro y
    exact sum_nonneg fun z _ => mul_nonneg (ih z) ((hP z).1 y)

private theorem run_sum {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Kernel Ω) (hP : stochastic P) (x : Ω) (t : ℕ) :
    (∑ y, run P x t y) = 1 := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    simp only [run, advance]
    rw [sum_comm]
    simpa only [← mul_sum, (hP _).2, mul_one] using ih

private theorem step_le_one {Ω : Type} [Fintype Ω]
    (P : Kernel Ω) (hP : stochastic P) (x y : Ω) : P x y ≤ 1 := by
  simpa only [(hP x).2] using
    single_le_sum (s := univ) (fun z _ => (hP x).1 z) (mem_univ y)

private theorem run_stay_lower {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Kernel Ω) (hP : stochastic P) (x : Ω) (ε : ℝ)
    (hε : 1 - ε ≤ P x x) (t : ℕ) :
    1 - (t : ℝ) * ε ≤ run P x t x := by
  have hexit : 0 ≤ ε := by linarith [step_le_one P hP x x]
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have h1 : run P x t x * P x x ≤ run P x (t + 1) x :=
      single_le_sum (fun z _ => mul_nonneg (run_nonnegative P hP x t z) ((hP z).1 x))
        (mem_univ x)
    by_cases hsign : 0 ≤ 1 - (t : ℝ) * ε
    · have h2 := mul_le_mul_of_nonneg_right ih ((hP x).1 x)
      have h3 := mul_le_mul_of_nonneg_left hε hsign
      have h4 : 0 ≤ (t : ℝ) * ε ^ 2 := by positivity
      push_cast
      nlinarith only [h1, h2, h3, h4]
    · have h5 := run_nonnegative P hP x (t + 1) x
      push_cast
      linarith

theorem singleton_trap_distance {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Kernel Ω) (π : Distribution Ω) (hP : stochastic P) (hπ : pmf π)
    (x : Ω) (ε : ℝ) (hε : 1 - ε ≤ P x x)
    (t : ℕ) :
    1 - (t : ℝ) * ε - π x ≤ tv (run P x t) π := by
  have hrest (f : Ω → ℝ) :
      (∑ y ∈ univ.erase x, f y) + f x = ∑ y, f y := sum_erase_add univ f (mem_univ x)
  have hdiff : (∑ y ∈ univ.erase x, (π y - run P x t y)) = run P x t x - π x := by
    rw [sum_sub_distrib]
    linarith [hrest π, hrest (run P x t), hπ.2, run_sum P hP x t]
  have hrestAbs : run P x t x - π x ≤ ∑ y ∈ univ.erase x, |run P x t y - π y| := by
    rw [← hdiff]
    exact sum_le_sum fun y _ => by simpa only [neg_sub, neg_neg] using neg_le_neg (neg_abs_le (run P x t y - π y))
  unfold tv
  linarith [run_stay_lower P hP x ε hε t, le_abs_self (run P x t x - π x), hrest (fun y => |run P x t y - π y|)]

private theorem block_denominator_pos {Ω : Type} (w : Distribution Ω) (B : Finset Ω)
    (hw : ∀ x, 0 < w x) {y : Ω} (hy : y ∈ B) : 0 < ∑ z ∈ B, w z :=
  (hw y).trans_le (single_le_sum (fun z _ => (hw z).le) hy)

private theorem block_mass_le {Ω : Type} (w : Distribution Ω) (B : Finset Ω)
    (hw : ∀ x, 0 < w x) {y z : Ω} (hy : y ∈ B) (hz : z ∈ B) (ξ : ℝ)
    (hξ : 0 ≤ ξ) (hweight : w z ≤ ξ * w y) : blockMass w B z ≤ ξ := by
  classical
  unfold blockMass
  rw [ite_eq_left hz]
  apply (div_le_iff₀ (block_denominator_pos w B hw hy)).mpr
  exact hweight.trans (mul_le_mul_of_nonneg_left
    (single_le_sum (fun v _ => (hw v).le) hy) hξ)

private theorem block_mass_sum {Ω : Type} (w : Distribution Ω) (B : Finset Ω)
    (hw : ∀ x, 0 < w x) {y : Ω} (hy : y ∈ B) :
    (∑ z ∈ B, blockMass w B z) = 1 := by
  classical
  calc
    _ = ∑ z ∈ B, w z / ∑ v ∈ B, w v :=
      sum_congr rfl (fun z hz => by simp [blockMass, hz])
    _ = 1 := by rw [← sum_div, div_self (block_denominator_pos w B hw hy).ne']

theorem improving_block_draw {Ω : Type}
    (w : Distribution Ω) (hw : ∀ x, 0 < w x) (C : Ω → ℕ)
    (B : Finset Ω) (x y : Ω) (hy : y ∈ B) (_hbetter : C y < C x)
    (ξ : ℝ) (hξpos : 0 ≤ ξ) (hξ : ∀ z ∈ B, C x ≤ C z → w z ≤ ξ * w y) :
    (∑ z ∈ B, if C z < C x then blockMass w B z else 0) ≥
      1 - (B.card : ℝ) * ξ := by
  classical
  have hbad : (∑ z ∈ B, if C x ≤ C z then blockMass w B z else 0) ≤
      (B.card : ℝ) * ξ := by
    calc
      _ ≤ ∑ _ ∈ B, ξ := by
        apply sum_le_sum
        intro z hz
        split
        · rename_i hn
          exact block_mass_le w B hw hy hz ξ hξpos (hξ z hz hn)
        · exact hξpos
      _ = _ := by simp
  have hpart : (∑ z ∈ B, if C z < C x then blockMass w B z else 0) +
      (∑ z ∈ B, if C x ≤ C z then blockMass w B z else 0) = 1 := by
    rw [← sum_add_distrib, ← block_mass_sum w B hw hy]
    apply sum_congr rfl
    intro z _
    by_cases hz : C z < C x
    · simp [hz, Nat.not_le_of_gt hz]
    · simp [hz, Nat.le_of_not_gt hz]
  linarith

theorem increasing_block_draw {Ω : Type}
    (w : Distribution Ω) (hw : ∀ x, 0 < w x) (C : Ω → ℕ)
    (B : Finset Ω) (x : Ω) (hx : x ∈ B)
    (ξ : ℝ) (hξpos : 0 ≤ ξ) (hξ : ∀ z ∈ B, C x < C z → w z ≤ ξ * w x) :
    (∑ z ∈ B, if C x < C z then blockMass w B z else 0) ≤
      (B.card : ℝ) * ξ := by
  classical
  calc
    _ ≤ ∑ _ ∈ B, ξ := by
      apply sum_le_sum
      intro z hz
      split
      · rename_i hn
        exact block_mass_le w B hw hx hz ξ hξpos (hξ z hz hn)
      · exact hξpos
    _ = _ := by simp

theorem one_step_integer_drift {Ω : Type} [Fintype Ω]
    (P : Kernel Ω) (hP : stochastic P) (rank : Ω → ℕ)
    (x : Ω) (L : ℕ) (hL : ∀ y, rank y ≤ L)
    (p q : ℝ)
    (hdown : p ≤ probabilitySet (P x) (fun y => rank y < rank x))
    (hup : probabilitySet (P x) (fun y => rank x < rank y) ≤ q) :
    (∑ y, P x y * (rank y : ℝ)) - rank x ≤ -p + q * (L : ℝ) := by
  classical
  have hsum : (∑ y, P x y * (rank y : ℝ)) - (rank x : ℝ) =
      ∑ y, P x y * ((rank y : ℝ) - rank x) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, (hP x).2, one_mul]
  have hterm (y : Ω) : P x y * ((rank y : ℝ) - rank x) ≤
      -(if rank y < rank x then P x y else 0) +
        (if rank x < rank y then P x y else 0) * (L : ℝ) := by
    by_cases hlow : rank y < rank x
    · have hlow' : (rank y : ℝ) + 1 ≤ (rank x : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlow
      simp only [ite_eq_left hlow, ite_eq_right (not_lt_of_ge hlow.le), zero_mul, add_zero]
      have hi := mul_le_mul_of_nonneg_left (show (rank y : ℝ) - rank x ≤ -1 by linarith)
        ((hP x).1 y)
      simpa using hi
    · by_cases hhigh : rank x < rank y
      · simp only [ite_eq_right hlow, ite_eq_left hhigh, neg_zero, zero_add]
        have hh : (rank y : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL y
        exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) (rank x)])
          ((hP x).1 y)
      · have heq : rank y = rank x := le_antisymm (le_of_not_gt hhigh) (le_of_not_gt hlow)
        simp [heq]
  have hbound := sum_le_sum (s := univ) (fun y _ => hterm y)
  rw [← hsum, sum_add_distrib, sum_neg_distrib, ← sum_mul] at hbound
  have hprob (pred : Ω → Prop) [DecidablePred pred] :
      probabilitySet (P x) pred = ∑ y, if pred y then P x y else 0 := by
    unfold probabilitySet
    apply sum_congr rfl
    intro y _
    by_cases hy : pred y <;> simp [hy]
  rw [hprob] at hdown hup
  have hu := mul_le_mul_of_nonneg_right hup (Nat.cast_nonneg (α := ℝ) L)
  linarith only [hbound, hdown, hu]

private theorem survive_bounds {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Kernel Ω) (hP : stochastic P) (target : Ω) :
    ∀ (t : ℕ) (x : Ω), 0 ≤ survive P target x t ∧ survive P target x t ≤ 1 := by
  intro t
  induction t with
  | zero =>
    intro x
    by_cases hx : x = target <;> simp [survive, hx]
  | succ t ih =>
    intro x
    by_cases hx : x = target
    · simp [survive, hx]
    · simp only [survive, ite_eq_right hx]
      constructor
      · exact sum_nonneg fun y _ => mul_nonneg ((hP x).1 y) (ih y).1
      · calc
          _ ≤ ∑ y, P x y * 1 :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y).2 ((hP x).1 y)
          _ = 1 := by simp only [mul_one, (hP x).2]

theorem stopped_drift_tail {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Kernel Ω) (hP : stochastic P) (rank : Ω → ℕ)
    (target x : Ω) (htarget : rank target = 0) (δ : ℝ) (hδ : 0 < δ)
    (hdown : ∀ u, u ≠ target →
      (∑ y, P u y * (rank y : ℝ)) ≤ (rank u : ℝ) - δ)
    (t : ℕ) (ht : 0 < t) :
    survive P target x t ≤ (rank x : ℝ) / ((t : ℝ) * δ) := by
  apply (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr ht) hδ)).mpr
  rw [mul_comm]
  clear ht
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    by_cases hx : x = target
    · simp [survive, hx, htarget]
    · simp only [survive, ite_eq_right hx, Nat.cast_succ]
      rw [add_mul, one_mul, add_mul]
      have hsum : (((t : ℝ) * δ) * ∑ y, P x y * survive P target y t) ≤
          ∑ y, P x y * (rank y : ℝ) := by
        rw [mul_sum]
        apply sum_le_sum
        intro y _
        calc
          _ = P x y * (((t : ℝ) * δ) * survive P target y t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (ih y) ((hP x).1 y)
      have hstay : (∑ y, P x y * survive P target y t) ≤ 1 := by
        simpa only [survive, ite_eq_right hx] using (survive_bounds P hP target (t + 1) x).2
      have hδstay := mul_le_mul_of_nonneg_left hstay hδ.le
      linarith [hdown x hx]

theorem hit_and_stay_total_variation {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Kernel Ω) (π : Distribution Ω) (hP : stochastic P) (hπ : pmf π)
    (target start : Ω) (ε : ℝ) (hε : 1 - ε ≤ P target target) (t : ℕ) :
    tv (run P start t) π ≤
      survive P target start t + (t : ℝ) * ε + (1 - π target) := by
  have hbackward : ∀ (m : ℕ) (u v : Ω),
      run P u (m + 1) v = ∑ z, P u z * run P z m v := by
    intro m
    induction m with
    | zero =>
      intro u v
      simp only [run, advance, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq, sum_ite_eq']
      simp
    | succ m ih =>
      intro u v
      change (∑ y, run P u (m + 1) y * P y v) =
        ∑ z, P u z * ∑ y, run P z m y * P y v
      simp only [ih u, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro y _
      ring
  have hmiss : ∀ (m : ℕ) (u : Ω),
      1 - run P u m target ≤ survive P target u m + (m : ℝ) * ε := by
    intro m
    induction m with
    | zero =>
      intro u
      by_cases hu : u = target <;> simp [run, survive, hu]
    | succ m ih =>
      intro u
      by_cases hu : u = target
      · subst u
        have hs : survive P target target (m + 1) = 0 := by simp [survive]
        rw [hs, zero_add]
        linarith [run_stay_lower P hP target ε hε (m + 1)]
      · have hεpos : 0 ≤ ε := by linarith [step_le_one P hP target target]
        simp only [hbackward, survive, ite_eq_right hu, Nat.cast_succ]
        have hsum := sum_le_sum (s := univ) (fun z _ =>
          mul_le_mul_of_nonneg_left (ih z) ((hP u).1 z))
        simp only [mul_sub, mul_one, mul_add, ← mul_assoc, sum_sub_distrib,
          sum_add_distrib, ← sum_mul, (hP u).2, one_mul] at hsum
        linarith
  have hrest (f : Ω → ℝ) :
      (∑ y ∈ univ.erase target, f y) + f target = ∑ y, f y :=
    sum_erase_add univ f (mem_univ target)
  let p := run P start t
  have hp := run_sum P hP start t
  have hn : ∀ y, 0 ≤ p y := run_nonnegative P hP start t
  have hp' : p target ≤ 1 := by
    simpa only [show (∑ y, p y) = 1 from hp] using single_le_sum (s := univ)
      (fun y _ => hn y) (mem_univ target)
  have hπ' : π target ≤ 1 := by
    simpa only [hπ.2] using single_le_sum (s := univ) (fun y _ => hπ.1 y)
      (mem_univ target)
  have hself : |p target - π target| ≤ (1 - p target) + (1 - π target) := by
    apply abs_le.mpr
    exact ⟨by linarith, by linarith⟩
  have hother :
      (∑ y ∈ univ.erase target, |p y - π y|) ≤
        (∑ y ∈ univ.erase target, p y) + (∑ y ∈ univ.erase target, π y) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y _
    apply abs_le.mpr
    exact ⟨by linarith [hn y], by linarith [hπ.1 y]⟩
  change (∑ y, |p y - π y|) / 2 ≤ survive P target start t + (t : ℝ) * ε + (1 - π target)
  have hfinal := hmiss t start
  change 1 - p target ≤ _ at hfinal
  linarith [hself, hother, hrest p, hrest π, hrest (fun y => |p y - π y|), hπ.2,
    show (∑ y, p y) = 1 from hp, hfinal]

end NNISPRGapChallenge
