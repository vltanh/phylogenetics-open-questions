import SequenceRebirth.Binomial
import SequenceRebirth.Dynamics
import SequenceRebirth.Subsequence

noncomputable section
open scoped BigOperators Classical

namespace SequenceRebirth

theorem noRebirthKernel_initial {α : Type*} [DecidableEq α] (x y : List α) :
    noRebirthKernel (fun a b : α => if a = b then (1 : ℝ) else 0) 1 1 0 x y =
      if x = y then 1 else 0 := by
  unfold noRebirthKernel
  rw [subsetWeight_initial]
  by_cases hlen : x.length = y.length
  · rw [if_pos hlen, one_mul, subseqScore_identity_full x y hlen]
  · have hxy : x ≠ y := fun h => hlen (congrArg List.length h)
    simp [hlen, hxy]

theorem rebirthKernel_initial {α : Type*} [DecidableEq α]
    (eta : List α → ℝ) (x y : List α) :
    rebirthKernel (fun a b : α => if a = b then (1 : ℝ) else 0) 1 1 0 eta x y =
      if x = y then 1 else 0 := by
  simp [rebirthKernel, noRebirthKernel_initial, noRebirthSurvival]

theorem concrete_rebirthKernel_initial {α : Type*} [DecidableEq α]
    (L : ℕ) (death p : ℝ) (eta : List α → ℝ) (x y : List α) :
    rebirthKernel (fun a b : α => if a = b then (1 : ℝ) else 0)
      (globalWeight L death p 0) (surviveWeight death p 0)
      (eraseWeight death p 0) eta x y = if x = y then 1 else 0 := by
  simpa [globalWeight, surviveWeight, eraseWeight] using rebirthKernel_initial eta x y

theorem subsetWeight_nonneg {C A D : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (n m : ℕ) : 0 ≤ subsetWeight C A D n m := by
  unfold subsetWeight
  split_ifs <;> positivity

theorem subsetWeight_total (C A D : ℝ) (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1), subsetWeight C A D n m * (n.choose m : ℝ)) =
      noRebirthSurvival C A D n := by
  unfold noRebirthSurvival
  rw [add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  simp only [subsetWeight, if_pos hmn]
  ring

theorem noRebirthKernel_length_mass {α β : Type*} [Fintype β]
    (P : α → β → ℝ) (hP : ∀ a, ∑ b : β, P a b = 1)
    (C A D : ℝ) (x : List α) (m : ℕ) :
    wordSum m (noRebirthKernel P C A D x) =
      subsetWeight C A D x.length m * (x.length.choose m : ℝ) := by
  calc
    _ = wordSum m (fun y => subsetWeight C A D x.length m * subseqScore P x y) := by
      apply wordSum_congr
      intro y hy
      simp [noRebirthKernel, hy]
    _ = subsetWeight C A D x.length m * wordSum m (subseqScore P x) :=
      wordSum_scale _ _ _
    _ = _ := by rw [subseqScore_word_mass P hP]

theorem noRebirthKernel_total {α β : Type*} [Fintype β]
    (P : α → β → ℝ) (hP : ∀ a, ∑ b : β, P a b = 1)
    (C A D : ℝ) (x : List α) (L : ℕ) (hx : x.length ≤ L) :
    (∑ m ∈ Finset.range (L + 1), wordSum m (noRebirthKernel P C A D x)) =
      noRebirthSurvival C A D x.length := by
  simp_rw [noRebirthKernel_length_mass P hP]
  have he : (∑ m ∈ Finset.range (x.length + 1),
      subsetWeight C A D x.length m * (x.length.choose m : ℝ)) =
      ∑ m ∈ Finset.range (L + 1),
        subsetWeight C A D x.length m * (x.length.choose m : ℝ) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro m hm hnot
    have hlarge : ¬m ≤ x.length := by
      simpa only [Finset.mem_range, Nat.lt_succ_iff] using hnot
    simp [subsetWeight, hlarge]
  rw [← he, subsetWeight_total]

theorem noRebirthKernel_nonneg {α β : Type*} (P : α → β → ℝ)
    (hP : ∀ a b, 0 ≤ P a b) {C A D : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (x : List α) (y : List β) :
    0 ≤ noRebirthKernel P C A D x y := by
  exact mul_nonneg (subsetWeight_nonneg hC hA hD _ _) (subseqScore_nonneg P hP x y)

theorem rebirthKernel_nonneg {α β : Type*} (P : α → β → ℝ)
    (hP : ∀ a b, 0 ≤ P a b) {C A D : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (eta : List β → ℝ) (heta : ∀ y, 0 ≤ eta y) (x : List α)
    (hsurvive : noRebirthSurvival C A D x.length ≤ 1) (y : List β) :
    0 ≤ rebirthKernel P C A D eta x y := by
  exact add_nonneg (noRebirthKernel_nonneg P hP hC hA hD x y)
    (mul_nonneg (heta y) (sub_nonneg.mpr hsurvive))

theorem rebirthKernel_total {α β : Type*} [Fintype β]
    (P : α → β → ℝ) (hP : ∀ a, ∑ b : β, P a b = 1)
    (C A D : ℝ) (eta : List β → ℝ) (L : ℕ)
    (heta : (∑ m ∈ Finset.range (L + 1), wordSum m eta) = 1)
    (x : List α) (hx : x.length ≤ L) :
    (∑ m ∈ Finset.range (L + 1), wordSum m (rebirthKernel P C A D eta x)) = 1 := by
  have hw (m : ℕ) : wordSum m (rebirthKernel P C A D eta x) =
      wordSum m (noRebirthKernel P C A D x) +
        (1 - noRebirthSurvival C A D x.length) * wordSum m eta := by
    unfold rebirthKernel
    rw [wordSum_add]
    congr 1
    simpa only [mul_comm] using wordSum_scale m
      (1 - noRebirthSurvival C A D x.length) eta
  simp_rw [hw]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, heta,
    noRebirthKernel_total P hP C A D x L hx]
  ring

theorem binomialWordMass_total {α : Type*} [Fintype α]
    (L : ℕ) (p : ℝ) (pi : α → ℝ) (hpi : ∑ a, pi a = 1) :
    (∑ m ∈ Finset.range (L + 1),
      wordSum m (equilibriumWordMass (binomialLength L p) pi)) = 1 := by
  simp_rw [equilibriumWordMass_length_mass _ pi hpi]
  exact binomialLength_sum L p

theorem concrete_rebirthKernel_nonneg {α : Type*} [Fintype α]
    (L : ℕ) {death p t : ℝ} (hd : 0 ≤ death) (hp : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t)
    (pi : α → ℝ) (hpi : ∀ a, 0 ≤ pi a)
    (P : α → α → ℝ) (hP : ∀ a b, 0 ≤ P a b) (x y : List α) (hx : x.length ≤ L) :
    0 ≤ rebirthKernel P (globalWeight L death p t) (surviveWeight death p t)
      (eraseWeight death p t) (equilibriumWordMass (binomialLength L p) pi) x y := by
  have hw := weights_nonneg L hd hp hp1 ht
  apply rebirthKernel_nonneg P hP (le_of_lt hw.1) (le_of_lt hw.2.1) hw.2.2
  · intro z
    exact mul_nonneg (binomialLength_nonneg L z.length (le_of_lt hp) (le_of_lt hp1))
      (iidWordWeight_nonneg pi hpi z)
  · exact noRebirthSurvival_le_one L x.length hx hd hp hp1 ht

theorem concrete_rebirthKernel_total {α : Type*} [Fintype α]
    (L : ℕ) (death p t : ℝ) (pi : α → ℝ) (hpi : ∑ a, pi a = 1)
    (P : α → α → ℝ) (hP : ∀ a, ∑ b, P a b = 1) (x : List α) (hx : x.length ≤ L) :
    (∑ m ∈ Finset.range (L + 1), wordSum m
      (rebirthKernel P (globalWeight L death p t) (surviveWeight death p t)
        (eraseWeight death p t) (equilibriumWordMass (binomialLength L p) pi) x)) = 1 := by
  exact rebirthKernel_total P hP _ _ _ _ L (binomialWordMass_total L p pi hpi) x hx

end SequenceRebirth
