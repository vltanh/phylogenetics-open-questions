import SequenceRebirth.Kernel
import SequenceRebirth.Thinning

noncomputable section
open scoped BigOperators Classical

namespace SequenceRebirth

theorem wordSum_sub {α : Type*} [Fintype α] (n : ℕ) (f g : List α → ℝ) :
    wordSum n (fun x => f x - g x) = wordSum n f - wordSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
      simp only [wordSum]
      simp_rw [ih]
      exact Finset.sum_sub_distrib

theorem average_completion {α β : Type*} [Fintype α]
    (L : ℕ) (mass : List α → ℝ) (P : α → β → ℝ) (C A D : ℝ)
    (eta : List β → ℝ) (y : List β)
    (hnorm : (∑ n ∈ Finset.range (L + 1), wordSum n mass) = 1) :
    finiteWordAverage L mass (fun x => rebirthKernel P C A D eta x y) =
      finiteWordAverage L mass (fun x => noRebirthKernel P C A D x y) +
        eta y * (1 - finiteWordAverage L mass
          (fun x => noRebirthSurvival C A D x.length)) := by
  have hterm (n : ℕ) :
      wordSum n (fun x => mass x * rebirthKernel P C A D eta x y) =
      wordSum n (fun x => mass x * noRebirthKernel P C A D x y) +
        eta y * (wordSum n mass -
          wordSum n (fun x => mass x * noRebirthSurvival C A D x.length)) := by
    rw [← wordSum_sub, ← wordSum_scale, ← wordSum_add]
    apply congrArg (wordSum n)
    funext x
    unfold rebirthKernel
    ring
  unfold finiteWordAverage
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hnorm]

theorem binomial_average_survival {α : Type*} [Fintype α]
    (L : ℕ) (p C A D : ℝ) (pi : α → ℝ) (hpi : ∑ a, pi a = 1)
    (hAD : 1 - p + p * D = A * (1 - p)) :
    finiteWordAverage L (equilibriumWordMass (binomialLength L p) pi)
      (fun x => noRebirthSurvival C A D x.length) = C * A ^ L := by
  have hterm (n : ℕ) :
      wordSum n (fun x => equilibriumWordMass (binomialLength L p) pi x *
        noRebirthSurvival C A D x.length) =
      C * (binomialLength L p n * (A + D) ^ n) := by
    calc
      _ = wordSum n (fun x =>
          (C * (binomialLength L p n * (A + D) ^ n)) * iidWordWeight pi x) := by
        apply wordSum_congr
        intro x hx
        simp only [equilibriumWordMass, noRebirthSurvival, hx]
        ring
      _ = (C * (binomialLength L p n * (A + D) ^ n)) *
          wordSum n (iidWordWeight pi) := wordSum_scale _ _ _
      _ = _ := by rw [iidWordWeight_mass pi hpi, mul_one]
  unfold finiteWordAverage
  simp_rw [hterm]
  rw [← Finset.mul_sum, binomialLength_pgf]
  have hbase : 1 - p + p * (A + D) = A := by nlinarith
  rw [hbase]

theorem newborn_cohort_survival {α : Type*} [Fintype α]
    (L : ℕ) (death t : ℝ) {p : ℝ} (hp : p ≠ 0) (hp1 : p < 1)
    (pi : α → ℝ) (hpi : ∑ a, pi a = 1) :
    finiteWordAverage L (equilibriumWordMass (binomialLength L p) pi)
      (fun x => noRebirthSurvival (globalWeight L death p t)
        (surviveWeight death p t) (eraseWeight death p t) x.length) =
      Real.exp (-death * L * t) := by
  have hAD : 1 - p + p * eraseWeight death p t =
      surviveWeight death p t * (1 - p) := by
    have h := newborn_transform (death := death) (t := t) (z := 0) hp
    simpa using h
  rw [binomial_average_survival L p _ _ _ pi hpi hAD, equilibrium_decay L death t hp1]

theorem concrete_noRebirth_eigen {α : Type*} [Fintype α]
    (L : ℕ) (death t : ℝ) {p : ℝ} (hp : p ≠ 0) (hp1 : p < 1)
    (pi : α → ℝ) (hpi : ∑ a, pi a = 1)
    (P : α → α → ℝ) (hmap : ∀ b, ∑ a, pi a * P a b = pi b)
    (y : List α) (hy : y.length ≤ L) :
    finiteWordAverage L (equilibriumWordMass (binomialLength L p) pi)
      (fun x => noRebirthKernel P (globalWeight L death p t)
        (surviveWeight death p t) (eraseWeight death p t) x y) =
      Real.exp (-death * L * t) * equilibriumWordMass (binomialLength L p) pi y := by
  have hAD : 1 - p + p * eraseWeight death p t =
      surviveWeight death p t * (1 - p) := by
    have h := newborn_transform (death := death) (t := t) (z := 0) hp
    simpa using h
  unfold finiteWordAverage
  rw [iid_binomial_noRebirth_eigen pi pi P hpi hmap L p _ _ _ hAD y hy,
    equilibrium_decay L death t hp1]

theorem concrete_rebirth_stationary {α : Type*} [Fintype α]
    (L : ℕ) (death t : ℝ) {p : ℝ} (hp : p ≠ 0) (hp1 : p < 1)
    (pi : α → ℝ) (hpi : ∑ a, pi a = 1)
    (P : α → α → ℝ) (hmap : ∀ b, ∑ a, pi a * P a b = pi b)
    (y : List α) (hy : y.length ≤ L) :
    finiteWordAverage L (equilibriumWordMass (binomialLength L p) pi)
      (fun x => rebirthKernel P (globalWeight L death p t)
        (surviveWeight death p t) (eraseWeight death p t)
        (equilibriumWordMass (binomialLength L p) pi) x y) =
      equilibriumWordMass (binomialLength L p) pi y := by
  rw [average_completion L _ P _ _ _ _ y (binomialWordMass_total L p pi hpi),
    concrete_noRebirth_eigen L death t hp hp1 pi hpi P hmap y hy,
    newborn_cohort_survival L death t hp hp1 pi hpi]
  ring

end SequenceRebirth
