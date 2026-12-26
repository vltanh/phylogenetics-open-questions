module
public import SiteFilter.Cuts
@[expose] public noncomputable section
namespace SiteFilter
open Finset
open scoped Classical

variable {S : Type} [Fintype S] [DecidableEq S]

theorem third (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1) :
    3 * bound π ≤ variableMass π 3 := by
  let f (i j : S) := if i = j then 0 else π j
  have pos (i j : S) : 0 ≤ f i j := by unfold f;split;exact le_rfl;exact hn j
  have tot (i : S) : ∑ j, f i j = 1 - π i := by
    have h (j : S) : f i j = π j - (if i = j then π j else 0) := by
      unfold f;split <;> simp
    simp [h,sum_sub_distrib,hs]
  have sq (i : S) : ∑ j, pairTerm π j i ≤ π i * (1-π i)^2 := by
    rw [← tot i, sq, mul_sum, mul_sum]
    apply sum_le_sum
    intro j _
    have h := single_le_sum (f := f i) (fun z _ => pos i z) (mem_univ j)
    have e : pairTerm π j i = π i * (f i j * f i j) := by
      unfold pairTerm f
      by_cases a : i = j
      · subst j;simp
      simp [a,Ne.symm a]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (pos i j)) (hn i)
  have h := sum_le_sum (s := univ) (fun i _ => sq i)
  rw [sum_comm] at h
  simp_rw [pair_sum π hs] at h
  have e : (∑ i, π i*(1-π i)^2) = variableMass π 3 - 2 * bound π := by
    unfold variableMass bound
    rw [show 1 - (∑ s, π s ^ 3) = ∑ s, (π s - π s ^ 3) from by
      rw [sum_sub_distrib,hs],mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [e] at h
  unfold bound at *
  linarith

theorem rate_le (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    (pos : 0 < variableMass π 3) : 0 ≤ rate π ∧ rate π ≤ 1/3 := by
  unfold rate
  exact ⟨div_nonneg (bound_nonneg π hn hs) pos.le,
    (div_le_iff₀ pos).mpr (by linarith [third π hn hs])⟩

omit [DecidableEq S] in
lemma mass_mono (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    {n m : ℕ} (le : n ≤ m) : variableMass π n ≤ variableMass π m := by
  apply sub_le_sub_left
  exact sum_le_sum fun i _ => pow_le_pow_of_le_one (hn i) (freq_le_one π hn hs i) le

theorem active (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    (pos : 0 < variableMass π 3) (c : Cuts) :
    conditionalWrong π c ≤ rate π * variableMass π (blocks c) := by
  obtain ⟨nz,h⟩ := components c
  have r := (rate_le π hn hs pos).1
  rcases h with ⟨h1,h2⟩|h
  · have u := mass_mono π hn hs nz
    have v : variableMass π 1 = 0 := by simp [variableMass,hs]
    rw [v] at u
    simpa [conditionalWrong,h1,h2] using mul_nonneg r u
  calc
    conditionalWrong π c ≤ bound π := conditional_wrong_le π hn hs c
    _ = rate π * variableMass π 3 := (div_mul_cancel₀ _ pos.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (mass_mono π hn hs h) r

theorem selected (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    (pos : 0 < variableMass π 3) (w : Cuts → ℝ) (hw : ∀ c, 0 ≤ w c)
    (keep : ℝ) (v : 0 < keep)
    (large : ∑ c, w c * variableMass π (blocks c) ≤ keep) :
    (∑ c, w c * conditionalWrong π c) / keep ≤ rate π := by
  rw [div_le_iff₀ v]
  apply le_trans _ (mul_le_mul_of_nonneg_left large (rate_le π hn hs pos).1)
  rw [mul_sum]
  exact sum_le_sum fun c _ => by
    rw [mul_left_comm (rate π)]
    exact mul_le_mul_of_nonneg_left (active π hn hs pos c) (hw c)

theorem attain (π : S → ℝ) :
    conditionalWrong π boundaryCuts / variableMass π (blocks boundaryCuts) = rate π := by
  have e : blocks boundaryCuts = 3 := by decide +kernel
  rw [boundary_wrong_mass,e];rfl

theorem uniform : bound dna = 3/16 ∧ rate dna = 1/5 ∧
    bound binary = 1/4 ∧ rate binary = 1/3 := by
  norm_num [rate,variableMass,bound,dna,binary]

end SiteFilter
