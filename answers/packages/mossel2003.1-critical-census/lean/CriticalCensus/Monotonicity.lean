module

public import CriticalCensus.ProductLaw
public import CriticalCensus.Atomic

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem forest_exchange {q : ℕ} {M : Channel (q+1)} (hM : Stochastic M)
    (b n : ℕ) (xs ys : Level (q+1)) (g : Level (q+1) → Level (q+1) → ℝ) :
    forest b M n xs (fun u => forest b M n ys (g u)) =
      forest b M n ys (fun v => forest b M n xs (fun u => g u v)) := by
  have hp := product_law (b := b) hM 0
  obtain ⟨P, hP⟩ := finite_representation hp (Nat.zero_le n) xs
  obtain ⟨Q, hQ⟩ := finite_representation hp (Nat.zero_le n) ys
  unfold describes at hP hQ
  simp only [hP, hQ, FinLaw.avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem forest_perm {q : ℕ} {M : Channel (q+1)} (hM : Stochastic M)
    (b n : ℕ) {xs ys : Level (q+1)} (h : xs.Perm ys) (f : Counts (q+1) → ℝ) :
    forest b M n xs (fun u => f (counts u)) =
      forest b M n ys (fun v => f (counts v)) := by
  induction h generalizing f with
  | nil => rfl
  | @cons i xs ys _ ih =>
    change forest b M n ([i] ++ xs) _ = forest b M n ([i] ++ ys) _
    rw [forest_append hM, forest_append hM]
    simp only [counts_append]
    exact congrArg _ (funext fun u => ih (fun c => f (counts u + c)))
  | swap i j xs =>
    change forest b M n ([j] ++ ([i] ++ xs)) _ = forest b M n ([i] ++ ([j] ++ xs)) _
    rw [forest_append hM, forest_append hM]
    simp only [forest_append hM, counts_append]
    simpa only [add_left_comm] using forest_exchange hM b n [j] [i] (fun u v =>
      forest b M n xs (fun t => f (counts u + (counts v + counts t))))
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

theorem census_antitone {q : ℕ} {M : Channel (q+1)} (hM : Stochastic M)
    (b : ℕ) (i j : Fin (q+1)) : Antitone (fun n => distance b M n i j) := by
  classical
  apply antitone_nat_of_succ_le
  intro n
  apply distance_le
  intro f hf
  let g : Counts (q+1) → ℝ := fun c =>
    if h : ∃ xs, counts xs = c then forest b M 1 h.choose (fun t => f (counts t)) else 0
  have hg : box g := by
    intro c
    unfold g
    split
    · exact forest_box hM b 1 _ (fun t => hf (counts t))
    · exact ⟨le_rfl, zero_le_one⟩
  have htest (xs : Level (q+1)) :
      forest b M 1 xs (fun t => f (counts t)) = g (counts xs) := by
    have h : ∃ ys, counts ys = counts xs := ⟨xs, rfl⟩
    unfold g
    rw [dite_eq_left h]
    exact forest_perm hM b 1
      (List.perm_iff_count.mpr fun k => congrFun h.choose_spec.symm k) f
  have hstep (k : Fin (q+1)) : law b M (n+1) k f = law b M n k g := by
    rw [law, forest_split, law]
    exact congrArg _ (funext htest)
  rw [hstep, hstep]
  exact le_distance hM b n i j hg

end CriticalCensus
