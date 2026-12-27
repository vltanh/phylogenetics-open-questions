module

public import StarVariance.Recursion

set_option maxHeartbeats 1000000
@[expose] public section
namespace StarVariance

lemma avg_perm (m : ℕ) (f : Reward) (e : Equiv.Perm (Fin 3)) :
    avg m (fun x => f (x ∘ e)) = avg m f := by
  suffices ∀ a, singleWalk uniform (fun x => f (x ∘ e)) m a =
      singleWalk uniform f m (a ∘ e) from this zeroCounts
  induction m with
  | zero => intro; rfl
  | succ m ih =>
    intro a
    rw [singleWalk,singleWalk]
    refine Fintype.sum_equiv e.symm _ _ fun i => ?_
    rw [ih]
    have h : inc a i ∘ e = inc (a ∘ e) (e.symm i) := by
      funext j
      simp [inc, Equiv.eq_symm_apply]
    rw [h]
    rfl

lemma avg_add (m : ℕ) (f g : Reward) :
    avg m (fun x => f x + g x) = avg m f + avg m g := by
  simpa using avg_linear m f g 1 1

lemma rotate_score (m : ℕ) (f : Reward)
    (h : ∀ x (e : Equiv.Perm (Fin 3)), f (x ∘ e) = f x) (j : Fin 3) :
    avg m (fun x => coordinate m j x * f x) = degreeTwo m f := by
  unfold degreeTwo
  rw [← avg_perm _ (fun x => kernelTwo m x * f x) (Equiv.swap 0 j)]
  apply avg_eq
  intro x _
  rw [h]
  simp [coordinate, kernelTwo,score]

theorem radial_score (m : ℕ) (f : Reward)
    (h : ∀ x (e : Equiv.Perm (Fin 3)), f (x ∘ e) = f x) :
    degreeTwo m f = avg m (fun x => pearsonExcess m x * f x) := by
  let g (j : Fin 3) (x : Counts) := coordinate m j x * f x
  have he : avg m (fun x => g 0 x + (g 1 x + g 2 x)) =
      avg m (fun x => 3 * (pearsonExcess m x * f x)) := by
    apply avg_eq
    intro x hx
    dsimp [g]
    rw [← hx]
    simp [coordinate,pearsonExcess, Fin.sum_univ_succ]
    ring
  rw [avg_add,avg_add,avg_mul] at he
  have hg (j) : avg m (g j) = degreeTwo m f := rotate_score m f h j
  rw [hg,hg,hg] at he
  linarith

lemma reject_symm (m : ℕ) (t : ℚ) (x : Counts) (e : Equiv.Perm (Fin 3)) :
    reject m t (x ∘ e) = reject m t x := by
  have h : (∑ i, ((x ∘ e) i : ℚ)^2) = ∑ i, (x i : ℚ)^2 :=
    Equiv.sum_comp e (fun i => (x i : ℚ)^2)
  unfold reject indicator pearsonRule
  rw [h]

theorem pearson_lower (m : ℕ) (t : ℚ) :
    m * ((t-2)*prob m t) ≤ degreeTwo m (reject m t) := by
  rw [radial_score _ _ (reject_symm _ _), ← mul_assoc,prob,← avg_mul]
  apply avg_mono
  intro a _
  unfold reject indicator pearsonRule
  simp only [decide_eq_true_eq]
  split
  · unfold pearsonExcess
    simp only [mul_one]
    linarith
  · simp

lemma prob_pos (m : ℕ) (t : ℚ) : 0 ≤ prob m t := by
  have hz : avg m (fun _ => 0) = 0 := by simpa using avg_mul m 0 (reject m t)
  rw [← hz]
  exact avg_mono m fun _ _ => by unfold reject indicator; split <;> norm_num

end StarVariance
