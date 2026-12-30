module

public import StickyStar.AllCuts

@[expose] public section
namespace StickyStar
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]

variable [Nonempty (Frame X)] {I : Type*} [Fintype I]

omit [Nonempty (Frame X)] in
private theorem on_star (u : Array X) (σ : Equiv.Perm X) :
    (distance (fun _ _ => 0) (relabel σ u))^2 ≤ (oscillation u)^2 := by
  rw [distance_from_star]
  have h : oscillation (relabel σ u) ≤ oscillation u := by
    unfold oscillation
    obtain ⟨e,he⟩ := fmax_attained (fun p : Edge X => relabel σ u p.1.1 p.1.2)
    obtain ⟨f,hf⟩ := fmin_attained (fun p : Edge X => relabel σ u p.1.1 p.1.2)
    rw [he,hf]
    exact difference_le_oscillation u (σ.symm.injective.ne e.2) (σ.symm.injective.ne f.2)
  exact pow_le_pow_left₀ (oscillation_nonneg _) h _

private theorem choose_frame (u : Array X) (hu : Ultrametric u) :
    ∃ t : Frame X, ∀ σ : Equiv.Perm X, ∀ v : Array X,
    (distance (fun _ _ => 0) (relabel σ u))^2 + 2 * oscillation u *
      localSupport v (frameAction σ t 0) (frameAction σ t 1) (frameAction σ t 2)
      ≤ (distance v (relabel σ u))^2 := by
  rcases (oscillation_nonneg u).eq_or_lt with z|p
  · obtain ⟨t⟩ := ‹Nonempty (Frame X)›
    refine ⟨t,fun σ v => ?_⟩
    have e := on_star u σ
    rw [← z] at e ⊢
    simpa using e.trans (by simpa using sq_nonneg (distance v (relabel σ u)))
  · obtain ⟨t,h,g,k⟩ := ultrametric_extreme_frame u hu p
    exact ⟨t,fun σ v => (add_le_add_left (on_star u σ) _).trans
      (relabeled_extreme_square u v t h g k σ)⟩

theorem relabeling_bound [DecidableEq I] (u : I → Array X) (hu : ∀ i, Ultrametric (u i))
    (B : ℝ) (hb : 0 < B) (hr : ∀ i, oscillation (u i) ≤ B) :
    risk (fun σ : I → Equiv.Perm X => ¬ isolatedStar (fun i => relabel (σ i) (u i))) ≤
      2*((1+Real.exp (-(∑ i, oscillation (u i)/B) /
        (32*((coords X).card : ℝ))))^(coords X).card - 1) := by
  let w := fun i => oscillation (u i)/B
  choose t ht using fun i => choose_frame (u i) (hu i)
  apply all_cuts w (fun i => div_nonneg (oscillation_nonneg _) hb.le)
    (fun i => (div_le_one hb).mpr (hr i)) t
  intro σ hbad
  by_contra! he
  apply hbad
  intro v hv gap
  have pos := cut_suffices w (fun i => frameAction (σ i) (t i)) he v hv gap
  let f := fun i => frameAction (σ i) (t i)
  have lhs := mul_pos (show 0 < 2*B by positivity) pos
  apply lt_of_lt_of_le (lt_add_of_pos_right _ lhs)
  unfold supportScore sampleLoss
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply le_trans _ (ht i (σ i) v)
  apply le_of_eq
  unfold w
  field_simp

end
end StickyStar
