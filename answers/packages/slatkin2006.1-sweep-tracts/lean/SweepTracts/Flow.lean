module

public import SweepTracts.Tags

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- `lem:blocks` Class mass recurrence for independently sampled parental rows. -/
theorem selected_flow (B : ℕ) (t : ℝ) (g : ℕ → A → Bool)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hg : compatible B g)
    (x y : A) (c : Bool) (R : ℝ) (hR : 0 < R) :
    classFlow B t (R/Fintype.card A) (1/R)
      (fun i => frequency (g i) c) (tagged (trial t g) g x y c)
      (mergers (trial t g) g x y c) := by
  let P := trial t g
  let : Nonempty A := ⟨x⟩
  have h₀ : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hl (i : ℕ) (hi : i ≤ B) (j) (hj : j < i) : rowLaw (P j) :=
    selected_stochastic t (g j) (g (j+1)) ht ht' (hg.2 _ (hj.trans_le hi))
  refine ⟨by simp [mergers],?_,?_,?_⟩
  · cases c <;> simp [tagged,alive,bit,frequency,hg.1,h₀.ne']
  · intro i hi
    constructor
    · rw [← alive_zero P x y i]
      exact alive_mono _ _ _ _ (hl i hi) _ _ (fun u _ => (bit_range (g i) c u).1)
    · exact le_trans (alive_mono _ _ _ _ (hl i hi) _ _
        (fun u _ => (bit_range (g i) c u).2)) (alive_one _ _ _ _ (hl i hi))
  intro i hi
  have h := hl i hi.le
  have hp := hl B le_rfl i hi
  let M := merged (P i) (g (i+1)) c
  let X := fun (u : A) (_ : A) => bit (g (i+1)) c u
  have hz : mergers P g x y c (i+1) = mergers P g x y c i + alive P x y i M := by
    rw [mergers,mergers,Finset.sum_range_succ]
  change mergers P _ _ _ _ _ ≤ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [hz]
    apply le_add_of_nonneg_right
    rw [← alive_zero P x y i]
    exact alive_mono _ _ _ _ h _ _ (fun u v => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hp.1 _ _) (hp.1 _ _)) (bit_range ..).1)
  · have he : (fun u v => stopped (P i) X u v + M u v) =
        fun (u : A) (_ : A) => t * bit (g i) c u + (1-t)*frequency (g (i+1)) c * 1 := by
      ext u v
      simp only [mul_one]
      exact (stopped_decomp (P i) hp u v (bit (g (i+1)) c)).trans
        (selected_class _ _ _ _ _ (hg.2 i hi u))
    have he' := congrArg (alive P x y i) he
    rw [alive_add,alive_add,alive_scale,alive_scale] at he'
    change alive P x y i (stopped (P i) X) + mergers P g x y c (i+1) ≤
      t * alive P x y i (fun u _ => bit (g i) c u) + _ + mergers P g x y c i
    rw [hz]
    linarith only [he',mul_le_of_le_one_right
      (mul_nonneg (sub_nonneg.mpr ht') (bit_fraction (g (i+1)) c).1)
      (alive_one P x y i h)]
  · intro hc
    rw [hz]
    apply add_le_add_right
    refine le_trans (b := alive P x y i (fun _ _ => 1/R * 1)) ?_ ?_
    · exact alive_mono _ _ _ _ h _ _ (fun u v => by
        rw [mul_one]
        exact common_merger t (g i) (g (i+1)) ht ht' (hg.2 i hi) c R hR hc u v)
    rw [alive_scale]
    exact mul_le_of_le_one_right (by positivity) (alive_one P x y i h)

/-- `lem:blocks` First-merger bound conditional on regular class frequencies. -/
theorem sweep_upper (B m k : ℕ) (hk : B ≤ k*m) (t u R : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hR : 0 < R)
    (g : ℕ → A → Bool) (hg : compatible B g)
    (hreg : ∀ c, regularFrequency B m (R/Fintype.card A) u (fun i => frequency (g i) c))
    (x y : A) (hxy : x ≠ y) :
    1 - selectedFailure t g B x y ≤ 2*k*blockCost m t u (1/R) := by
  have hs (c : Bool) := total_loss B m t _ u _ _ _ _ ht ht' hu (by positivity : 0 ≤ 1/R)
    (selected_flow B t g ht ht' hg x y c R hR) (hreg c) k hk
  have he := cumulative (trial t g) g x y B (fun i hi =>
    selected_stochastic t (g i) (g (i+1)) ht ht' (hg.2 i hi))
  rw [alive_distinct _ _ _ _ hxy] at he
  unfold selectedFailure
  linarith only [he,hs true,hs false]

end SweepTracts
