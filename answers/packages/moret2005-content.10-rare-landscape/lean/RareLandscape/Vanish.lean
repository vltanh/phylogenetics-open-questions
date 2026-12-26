module

public import RareLandscape.Trial

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

open Real

lemma entropy_control (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hv : 0 < p → 0 < q) :
    p * log q ≤ p * log p - p + q := by
  rcases hp.eq_or_lt with h|h
  · simpa [← h]
  have hq' := hv h
  have hi := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq' h)) hp
  rw [log_div hq'.ne' h.ne',mul_sub p (q / p),mul_div_cancel₀ _ h.ne'] at hi
  linarith

lemma score_constant_bound {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S] [Fintype X] [DecidableEq X]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (ε : ℝ) (t : Times V)
    (he : 0 ≤ ε) (ht : ValidTime P F T ε t) :
    FitScore P F T ε t ≤
      (∑ g, (TrueLaw P ε (fun _ => g) * log (TrueLaw P ε (fun _ => g)) -
        TrueLaw P ε (fun _ => g))) + ∑ g, FittedLaw P F T t (fun _ => g) := by
  classical
  let f := fun g : S => (fun _ : X => g)
  let u := fun y => TrueLaw P ε y * log (FittedLaw P F T t y)
  have hi : Set.InjOn f (univ : Finset S) := fun _ _ _ _ h => (const_inj T _ _).mp h
  calc
    _ ≤ ∑ y ∈ univ.image f, u y :=
      sum_le_sum_of_subset_of_nonpos (subset_univ _) fun y _ _ =>
        mul_nonpos_of_nonneg_of_nonpos (truth_nonneg P ε he y)
          (log_nonpos (fit_probability P F T t ht.1 y).1 (fit_probability P F T t ht.1 y).2)
    _ ≤ _ := by
      rw [sum_image hi,← sum_add_distrib]
      exact sum_le_sum fun g _ => entropy_control _ _ (truth_nonneg P ε he _)
        (fit_probability P F T t ht.1 _).1 (ht.2 _)

/-- `lem:competitive` Competitive fits must have vanishing total length. -/
lemma competitive_vanish {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S] [Fintype X] [DecidableEq X]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (hs : 2 ≤ Fintype.card S)
    {I : Type*} {l : Filter I} {ε : I → ℝ} (he : Ray l ε)
    (t : I → Times V) (hv : ∀ᶠ i in l, ValidTime P F T (ε i) (t i))
    (hc : ∀ᶠ i in l, FitScore P F T (ε i) (fun _ => ε i) - ε i ≤ FitScore P F T (ε i) (t i)) :
    Tendsto (fun i => Length T (t i)) l (𝓝 0) := by
  have ht : Tendsto (fun i => FitScore P F T (ε i) (fun _ => ε i) - ε i) l (𝓝 (C0 P)) := by
    have hz (a : ℝ) : scaled a (fun _ => 1 : Times V) = (fun _ => a) := by
      funext e; simp [scaled]
    simpa only [hz,sub_zero] using ((trial_score P F T (fun _ => 1) (by simp) he).sub he.lim)
  let p := fun (g : S) i => TrueLaw P (ε i) (fun _ => g)
  have hp : Tendsto (fun i => ∑ g, (p g i * log (p g i) - p g i)) l (𝓝 (C0 P - 1)) := by
    rw [C0, ← P.total, ← sum_sub_distrib]
    refine tendsto_finsetSum _ (fun g _ => ?_)
    have h := (true_constant P he.lim g).tends he
    exact (h.mul (h.log (P.positive _).ne')).sub h
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro δ hδ
    filter_upwards [hv] with i hi using hδ.trans_le (length_nonneg T _ hi.1)
  intro δ hδ
  obtain ⟨c,hc',hgap⟩ := fit_const_gap P F T hs δ hδ
  have hlt := (hp.add_const (1-c)).eventually_lt ht (by linarith)
  filter_upwards [hv,hc,he.pos,hlt] with i hi hcmp hε hi'
  by_contra! hd
  exact hi'.not_ge (hcmp.trans ((score_constant_bound P F T _ _ hε.le hi).trans
    (add_le_add le_rfl (hgap _ hi.1 hd))))

end RareLandscapeProof
