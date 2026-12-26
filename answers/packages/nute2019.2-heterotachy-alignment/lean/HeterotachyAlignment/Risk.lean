module
public import HeterotachyAlignment.Parity
import HeterotachyAlignment.Positive

@[expose] public noncomputable section
namespace HeterotachyAlignment
open Finset

private lemma weighted_iff {prior p v : ℝ} (lo : 0 ≤ prior) (hi : prior ≤ 1)
    (hp : 0 < p) (hv : 0 < v) :
    weightedPrefersFull prior p v ↔ (1 - prior) * v < prior * p := by
  have pos : 0 < prior * p + (1 - prior) * v := by
    rcases lo.eq_or_lt with e | lt
    · simpa [← e] using hv
    · exact add_pos_of_pos_of_nonneg (mul_pos lt hp) (mul_nonneg (sub_nonneg.mpr hi) hv.le)
  have half (h : ℝ) : 4 * (1 - h) < 4 * h ↔ 1 / 2 < h := by
    constructor <;> intro <;> linarith
  unfold weightedPrefersFull fullPosterior
  rw [half, lt_div_iff₀ pos]
  constructor <;> intro <;> linarith

theorem weighted_regret {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (prior : ℝ) (lo : 0 ≤ prior) (hi : prior ≤ 1)
    (decoder : Pattern α → Prop) (T : Finset (Pattern α))
    (wrong : ∀ x, x ∈ T ↔ ¬ (decoder x ↔
      weightedPrefersFull prior (mixed M 1 Finset.univ x) (singletonLikelihood M x))) :
    let correct := fun x => weightedPrefersFull prior
      (mixed M 1 Finset.univ x) (singletonLikelihood M x)
    risk M prior decoder - risk M prior correct =
      ∑ x ∈ T, |prior * mixed M 1 Finset.univ x - (1 - prior) * singletonLikelihood M x| := by
  classical
  dsimp only [risk]
  rw [← sum_sub_distrib, ← Fintype.sum_ite_mem T]
  refine sum_congr rfl fun x _ => ?_
  have rule := weighted_iff lo hi (mixed_pos M 1 (Or.inr rfl) univ x)
    (show 0 < singletonLikelihood M x from prod_pos fun i _ => M.freq_pos (x i))
  by_cases c : weightedPrefersFull prior (mixed M 1 univ x) (singletonLikelihood M x)
  · have gap := sub_pos.mpr (rule.mp c)
    by_cases d : decoder x <;> simp [wrong, c, d, abs_of_pos gap]
  · have gap := sub_nonpos.mpr (not_lt.mp (mt rule.mpr c))
    by_cases d : decoder x <;> simp [wrong, c, d, abs_of_nonpos gap]

theorem weighted_regret_lower {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (prior : ℝ) (lo : 0 ≤ prior) (hi : prior ≤ 1)
    (decoder : Pattern α → Prop) (T : Finset (Pattern α))
    (wrong : ∀ x ∈ T, ¬ (decoder x ↔
      weightedPrefersFull prior (mixed M 1 Finset.univ x) (singletonLikelihood M x))) :
    let correct := fun x => weightedPrefersFull prior
      (mixed M 1 Finset.univ x) (singletonLikelihood M x)
    ∑ x ∈ T, |prior * mixed M 1 Finset.univ x - (1 - prior) * singletonLikelihood M x| ≤
      risk M prior decoder - risk M prior correct := by
  classical
  intro correct
  let U := univ.filter fun x => ¬ (decoder x ↔ correct x)
  have mem (x : Pattern α) : x ∈ U ↔ ¬ (decoder x ↔ correct x) := by simp [U]
  rw [weighted_regret M prior lo hi decoder U mem]
  exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem x).mpr (wrong x hx))
    fun _ _ _ => abs_nonneg _

theorem decoding_reversal_and_loss {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (b : α) (prior : ℝ)
    (hlo : M.freq b ^ 4 /
        (M.freq b ^ 4 + mixed M 1 Finset.univ (fun _ => b)) < prior)
    (hhi : prior <
      M.freq b ^ 4 / (M.freq b ^ 4 + baseline M Finset.univ (fun _ => b))) :
    let homogeneous := fun x => weightedPrefersFull prior
      (baseline M Finset.univ x) (singletonLikelihood M x)
    let correct := fun x => weightedPrefersFull prior
      (mixed M 1 Finset.univ x) (singletonLikelihood M x)
    ¬ homogeneous (fun _ => b) ∧ correct (fun _ => b) ∧
      prior * mixed M 1 Finset.univ (fun _ => b) - (1 - prior) * M.freq b ^ 4 ≤
        risk M prior homogeneous - risk M prior correct := by
  intro homogeneous correct
  let x : Pattern α := fun _ => b
  have hp := baseline_pos M univ x
  have hq := mixed_pos M 1 (Or.inr rfl) univ x
  have hv := pow_pos (M.freq_pos b) 4
  have hx : singletonLikelihood M x = M.freq b ^ 4 := by
    simp [singletonLikelihood, x, Leaf]
  have lo := (div_pos hv (add_pos hv hq)).trans hlo
  have hi := hhi.trans ((div_lt_one (add_pos hv hp)).mpr (lt_add_of_pos_right _ hp))
  have a := (div_lt_iff₀ (add_pos hv hq)).mp hlo
  have z := (lt_div_iff₀ (add_pos hv hp)).mp hhi
  have h : ¬ homogeneous x := by
    dsimp only [homogeneous]
    rw [hx, weighted_iff lo.le hi.le hp hv]
    linarith
  have c : correct x := by
    dsimp only [correct]
    rw [hx, weighted_iff lo.le hi.le hq hv]
    linarith
  refine ⟨h, c, ?_⟩
  have bound := weighted_regret_lower M prior lo.le hi.le homogeneous {x} (by
    intro y hy
    obtain rfl := mem_singleton.mp hy
    exact fun e => h (e.mpr c))
  rw [sum_singleton, hx] at bound
  exact (le_abs_self _).trans bound

theorem midpoint_loss {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (b : α) :
    let p := baseline M Finset.univ (fun _ => b)
    let d := mixed M 1 Finset.univ (fun _ => b) - p
    let v := M.freq b ^ 4
    let prior := v / (v + p + d / 2)
    let homogeneous := fun x => weightedPrefersFull prior
      (baseline M Finset.univ x) (singletonLikelihood M x)
    let correct := fun x => weightedPrefersFull prior
      (mixed M 1 Finset.univ x) (singletonLikelihood M x)
    prior * d / 2 ≤ risk M prior homogeneous - risk M prior correct := by
  intro p d v prior homogeneous correct
  have hp : 0 < p := baseline_pos M _ _
  have hv : 0 < v := pow_pos (M.freq_pos b) 4
  have eq : mixed M 1 univ (fun _ => b) = p + d := by unfold d; ring
  have hd : 0 < d := by
    unfold d p
    rw [full_interaction M 1 (Or.inr rfl), one_mul, add_sub_cancel_left]
    exact constant_interaction_pos M b
  have lo : v / (v + mixed M 1 univ (fun _ => b)) < prior := by
    rw [eq]
    exact div_lt_div_of_pos_left hv (by positivity) (by linarith)
  have hi : prior < v / (v + p) :=
    div_lt_div_of_pos_left hv (add_pos hv hp) (by linarith)
  have gap := (decoding_reversal_and_loss M b prior lo hi).2.2
  have balance : prior * (v + p + d / 2) = v := div_mul_cancel₀ _ (by positivity)
  refine le_trans (le_of_eq ?_) gap
  rw [eq]
  change prior * d / 2 = prior * (p + d) - (1 - prior) * v
  linarith

end HeterotachyAlignment
