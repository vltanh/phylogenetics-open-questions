module
public import GuideDuration.Mean
public import GuideDuration.Sharp
public import GuideDuration.Pairs

@[expose] public noncomputable section
namespace GuideDuration
open scoped BigOperators
open Choice

theorem realized_difference (common blocks : ℕ) (hc : 0 < common)
    (p : Law) (hp : IsLaw p) (a : Alignment blocks) :
    realizedRisk common blocks p a - GuidedRisk common blocks p =
      (∑ j : Fin blocks, (p guide - p (a j))) / ((common + blocks : ℕ) : ℚ) := by
  unfold realizedRisk GuidedRisk
  rw [risk_block_sum _ _ hc p hp,risk_block_sum _ _ hc p hp,
    ← sub_div,← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by unfold uniformAlignment; ring

theorem contrast_expansion (common burn samples blocks : ℕ)
    (hc : 0 < common) (r : ℚ) (decode : Decoder burn samples blocks) :
    contrast common burn samples blocks r decode =
      (∑ path, historyWeight exampleLaw r path *
        ∑ j : Fin blocks, (exampleLaw guide - exampleLaw (decode path j))) /
      ((common + blocks : ℕ) : ℚ) := by
  have h : GuidedRisk common blocks exampleLaw =
      ∑ path : Fin (burn + samples) → Choice,
        historyWeight exampleLaw r path * GuidedRisk common blocks exampleLaw := by
    rw [← Finset.sum_mul, history_sum _ law_example,one_mul]
  unfold contrast FullRisk
  rw [h,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun path _ => ?_
  rw [← mul_sub,mul_div_assoc]
  exact congrArg (historyWeight exampleLaw r path * ·)
    (realized_difference _ _ hc _ law_example (decode path))

def empirical (burn samples : ℕ) (path : Fin (burn + samples) → Choice) : Law :=
  fun x => (frequency (burn := burn) (samples := samples) path x : ℚ) / samples

private lemma emp_law {burn samples : ℕ} (hn : 0 < samples)
    (path : Fin (burn + samples) → Choice) : IsLaw (empirical burn samples path) := by
  refine ⟨fun i => by unfold empirical; positivity,?_⟩
  have ht := freq_expansion (burn := burn) (samples := samples) path (fun _ => 1)
  simp only [retained,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at ht
  rw [num]
  unfold empirical
  rw [← add_div,← add_div,← ht,div_self (by positivity)]

private lemma history_mix (burn samples blocks : ℕ) (hn : 0 < samples)
    (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1) (decode : Decoder burn samples blocks)
    (modal : ModalDecoder decode) (j : Fin blocks) :
    Mix (residual burn samples r) (historyWeight exampleLaw r)
      (empirical burn samples) (fun path => decode path j) := by
  refine ⟨history_nonneg _ law_example r lo hi, history_sum _ law_example r _,
    emp_law hn,fun path i => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (modal path j i)) (by positivity),?_⟩
  intro x
  let f : Law := fun i => if i = x then 1 else 0
  have eq (path : Fin (burn + samples) → Choice) :
      empirical burn samples path x = retained burn samples path f / samples := by
    unfold empirical retained f
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp only [eq,← mul_div_assoc,← Finset.sum_div]
  rw [retained_mean burn samples hn r f, mul_comm, mul_div_cancel_right₀ _ (by positivity),
    num]
  cases x <;> norm_num [meanVisit,exampleLaw,f] <;> ring

theorem history_envelope (common burn samples blocks : ℕ)
    (hc : 0 < common) (hn : 0 < samples) (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1)
    (decode : Decoder burn samples blocks) (modal : ModalDecoder decode) :
    (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) * leastRisk (residual burn samples r) ≤
      contrast common burn samples blocks r decode ∧
    contrast common burn samples blocks r decode ≤
      (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) * mostRisk (residual burn samples r) := by
  have per := fun j => sharp_envelope _ _ _ _ (history_mix burn samples blocks hn r lo hi decode modal j)
  have a := Finset.sum_le_sum (s := Finset.univ) fun j _ => (per j).1
  have b := Finset.sum_le_sum (s := Finset.univ) fun j _ => (per j).2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,excess] at a b
  rw [contrast_expansion _ _ _ _ hc]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have nc : (0:ℚ) < ((common + blocks : ℕ) : ℚ) := by positivity
  constructor <;> rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right nc]
  · exact a
  · exact b

end GuideDuration
