module

public import ContinuousLikelihood.Model
public import ContinuousLikelihood.Inequalities

@[expose] public noncomputable section

namespace ContinuousLikelihood

open Finset

/-- Independent rows followed by a fixed observation map define a probability law.  Paper `lem:grid`. -/
theorem output_probability {Ω : Type} [Fintype Ω] [DecidableEq Ω] {j r : ℕ}
    (d : Draws j r → Ω) (u : Rows j r) (hu : stochastic u) :
    ProbabilityLaw (output d u) := by
  constructor
  · intro x
    apply sum_nonneg
    intro z _
    split
    · exact prod_nonneg fun i _ => (hu i).1 _
    · exact le_rfl
  · unfold output
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true]
    rw [← Fintype.prod_sum u]
    simp [fun i => (hu i).2]

private def normalize {r m : ℕ} (a : Fin r → Fin (m + 1)) : Law (Fin r) :=
  fun l => (a l).val / ∑ k, ((a k).val : ℝ)

private theorem roundRow_table {r : ℕ} (m : ℕ) (p : Law (Fin r)) (hp : ProbabilityLaw p) :
    ∃ a : Fin r → Fin (m + 1), normalize a = roundRow m p := by
  have entry (l : Fin r) :
      ∃ a : Fin (m + 1), (a.val : ℝ) = (⌈(m : ℝ) * p l⌉ : ℤ) := by
    have h₀ := Int.ceil_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (hp.1 l))
    have h₁ : p l ≤ 1 :=
      (single_le_sum (fun i _ => hp.1 i) (mem_univ l)).trans_eq hp.2
    have upper : ⌈(m : ℝ) * p l⌉ ≤ (m : ℤ) := by
      rw [Int.ceil_le, Int.cast_natCast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h₁
    refine ⟨⟨_, Nat.lt_succ_of_le (Int.toNat_le.mpr upper)⟩, ?_⟩
    exact (Int.cast_natCast _).symm.trans (congrArg Int.cast (Int.toNat_of_nonneg h₀))
  choose a ha using entry
  refine ⟨a, ?_⟩
  funext l
  simp only [normalize, ha, roundRow]

private theorem output_fiber {Ω : Type} [DecidableEq Ω] {j r : ℕ}
    (d : Draws j r → Ω) (u : Rows j r) (x : Ω) :
    output d u x = ∑ z : {z // d z = x}, ∏ i, u i (z.val i) := by
  unfold output
  rw [← sum_filter]
  exact sum_subtype _ (fun _ => by simp) _

/-- Rounding the rows gives a finite cover by laws with the same observation maps.  Paper `lem:grid`. -/
theorem grid_envelope {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Fintype ι] {j r : ℕ}
    (d : ι → Draws j r → Ω) (bad : ι → Prop) (m : ℕ) (hm : 0 < m) :
    ∃ G : Finset (Law Ω), (∀ q ∈ G, q ∈ family d bad) ∧
      G.card ≤ budget (Fintype.card ι) j r m ∧ Envelope (scale j r m) (family d bad) G := by
  classical
  let decode (a : ι × (Fin j → Fin r → Fin (m + 1))) :=
    output (d a.1) (fun i => normalize (a.2 i))
  let G := (univ.image decode).filter (· ∈ family d bad)
  refine ⟨G, fun _ h => (mem_filter.mp h).2, ?_, ?_⟩
  · calc
      G.card ≤ (univ.image decode).card := card_filter_le _ _
      _ ≤ Fintype.card (ι × (Fin j → Fin r → Fin (m + 1))) := card_image_le
      _ = budget (Fintype.card ι) j r m := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, budget]
        rw [Nat.mul_comm j r, pow_mul]
  · rintro _ ⟨t, ht, u, hu, rfl⟩
    let v : Rows j r := fun i => roundRow m (u i)
    have rounded (i : Fin j) := rounded_row_dominates r m hm (u i) (hu i)
    have hv : stochastic v := fun i => (rounded i).1
    refine ⟨output (d t) v, mem_filter.mpr ⟨?_, t, ht, v, hv, rfl⟩, ?_⟩
    · choose a ha using fun i => roundRow_table m (u i) (hu i)
      exact mem_image.mpr ⟨(t, a), mem_univ _, congrArg (output (d t)) (funext ha)⟩
    · intro x
      calc
        output (d t) u x ≤ (1 + (r : ℝ) / m) ^ j * output (d t) v x := by
          rw [output_fiber, output_fiber]
          exact likelihood_factors_dominate (H := {z // d t z = x})
            (fun z i => u i (z.val i)) (fun z i => v i (z.val i)) _
            (fun _ i => (hu i).1 _) (fun _ i => (rounded i).2 _)
        _ ≤ Real.exp (scale j r m) * output (d t) v x := by
          apply mul_le_mul_of_nonneg_right _ ((output_probability (d t) v hv).1 x)
          rw [scale, mul_div_assoc, Real.exp_natCast_mul]
          apply pow_le_pow_left₀ (by positivity)
          rw [add_comm]
          exact Real.add_one_le_exp _

end ContinuousLikelihood
