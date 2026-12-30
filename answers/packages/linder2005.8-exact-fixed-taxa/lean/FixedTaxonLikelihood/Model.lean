module
public import FixedTaxonLikelihood.PruningDefs

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

lemma channel_eval {d r : ℕ} (x : Parameters d) (e : Fin d) (a b : Fin r) :
    eval₂ (algebraMap ℚ ℝ) x (channel e a b) =
      (1-x e) * (1 / (r : ℝ)) + if a = b then x e else 0 := by
  by_cases he : a = b <;> simp [channel,he,eval₂_sub]

lemma channel_bounds {d r : ℕ} (hr : 2 ≤ r) (x : Parameters d) (hx : x ∈ cube d)
    (e : Fin d) (a b : Fin r) :
    0 ≤ eval₂ (algebraMap ℚ ℝ) x (channel e a b) ∧
    (x e < 1 → 0 < eval₂ (algebraMap ℚ ℝ) x (channel e a b)) := by
  rw [channel_eval]
  have h : 0 ≤ if a = b then x e else 0 := by split <;> [exact (hx e).1; exact le_rfl]
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr (hx e).2) (by positivity)) h,
    fun h' => add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h') (by positivity)) h⟩

lemma pruning_bounds {d n r : ℕ} (hr : 2 ≤ r) (T : Plan d n) (s : Fin n → Fin r)
    (x : Parameters d) (hx : x ∈ cube d) (a : Fin r) :
    0 ≤ eval₂ (algebraMap ℚ ℝ) x (pruning s T a) ∧
    ((∀ i, x i < 1) → 0 < eval₂ (algebraMap ℚ ℝ) x (pruning s T a)) := by
  induction T generalizing a with
  | tip e i =>
    exact ⟨(channel_bounds hr x hx e a (s i)).1, fun h => (channel_bounds hr x hx e a (s i)).2 (h e)⟩
  | edge e T ih =>
    simp only [pruning, eval₂_sum, eval₂_mul]
    exact ⟨sum_nonneg (fun b _ => mul_nonneg (channel_bounds hr x hx e a b).1 (ih b).1),
      fun h => sum_pos (fun b _ => mul_pos ((channel_bounds hr x hx e a b).2 (h e)) ((ih b).2 h))
        ⟨a,mem_univ _⟩⟩
  | fork T U hT hU =>
    simp only [pruning,eval₂_mul]
    exact ⟨mul_nonneg (hT a).1 (hU a).1, fun h => mul_pos ((hT a).2 h) ((hU a).2 h)⟩

/-- `lem:pack` The pruning factors are nonnegative on the cube and positive off upper faces. -/
theorem site_bounds {d n r : ℕ} (hr : 2 ≤ r) (T : Plan d n) (s : Fin n → Fin r)
    (x : Parameters d) (hx : x ∈ cube d) :
    0 ≤ eval₂ (algebraMap ℚ ℝ) x (site T s) ∧
    ((∀ i, x i < 1) → 0 < eval₂ (algebraMap ℚ ℝ) x (site T s)) := by
  simp only [site,eval₂_mul,eval₂_C,eval₂_sum,map_div₀,map_one,map_natCast]
  exact ⟨mul_nonneg (by positivity) (sum_nonneg fun a _ => (pruning_bounds hr T s x hx a).1),
    fun h => mul_pos (by positivity) (sum_pos (fun a _ => (pruning_bounds hr T s x hx a).2 h)
      ⟨⟨0,by omega⟩,mem_univ _⟩)⟩

lemma channel_degree {d r : ℕ} (e : Fin d) (a b : Fin r) :
    (channel e a b).totalDegree ≤ 1 := by
  unfold channel
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  · refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,add_zero]
    exact (totalDegree_sub ..).trans (by simp)
  · split <;> simp

lemma pruning_degree {d n r : ℕ} (T : Plan d n) (s : Fin n → Fin r) (a : Fin r) :
    (pruning s T a).totalDegree ≤ edges T := by
  induction T generalizing a with
  | tip e i => exact channel_degree e a (s i)
  | edge e T ih =>
    rw [pruning,edges,add_comm]
    exact totalDegree_finsetSum_le fun b _ => (totalDegree_mul ..).trans
      (Nat.add_le_add (channel_degree e a b) (ih b))
  | fork T U ht hu => exact (totalDegree_mul ..).trans (Nat.add_le_add (ht a) (hu a))

/-- `lem:pack` The total degree is bounded by the number of edges in the pruning plan. -/
theorem site_degree {d n r : ℕ} (T : Plan d n) (s : Fin n → Fin r) :
    (site T s).totalDegree ≤ edges T := by
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  exact totalDegree_finsetSum_le fun a _ => pruning_degree T s a

end FixedTaxonLikelihoodProof
