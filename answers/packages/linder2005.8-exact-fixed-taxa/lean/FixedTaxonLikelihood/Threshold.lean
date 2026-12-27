module
public import FixedTaxonLikelihood.Model
public import FixedTaxonLikelihood.Packing

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

lemma channel_total {d r : ℕ} (hr : 2 ≤ r) (x : Parameters d) (e : Fin d) (b : Fin r) :
    (∑ a, eval₂ (algebraMap ℚ ℝ) x (channel e a b)) = 1 := by
  have hr' : 0 < (r:ℝ) := by positivity
  simp [channel_eval,sum_add_distrib]
  field_simp
  ring

lemma pruning_total {d n r : ℕ} (hr : 2 ≤ r) (T : Plan d n) (s : Fin n → Fin r)
    (x : Parameters d) (hx : x ∈ cube d) :
    (∑ a, eval₂ (algebraMap ℚ ℝ) x (pruning s T a)) ≤ 1 := by
  induction T with
  | tip e i => exact (channel_total hr x e (s i)).le
  | edge e T ih =>
    simp only [pruning,eval₂_sum,eval₂_mul]
    rw [sum_comm]
    simp only [← sum_mul,channel_total hr, one_mul]
    exact ih
  | fork T U ht hu =>
    simp only [pruning,eval₂_mul]
    refine (sum_le_sum (fun i _ => ?_)).trans ht
    exact mul_le_of_le_one_right (pruning_bounds hr T s x hx i).1
      ((single_le_sum (f := fun j => eval₂ (algebraMap ℚ ℝ) x (pruning s U j))
        (fun j _ => (pruning_bounds hr U s x hx j).1) (mem_univ i)).trans hu)

/-- `thm:threshold` Any completely observed site has probability at most one over the alphabet size. -/
theorem site_upper {d n r : ℕ} (hr : 2 ≤ r) (T : Plan d n) (s : Fin n → Fin r)
    (x : Parameters d) (hx : x ∈ cube d) :
    eval₂ (algebraMap ℚ ℝ) x (site T s) ≤ 1 / (r : ℝ) := by
  simp only [site,eval₂_mul,eval₂_C,eval₂_sum,map_div₀,map_one,map_natCast]
  exact mul_le_of_le_one_right (by positivity) (pruning_total hr T s x hx)

/-- `thm:threshold` A positive rational threshold bounds the total pattern multiplicity. -/
theorem threshold_length {d n r m : ℕ} (hr : 2 ≤ r) (T : Plan d n)
    (data : Fin m → Fin n → Fin r) (c : Counts m) (x : Parameters d) (hx : x ∈ cube d)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (attains : (a : ℝ) / b ≤ likelihood (fun i => site T (data i)) c x) :
    a * r ^ (∑ i, c i) ≤ b ∧ (∑ i, c i) ≤ Nat.log 2 b := by
  have hn : likelihood (fun i => site T (data i)) c x ≤ (1 / (r : ℝ)) ^ (∑ i, c i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun i _ => pow_nonneg (site_bounds hr T (data i) x hx).1 _)
      (fun i _ => pow_le_pow_left₀ (site_bounds hr T (data i) x hx).1
        (site_upper hr T (data i) x hx) _)
  rw [div_pow,one_pow] at hn
  have h := (div_le_div_iff₀ (by positivity) (by positivity)).mp (attains.trans hn)
  rw [one_mul] at h
  have h' : a * r ^ (∑ i, c i) ≤ b := by exact_mod_cast h
  refine ⟨h', Nat.le_log_of_pow_le (by decide : 1 < 2) ?_⟩
  exact (Nat.pow_le_pow_left hr _).trans ((Nat.le_mul_of_pos_left _ ha).trans h')

/-- `thm:threshold` After the length test, the packed product has polynomial degree. -/
theorem threshold_expansion {d n r m : ℕ} (T : Plan d n)
    (data : Fin m → Fin n → Fin r) (c : Counts m)
    (b : ℕ) (h : (∑ i, c i) ≤ Nat.log 2 b) :
    ∃ P : Poly d, P.totalDegree ≤ Nat.log 2 b * edges T ∧
      P = (∏ i, packedSite r T (patternKey (data i)) ^ c i) ∧
      ∀ x, eval₂ (algebraMap ℚ ℝ) x P = likelihood (fun i => site T (data i)) c x := by
  refine ⟨∏ i, site T (data i) ^ c i, ?_, ?_, ?_⟩
  · refine (totalDegree_finsetProd ..).trans ?_
    have h' := Nat.mul_le_mul_right (edges T) h
    rw [sum_mul] at h'
    exact (sum_le_sum (fun i _ => (totalDegree_pow ..).trans
      (Nat.mul_le_mul_left _ (site_degree T (data i))))).trans h'
  · simp only [packed_site]
  · intro x
    simp only [eval₂_prod,eval₂_pow,likelihood,probability]

end FixedTaxonLikelihoodProof
