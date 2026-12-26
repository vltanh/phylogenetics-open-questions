module
public import FixedTaxonLikelihood.GateDefs
public import FixedTaxonLikelihood.Packing

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

lemma message_correct {d n : ℕ} (r : ℕ) (x : Parameters d) (k : Fin n → Fin n)
    (T : Plan d n) (v : Option (Fin n) → ℝ) :
    messageGates r x k T v ↔ v = fun a => eval₂ (algebraMap ℚ ℝ) x (packed r k T a) := by
  induction T generalizing v with
  | tip e i =>
    rw [messageGates,_root_.funext_iff]
    refine forall_congr' fun a => ?_
    by_cases h : a = some (k i) <;> simp [packed, h, eval₂_sub]
  | edge e T ht =>
    rw [messageGates,_root_.funext_iff]
    simp only [ht,exists_and_left,exists_eq_left,packed,eval₂_add,eval₂_mul,eval₂_sub,eval₂_C,eval₂_one,
      eval₂_X,pooled,pooledReal,eval₂_sum,eval₂_natCast,map_div₀,map_one,map_natCast]
  | fork T U ht hu =>
    rw [messageGates, _root_.funext_iff]
    simp only [ht,hu,exists_and_left,exists_eq_left,packed,eval₂_mul]

lemma power_correct (x : ℝ) (l : List Bool) (y : ℝ) :
    powerGates x l y ↔ y = x ^ Nat.ofDigits 2 (l.map fun b => bif b then 1 else 0) := by
  induction l generalizing y with
  | nil => simp [powerGates]
  | cons b bs ih =>
    cases b <;> simp [powerGates, ih, Nat.ofDigits_cons, pow_add, pow_mul, sq, mul_pow,mul_comm]

lemma power_bits (x : ℝ) (n : ℕ) (y : ℝ) : powerGates x n.bits y ↔ y = x ^ n := by
  rw [power_correct, ← Nat.digits_two_eq_bits, Nat.ofDigits_digits]

lemma product_correct (l : List ℝ) (y : ℝ) : productGates l y ↔ y = l.prod := by
  induction l generalizing y with
  | nil => simp [productGates]
  | cons a as ih => simp [productGates,ih]

lemma observation_gates {d n r : ℕ} (T : Plan d n) (s : Fin n → Fin r)
    (x : Parameters d) (y : ℝ) (c : ℕ) :
    (∃ w z, messageGates r x (patternKey s) T w ∧
      z = (1 / (r:ℝ)) * pooledReal r (patternKey s) w ∧ powerGates z c.bits y) ↔
      y = eval₂ (algebraMap ℚ ℝ) x (site T s) ^ c := by
  simp only [message_correct,exists_and_left,exists_eq_left,power_bits,packed_site,packedSite,eval₂_mul,
    eval₂_C,pooled,pooledReal,eval₂_add,eval₂_sum,eval₂_natCast,map_div₀,map_one,map_natCast]

/-- `thm:gates` The quadratic gate constraints enforce exactly the compressed-data likelihood. -/
theorem gates_correct {n d r m : ℕ} (T : Plan d n) (data : Fin m → Fin n → Fin r)
    (c : Counts m) (x : Parameters d) (y : ℝ) :
    likelihoodGates T data c x y ↔ y = likelihood (fun i => site T (data i)) c x := by
  simp only [likelihoodGates,product_correct,List.prod_ofFn,observation_gates]
  constructor
  · rintro ⟨v,rfl,hv⟩
    exact prod_congr rfl fun i _ => hv i
  · intro h
    exact ⟨_,h,fun i => rfl⟩

/-- `thm:gates` Feasibility of the gate system for any chosen parameter domain. -/
theorem gate_threshold {n d r m : ℕ} (T : Plan d n) (data : Fin m → Fin n → Fin r)
    (c : Counts m) (domain : Set (Parameters d)) (B : ℝ) :
    (∃ x ∈ domain, B ≤ likelihood (fun i => site T (data i)) c x) ↔
      ∃ x ∈ domain, ∃ y, likelihoodGates T data c x y ∧ B ≤ y := by
  simp only [gates_correct,exists_eq_left]

end FixedTaxonLikelihoodProof
