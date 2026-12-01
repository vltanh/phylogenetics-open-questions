import RareRoute.Graph
import RareRoute.Trace
import RareRoute.Routing

/-!
# The routing law is the pushforward of independent fair bits

There are exactly `2^(k+1)` bit vectors `Fin (k+1) → Bool`.  `bitAverage`
is their literal uniform finite average.  The trace `Graph.prefixExit` reads
the selected incoming arcs of the network.  The theorem
`uniform_bit_pushforward` identifies its pushforward with `sourceMass` for
every source, and `literal_exit_expectation` gives the corresponding identity
for every real-valued downstream function of the source.

This closes the finite combinatorial bridge; it does not introduce any
continuous-time coalescent or measure-theoretic assumption.  Source-reviewed
proof draft, not compiled or kernel-verified.
-/

namespace RareRoute.BitLaw

open Finset RareRoute.Graph
noncomputable section

/-- Uniform averaging over all assignments of `n` independent fair bits. -/
def bitAverage (n : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ bits : Fin n → Bool, f bits) / (2:ℝ)^n

theorem bit_vector_count (n : ℕ) : Fintype.card (Fin n → Bool) = 2^n := by
  simp [Fintype.card_fun]

theorem bitAverage_const (n : ℕ) (c : ℝ) :
    bitAverage n (fun _ => c) = c := by
  have hs : (∑ _ : Fin n → Bool, c) = (2:ℝ)^n * c := by
    simp [Fintype.card_fun, nsmul_eq_mul]
  unfold bitAverage
  rw [hs]
  have hp : (2:ℝ)^n ≠ 0 := by positivity
  field_simp [hp] <;> ring

/-- Splitting a uniform bit vector into its last bit and the old vector
gives the exact independent-fair-bit recursion. -/
theorem bitAverage_snoc (n : ℕ) (f : (Fin (n+1) → Bool) → ℝ) :
    bitAverage (n+1) f =
      (bitAverage n (fun bits => f (Fin.snoc bits true)) +
       bitAverage n (fun bits => f (Fin.snoc bits false))) / 2 := by
  have hs : (∑ bits : Fin (n+1) → Bool, f bits) =
      (∑ bits : Fin n → Bool, f (Fin.snoc bits true)) +
      (∑ bits : Fin n → Bool, f (Fin.snoc bits false)) := by
    calc
      (∑ bits : Fin (n+1) → Bool, f bits) =
          ∑ v : Bool × (Fin n → Bool), f (Fin.snoc v.2 v.1) := by
        symm
        exact Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n+1) => Bool))
          _ _ (fun _ => rfl)
      _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_bool]
  unfold bitAverage
  rw [hs, pow_succ]
  have hp : (2:ℝ)^n ≠ 0 := by positivity
  field_simp [hp] <;> ring

/-- An appended bit cannot change any of the earlier literal arc choices. -/
theorem prefixExit_snoc {k : ℕ} (bits : Fin (k+1) → Bool) (b : Bool)
    (n : ℕ) (hn : n ≤ k) :
    prefixExit (Fin.snoc bits b) n (by omega) = prefixExit bits n hn := by
  revert hn
  induction n with
  | zero =>
    intro hn
    have hb : Fin.snoc bits b (0 : Fin (k+2)) = bits 0 := by
      simpa using (Fin.snoc_castSucc b bits (0 : Fin (k+1)))
    simp only [prefixExit_zero, hb]
  | succ n ih =>
    intro hn
    rw [prefixExit_succ, prefixExit_succ]
    have hb : Fin.snoc bits b (⟨n+1, by omega⟩ : Fin (k+2)) =
        bits (⟨n+1, by omega⟩ : Fin (k+1)) := by
      exact Fin.snoc_castSucc b bits ⟨n+1, by omega⟩
    rw [hb, ih (by omega)]

/-- At the new hybrid, true continues along the old literal graph and false
exits at its new side vertex. -/
theorem terminalExit_snoc {k : ℕ} (bits : Fin (k+1) → Bool) (b : Bool) :
    prefixExit (Fin.snoc bits b) (k+1) le_rfl =
      if b then prefixExit bits k le_rfl else k+2 := by
  rw [prefixExit_succ]
  have hi : (⟨k+1, by omega⟩ : Fin (k+2)) = Fin.last (k+1) := rfl
  rw [hi, Fin.snoc_last, prefixExit_snoc bits b k le_rfl]

/-- Exact expectation identity for the route selected by the literal arcs.
This is stronger than the individual source-probability identities. -/
theorem literal_exit_expectation (k : ℕ) (f : ℕ → ℝ) :
    bitAverage (k+1) (fun bits => f (prefixExit bits k le_rfl)) =
      ∑ i : Fin (k+2), sourceMass (k+1) i * f i.val := by
  induction k with
  | zero =>
    rw [bitAverage_snoc]
    simp only [Fin.snoc_zero, prefixExit_zero, ↓reduceIte, bitAverage_const]
    norm_num [sourceMass, sourceWeight, Fin.sum_univ_two] <;> ring
  | succ k ih =>
    have hs : (∑ i : Fin (k+3), sourceMass (k+2) i * f i.val) =
        ((∑ i : Fin (k+2), sourceMass (k+1) i * f i.val) + f (k+2)) / 2 := by
      rw [Fin.sum_univ_castSucc]
      simp only [sourceMass_continue, sourceMass_exit,
        Fin.val_castSucc, Fin.val_last]
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div]
      ring
    rw [bitAverage_snoc]
    simp only [terminalExit_snoc, ↓reduceIte]
    rw [ih, bitAverage_const]
    exact hs.symm

/-- Every source probability is derived from the empirical distribution of
all equally likely literal switching bit vectors.  No routing-law premise
or assumed mixture equality occurs in the theorem. -/
theorem uniform_bit_pushforward (k : ℕ) (i : Fin (k+2)) :
    (∑ bits : Fin (k+1) → Bool,
      if prefixExit bits k le_rfl = i.val then (1:ℝ) else 0) / (2:ℝ)^(k+1) =
        sourceMass (k+1) i := by
  change bitAverage (k+1)
    (fun bits => if prefixExit bits k le_rfl = i.val then (1:ℝ) else 0) = _
  rw [literal_exit_expectation k (fun source => if source = i.val then 1 else 0)]
  have point (j : Fin (k+2)) :
      sourceMass (k+1) j * (if j.val = i.val then (1:ℝ) else 0) =
        if j = i then sourceMass (k+1) j else 0 := by
    by_cases h : j = i
    · subst j
      simp
    · have hv : j.val ≠ i.val := fun hv => h (Fin.ext hv)
      simp [h,hv]
  simp only [point]
  simp

end
end RareRoute.BitLaw
