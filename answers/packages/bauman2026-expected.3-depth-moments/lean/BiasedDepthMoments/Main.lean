module

public import BiasedDepthMoments.Defs

open scoped BigOperators

@[expose] public section

namespace BiasedDepthMoments

/-- Replacing one leaf with its daughters gives the additive profile increment. -/
theorem profile_split_increment (before after : List WeightedLeaf) (v : WeightedLeaf)
    (q : ℕ) (z x : ℝ) :
    listProfile q z (before ++ daughters v x ++ after) =
      listProfile q z (before ++ [v] ++ after) + delta q z v x := by
  simp only [listProfile, daughters, leafTerm, delta, daughterPowers,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero, mul_pow, pow_succ z]
  ring

/-- The daughter power sum is a polynomial in the symmetric split product. -/
theorem symmetric_daughter_powers (q : ℕ) (x : ℝ) :
    daughterPowers q x = symmetricPower (x * (1 - x)) q := by
  have step (k : ℕ) :
      daughterPowers (k + 2) x =
        daughterPowers (k + 1) x - x * (1 - x) * daughterPowers k x := by
    simp only [daughterPowers, pow_succ]
    ring
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    match q with
    | 0 => norm_num [daughterPowers, symmetricPower]
    | 1 => simp [daughterPowers, symmetricPower]
    | k + 2 =>
      rw [step, ih (k + 1) (by omega), ih k (by omega), symmetricPower]

private theorem merged_delta {I : Type*} (A : Finset I) (q : I → ℕ) (z : I → ℝ)
    (v : WeightedLeaf) (x : ℝ) :
    v.mass * (∏ i ∈ A, delta (q i) (z i) v x) =
      leafTerm (1 + ∑ i ∈ A, q i) (∏ i ∈ A, z i) v *
        ∏ i ∈ A, (z i * daughterPowers (q i) x - 1) := by
  simp only [delta, leafTerm, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow, pow_add, pow_one]
  ring

/-- A finite split law gives the joint profile recurrence over increment subsets. -/
theorem finite_law_joint_step {I J G : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype G] (leaf : J → WeightedLeaf)
    (w x : G → ℝ) (q : I → ℕ) (z : I → ℝ)
    (massSum : (∑ j, (leaf j).mass) = 1) (weightSum : (∑ g, w g) = 1) :
    (∑ j, ∑ g, (leaf j).mass * w g *
      ∏ i, (profile leaf (q i) (z i) + delta (q i) (z i) (leaf j) (x g))) =
    (∏ i, profile leaf (q i) (z i)) +
      ∑ A ∈ (Finset.univ : Finset I).powerset.erase ∅,
        (∑ g, w g * ∏ i ∈ A, (z i * daughterPowers (q i) (x g) - 1)) *
        profile leaf (1 + ∑ i ∈ A, q i) (∏ i ∈ A, z i) *
        ∏ i ∈ (Finset.univ : Finset I) \ A, profile leaf (q i) (z i) := by
  let S : Finset I := Finset.univ
  let value (i : I) := profile leaf (q i) (z i)
  let inc (j : J) (g : G) (i : I) := delta (q i) (z i) (leaf j) (x g)
  let branch (A : Finset I) (g : G) := ∏ i ∈ A, (z i * daughterPowers (q i) (x g) - 1)
  let merged (A : Finset I) (j : J) :=
    leafTerm (1 + ∑ i ∈ A, q i) (∏ i ∈ A, z i) (leaf j)
  let rest (A : Finset I) := ∏ i ∈ S \ A, value i
  let term (A : Finset I) := (∑ g, w g * branch A g) * (∑ j, merged A j) * rest A
  change (∑ j, ∑ g, (leaf j).mass * w g * ∏ i ∈ S, (value i + inc j g i)) =
    (∏ i ∈ S, value i) + ∑ A ∈ S.powerset.erase ∅, term A
  have expand (j : J) (g : G) :
      (∏ i ∈ S, (value i + inc j g i)) =
        ∑ A ∈ S.powerset, (∏ i ∈ A, inc j g i) * rest A := by
    simpa [rest, add_comm] using Finset.prod_add (inc j g) value S
  have oneSubset (A : Finset I) :
      (∑ j, ∑ g, (leaf j).mass * w g * ((∏ i ∈ A, inc j g i) * rest A)) = term A := by
    calc
      _ = ∑ j, ∑ g, (w g * branch A g) * merged A j * rest A := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro g _
        have factor := merged_delta A q z (leaf j) (x g)
        change (leaf j).mass * (∏ i ∈ A, inc j g i) = merged A j * branch A g at factor
        calc
          _ = (w g * rest A) * ((leaf j).mass * ∏ i ∈ A, inc j g i) := by ring
          _ = _ := by rw [factor]; ring
      _ = _ := by simp only [term, ← Finset.sum_mul, ← Finset.mul_sum]
  have emptyTerm : term ∅ = ∏ i ∈ S, value i := by
    simp [term, branch, merged, rest, leafTerm, weightSum, massSum]
  simp only [expand, Finset.mul_sum]
  calc
    _ = ∑ A ∈ S.powerset, ∑ j, ∑ g,
        (leaf j).mass * w g * ((∏ i ∈ A, inc j g i) * rest A) := by
      calc
        _ = ∑ j, ∑ A ∈ S.powerset, ∑ g,
            (leaf j).mass * w g * ((∏ i ∈ A, inc j g i) * rest A) := by
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = ∑ A ∈ S.powerset, term A := Finset.sum_congr rfl fun A _ => oneSubset A
    _ = _ := by
      have h := Finset.sum_erase_add (s := S.powerset) (f := term) (a := ∅) (by simp)
      rw [← h, emptyTerm, add_comm]

end BiasedDepthMoments
