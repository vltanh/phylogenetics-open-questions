module

public import HeightMoments.Main

public noncomputable section
namespace HeightMomentsChallenge
open HeightMoments
open scoped BigOperators

theorem nilpotence (M : Model) (n : ℕ) (hn : 2 ≤ n) : (Q M n)^(n-1) = 0 :=
  HeightMoments.nilpotence M n hn

theorem partition_tail (M : Model) (n h : ℕ) (hn : 2 ≤ n) :
    1-cdf M n h = rowSum (Q M n ^ h) :=
  HeightMoments.partition_tail M n h hn

theorem height_determinant (M : Model) (n : ℕ) (hn : 1 ≤ n) (z : ℚ) :
    pgf M n z = (border M n z).det :=
  HeightMoments.height_determinant M n hn z

theorem adjugate_mean (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    mean M n = rowSum (R M n) :=
  HeightMoments.adjugate_mean M n hn

theorem adjugate_variance (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    variance M n = rowSum (2 • (R M n)^2 - R M n) - (rowSum (R M n))^2 :=
  HeightMoments.adjugate_variance M n hn

theorem factorial_moments (M : Model) (n r : ℕ) (hn : 1 ≤ n) :
    (average M n (fun t => (t.height.descFactorial r : ℚ)) : ℝ) =
      iteratedDeriv r (fun z : ℝ => ∑ t ∈ allTrees n, (t.weight M : ℝ) * z^t.height / (total M n : ℝ)) 1 :=
  HeightMoments.factorial_moments M n r hn

theorem published_cutoff (M : Model) (h k : ℕ) :
    cutoff M (h+1) (k+1) =
      (∑ i ∈ Finset.range (k+1), cutoff M h i * cutoff M h (k-i)) /
      (if M = .yule then (k+1 : ℚ) else 1) :=
  HeightMoments.published_cutoff M h k

theorem common_denominator (N k h : ℕ) (hk : k < N) :
    ∃ a : ℕ, (a : ℚ) = (N-1).factorial * cutoff .yule h k :=
  HeightMoments.common_denominator N k h hk

end HeightMomentsChallenge
