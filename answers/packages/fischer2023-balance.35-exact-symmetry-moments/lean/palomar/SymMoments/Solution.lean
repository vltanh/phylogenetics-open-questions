module
public import SymMoments.Main
public noncomputable section
namespace SymMomentsChallenge
open SymMoments Filter Topology
open scoped BigOperators

theorem shape_labellings (s : Shape) :
    (decorations s).card * 2 ^ s.sym = s.size.factorial := by
  apply SymMoments.shape_labellings <;> assumption

theorem singleton (q k : ℕ) : mass q 1 k = (if k = 0 then 1 else 0) := by
  apply SymMoments.singleton <;> assumption

theorem moment_recurrence (q n k : ℕ) (hn : 2 ≤ n) :
    2 * mass q n k = doubledStep mass q n k := by
  apply SymMoments.moment_recurrence <;> assumption

theorem eval_correct (fuel q n k : ℕ) (hn : 0 < n) (hfuel : n ≤ fuel) :
    eval fuel q n k = mass q n k := by
  apply SymMoments.eval_correct <;> assumption

theorem uniform_raw (n k : ℕ) (hn : 0 < n) :
    average n (fun t => (t.erase.sym : ℝ)^k) = row n k / row n 0 := by
  apply SymMoments.uniform_raw <;> assumption

theorem index_moments (n : ℕ) (hn : 0 < n) :
    indexMean n = (n : ℝ) - 1 - row n 1 / row n 0 ∧
    indexVar n = (row n 2 * row n 0 - (row n 1)^2) / (row n 0)^2 := by
  apply SymMoments.index_moments <;> assumption

theorem all_index_moments (n k : ℕ) (hn : 0 < n) :
    average n (fun t => (sni t : ℝ)^k) =
      ∑ l ∈ Finset.range (k+1), (k.choose l : ℝ) * ((n : ℝ)-1)^(k-l) *
        (-1 : ℝ)^l * row n l / row n 0 := by
  apply SymMoments.all_index_moments <;> assumption

theorem table_sizes (N : ℕ) : sizeCells N ≤ 2*N ∧ splitVisits N ≤ 2*N^2 := by
  apply SymMoments.table_sizes <;> assumption

theorem entry_bound (q n k d : ℕ) (hn : 1 ≤ n) (hk : k ≤ d) :
    0 ≤ mass q n k ∧ mass q n k ≤ (n : ℤ)^d * 2^(q*(n-1)) * 4^(n-1) := by
  apply SymMoments.entry_bound <;> assumption

theorem catalan_mass (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) * eval n 1 n 0 = (Nat.choose (2*n-2) (n-1) : ℤ) := by
  apply SymMoments.catalan_mass <;> assumption
end SymMomentsChallenge
