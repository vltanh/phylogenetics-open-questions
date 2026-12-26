module

public import HillRarefaction.Conditioned

@[expose] public section

namespace HillRarefactionChallenge

open HillRarefaction hiding Tree
local notation "Tree" => HillRarefaction.Tree
open scoped BigOperators

theorem card_obs {A : Type*} (t : Tree A) : Fintype.card (Obs t) = population t := by
  exact HillRarefaction.card_obs t

theorem table_correct {A R : Type*} [CommSemiring R] (f : A → ℕ → R)
    (t : Tree A) (m : ℕ) : table f t m = subsetSum f t m := by
  exact HillRarefaction.table_correct f t m

theorem subset_count {A : Type*} (t : Tree A) (m : ℕ) :
    (∑ s : Finset (Obs t), if s.card = m then (1 : ℝ) else 0) =
      ((population t).choose m : ℝ) := by
  exact HillRarefaction.subset_count t m

theorem normalizer_pos {A : Type*} (t : Tree A) (m : ℕ) (hm : m ≤ population t) :
    (0 : ℝ) < (population t).choose m := by
  exact HillRarefaction.normalizer_pos t m hm

theorem exponential_moment {A : Type*} (g : A → ℕ → ℝ) (r : ℝ)
    (t : Tree A) (m : ℕ) :
    table (fun a k => Real.exp (r * g a k)) t m / (population t).choose m =
      expectation t m (fun s => Real.exp (r * energy g t s)) := by
  exact HillRarefaction.exponential_moment g r t m

theorem hill_one_moment_exact (t : Tree ℝ) (H r : ℝ) (m : ℕ) :
    hillOneMoment t H r m = expectation t m (fun s => (hillOne t H m s) ^ r) := by
  exact HillRarefaction.hill_one_moment_exact t H r m

theorem hill_one_variance_exact (t : Tree ℝ) (H : ℝ) (m : ℕ) :
    variance t m (hillOne t H m) =
      hillOneMoment t H 2 m - (hillOneMoment t H 1 m) ^ 2 := by
  exact HillRarefaction.hill_one_variance_exact t H m

theorem nat_table_exact {A : Type*} (g : A → ℕ → ℕ) (t : Tree A) (m : ℕ) :
    natTable g t m = ∑ s : Finset (Obs t),
      if s.card = m then Polynomial.monomial (natEnergy g t s) 1 else 0 := by
  exact HillRarefaction.nat_table_exact g t m

theorem nat_response_exact {A : Type*} (g : A → ℕ → ℕ)
    (t : Tree A) (m : ℕ) (f : ℕ → ℝ) :
    histogramMap f (natTable g t m) / (population t).choose m =
      expectation t m (fun s => f (natEnergy g t s)) := by
  exact HillRarefaction.nat_response_exact g t m f

theorem score_table_exact (t : Tree ℕ) (m : ℕ) :
    scoreTable t m = ∑ s : Finset (Obs t),
      if s.card = m then Polynomial.monomial (score t s) 1 else 0 := by
  exact HillRarefaction.score_table_exact t m

theorem score_coefficient_exact (t : Tree ℕ) (m z : ℕ) :
    (scoreTable t m).coeff z =
      ∑ s : Finset (Obs t), if s.card = m ∧ score t s = z then 1 else 0 := by
  exact HillRarefaction.score_coefficient_exact t m z

theorem histogram_response_exact (t : Tree ℕ) (m : ℕ) (g : ℕ → ℝ) :
    histogramMap g (scoreTable t m) / (population t).choose m =
      expectation t m (fun s => g (score t s)) := by
  exact HillRarefaction.histogram_response_exact t m g

theorem hill_two_moment_exact (t : Tree ℕ) (H m r : ℕ) :
    hillTwoMoment t H m r = expectation t m (fun s => hillTwo t H m s ^ r) := by
  exact HillRarefaction.hill_two_moment_exact t H m r

theorem hill_two_variance_exact (t : Tree ℕ) (H m : ℕ) :
    variance t m (hillTwo t H m) =
      hillTwoMoment t H m 2 - (hillTwoMoment t H m 1) ^ 2 := by
  exact HillRarefaction.hill_two_variance_exact t H m

theorem clock_mass (t : Tree ℕ) (H : ℕ) (hc : Clock t H) (s : Finset (Obs t)) :
    mass t s = H * s.card := by
  exact HillRarefaction.clock_mass t H hc s

theorem clock_score_bounds (t : Tree ℕ) (H : ℕ) (hc : Clock t H)
    (s : Finset (Obs t)) :
    H * s.card ≤ score t s ∧ score t s ≤ H * s.card ^ 2 := by
  exact HillRarefaction.clock_score_bounds t H hc s

theorem clock_score_pos (t : Tree ℕ) (H : ℕ) (hc : Clock t H)
    (hH : 0 < H) (s : Finset (Obs t)) (hs : 0 < s.card) : 0 < score t s := by
  exact HillRarefaction.clock_score_pos t H hc hH s hs

theorem work_bound {A : Type*} (t : Tree A) (m : ℕ) :
    work t m ≤ 3 * nodes t * (m + 1) ^ 2 := by
  exact HillRarefaction.work_bound t m

theorem two_tip_distribution :
    scoreTable (.node 0 (.leaf 2 1) (.leaf 1 1)) 2 =
      Polynomial.monomial 4 1 + Polynomial.monomial 2 2 := by
  exact HillRarefaction.two_tip_distribution

theorem two_tip_shannon_values :
    Real.exp (entropyTerm 2 2 + entropyTerm 2 0) = 1 ∧
      Real.exp (entropyTerm 2 1 + entropyTerm 2 1) = 2 := by
  exact HillRarefaction.two_tip_shannon_values

theorem two_tip_shannon_gap : (2 : ℝ) ^ ((2 : ℝ) / 3) < 5 / 3 := by
  exact HillRarefaction.two_tip_shannon_gap

theorem two_tip_gap :
    ((1 : ℝ) + 2 * 2) / 3 = 5 / 3 ∧
    ((1 : ℝ) + 2 * 2 ^ 2) / 3 - (5 / 3) ^ 2 = 2 / 9 ∧
    (1 : ℝ) / ((1 + 2 * (1 / 2)) / 3) = 3 / 2 ∧
    (3 / 2 : ℝ) < 5 / 3 := by
  exact HillRarefaction.two_tip_gap

theorem score_le_total_length (t : Tree ℕ) :
    ∀ s : Finset (Obs t), score t s ≤ totalLength t * s.card ^ 2 := by
  exact HillRarefaction.score_le_total_length t

theorem positive_mass (t : Tree ℕ) : PositivePaths t →
    ∀ s : Finset (Obs t), 0 < s.card → 0 < mass t s := by
  exact HillRarefaction.positive_mass t

theorem positive_score (t : Tree ℕ) (hp : PositivePaths t)
    (s : Finset (Obs t)) (hs : 0 < s.card) : 0 < score t s := by
  exact HillRarefaction.positive_score t hp s hs

theorem packed_energy (B : ℕ) (t : Tree ℕ) :
    ∀ s : Finset (Obs t),
      natEnergy (fun l k => l * (B * k + k ^ 2)) t s = packedScore B t s := by
  exact HillRarefaction.packed_energy B t

theorem packed_response_exact (B : ℕ) (t : Tree ℕ) (m : ℕ) (g : ℕ → ℝ) :
    histogramMap g (packedTable B t m) / (population t).choose m =
      expectation t m (fun s => g (packedScore B t s)) := by
  exact HillRarefaction.packed_response_exact B t m g

theorem packed_digits (B : ℕ) (t : Tree ℕ) (s : Finset (Obs t))
    (hsmall : score t s < B) :
    packedScore B t s / B = mass t s ∧ packedScore B t s % B = score t s := by
  exact HillRarefaction.packed_digits B t s hsmall

theorem score_lt_packed_base (t : Tree ℕ) (m : ℕ)
    (s : Finset (Obs t)) (hs : s.card = m) : score t s < packedBase t m := by
  exact HillRarefaction.score_lt_packed_base t m s hs

theorem hill_two_general_moment_exact (t : Tree ℕ) (m r : ℕ) :
    hillTwoGeneralMoment t m r =
      expectation t m (fun s => hillTwoGeneral t m s ^ r) := by
  exact HillRarefaction.hill_two_general_moment_exact t m r

theorem hill_two_general_variance_exact (t : Tree ℕ) (m : ℕ) :
    variance t m (hillTwoGeneral t m) =
      hillTwoGeneralMoment t m 2 - (hillTwoGeneralMoment t m 1) ^ 2 := by
  exact HillRarefaction.hill_two_general_variance_exact t m

theorem nonclock_hill_two_formula (t : Tree ℕ) (m : ℕ) (hm : 0 < m)
    (s : Finset (Obs t)) (hq : 0 < score t s) :
    ((mass t s : ℝ) / m) / ((score t s : ℝ) / (m : ℝ) ^ 2) =
      hillTwoGeneral t m s := by
  exact HillRarefaction.nonclock_hill_two_formula t m hm s hq

theorem hill_two_general_bounds (t : Tree ℕ) (hp : PositivePaths t)
    (m : ℕ) (hm : 0 < m) (s : Finset (Obs t)) (hs : s.card = m) :
    1 ≤ hillTwoGeneral t m s ∧ hillTwoGeneral t m s ≤ m := by
  exact HillRarefaction.hill_two_general_bounds t hp m hm s hs

theorem general_eq_clock (t : Tree ℕ) (H m : ℕ) (hc : Clock t H)
    (s : Finset (Obs t)) (hs : s.card = m) :
    hillTwoGeneral t m s = hillTwo t H m s := by
  exact HillRarefaction.general_eq_clock t H m hc s hs

theorem mass_le_total_length (t : Tree ℕ) :
    ∀ s : Finset (Obs t), mass t s ≤ totalLength t * s.card := by
  exact HillRarefaction.mass_le_total_length t

theorem weight_mass_monomial (f : ℕ → ℕ → ℝ) (t : Tree ℕ)
    (s : Finset (Obs t)) :
    weight (fun l k => Polynomial.monomial (l * k) (f l k)) t s =
      Polynomial.monomial (mass t s) (weight f t s) := by
  exact HillRarefaction.weight_mass_monomial f t s

theorem mass_marked_coefficient (f : ℕ → ℕ → ℝ) (t : Tree ℕ) (m a : ℕ) :
    (massMarkedTable f t m).coeff a =
      ∑ s : Finset (Obs t), if s.card = m ∧ mass t s = a then weight f t s else 0 := by
  exact HillRarefaction.mass_marked_coefficient f t m a

theorem conditioned_weight_exact (f : ℕ → ℕ → ℕ → ℝ) (t : Tree ℕ) (m : ℕ) :
    (∑ a ∈ Finset.range (totalLength t * m + 1),
      (massMarkedTable (f a) t m).coeff a) / (population t).choose m =
      expectation t m (fun s => weight (f (mass t s)) t s) := by
  exact HillRarefaction.conditioned_weight_exact f t m

theorem hill_one_general_moment_exact (t : Tree ℕ) (m : ℕ) (r : ℝ) :
    hillOneGeneralMoment t m r =
      expectation t m (fun s => (hillOneGeneral t m s) ^ r) := by
  exact HillRarefaction.hill_one_general_moment_exact t m r

theorem hill_one_general_variance_exact (t : Tree ℕ) (m : ℕ) :
    variance t m (hillOneGeneral t m) =
      hillOneGeneralMoment t m 2 - (hillOneGeneralMoment t m 1) ^ 2 := by
  exact HillRarefaction.hill_one_general_variance_exact t m

end HillRarefactionChallenge
