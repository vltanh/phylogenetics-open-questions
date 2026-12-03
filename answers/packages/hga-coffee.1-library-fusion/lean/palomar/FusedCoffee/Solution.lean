import FusedCoffee.Defs

set_option autoImplicit false

namespace FusedCoffeeChallenge

open FusedCoffee

open scoped BigOperators

theorem normalization_mass_split {α : Type*} [DecidableEq α] (A B : List (Atom α))
    (atom : Atom α) (a b : ℚ) (split : a + b = atom.mass) (p : α) :
    Marginal (A ++ [atom] ++ B) p =
      Marginal (A ++ [⟨a, atom.matches⟩, ⟨b, atom.matches⟩] ++ B) p := by
  sorry

theorem competing_support {α : Type*} [DecidableEq α] (A : List (Atom α))
    (mass : 0 < Mass A) (nonnegative : ∀ a ∈ A, 0 ≤ a.mass)
    (p q : α) (exclusion : ∀ a ∈ A, ¬(p ∈ a.matches ∧ q ∈ a.matches)) :
    Marginal A p + Marginal A q ≤ 1 := by
  sorry

theorem merge_score {n : ℕ} (w : PairWeight n) (p q : Library n)
    (a b : Column n) (h : DisjointColumns a b) :
    ColumnScore w p q (mergeColumn a b) =
      ((ColumnScore w p q a).add (ColumnScore w p q b)).save (MatchGain w p q a b) := by
  sorry

theorem window_components {n : ℕ} (w : PairWeight n) (p q : Library n)
    (unchanged : List (Column n)) (matched : List (Column n × Column n))
    (disj : ∀ xy ∈ matched, DisjointColumns xy.1 xy.2) :
    Total (ColumnScore w p q) (unchanged ++ matched.map (fun s => mergeColumn s.1 s.2)) =
      (Total (ColumnScore w p q) (unchanged ++ matched.flatMap (fun s => [s.1, s.2]))).save
        (Total (fun s : Column n × Column n => MatchGain w p q s.1 s.2) matched) := by
  sorry

theorem parametric_slack (base delta : Triple) (θ r : ℚ)
    (positive : 0 < base.d - delta.d) :
    r ≤ (base.save delta).ratio θ ↔ 0 ≤ Slack θ r base delta := by
  sorry

theorem rational_separation (a b d e B : ℕ)
    (hd : 0 < d) (he : 0 < e) (dB : d ≤ B) (eB : e ≤ B)
    (lt : (a : ℚ) / d < (b : ℚ) / e) :
    1 / ((B : ℚ) ^ 2) ≤ (b : ℚ) / e - (a : ℚ) / d := by
  sorry

theorem interval_certificate (x y : Triple) (l r : ℚ) (hle : l ≤ r) :
    ((∀ θ, l ≤ θ → θ ≤ r → y.ratio θ ≤ x.ratio θ) ↔
      (y.ratio l ≤ x.ratio l ∧ y.ratio r ≤ x.ratio r)) ∧
    (∀ θ, l ≤ θ → θ ≤ r → min (x.ratio l) (x.ratio r) ≤ x.ratio θ) := by
  sorry

theorem pareto_completion (base x y z : Triple) (θ : ℚ)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (dom : x.dominates y)
    (gp : 0 ≤ (base.save (y.add z)).mix θ) (pos : 0 < base.d - x.d - z.d) :
    (base.save (y.add z)).ratio θ ≤ (base.save (x.add z)).ratio θ := by
  sorry

theorem partition_equivalence (n Cmax : ℕ) (weights : ℕ → ℕ) (nn : 0 < n)
    (bounds : ∀ i ∈ Finset.Icc 1 n, 0 < weights i ∧ weights i ≤ Cmax) :
    let T := ∑ i ∈ Finset.Icc 1 n, weights i
    let threshold := (T : ℚ) / (4 * (n : ℚ) * Cmax)
    (∃ C, Increasing C ∧ InGrid n (2 * n) C ∧
      threshold ≤ min (PartitionScore n Cmax weights C false) (PartitionScore n Cmax weights C true)) ↔
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ 2 * (∑ i ∈ S, weights i) = T := by
  sorry

end FusedCoffeeChallenge
