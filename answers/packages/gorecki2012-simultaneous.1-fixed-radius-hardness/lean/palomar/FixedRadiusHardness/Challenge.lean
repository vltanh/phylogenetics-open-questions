import FixedRadiusHardness.Defs
namespace FixedRadiusHardnessChallenge
open FixedRadiusHardness
local notation "Tree" => FixedRadiusHardness.Tree

section Target0
variable {A : Type*} (d l : ℝ) (addr : A → Path)

theorem outward_difference (a b c : Tree A)
    (ha : lca addr c <+: lca addr a) (hb : lca addr c <+: lca addr b) :
    cost d l addr (.fork a (.fork b c)) - cost d l addr (.fork (.fork a b) c) =
      d * (1-dup (lca addr a) (lca addr b)) +
      l * (((lcp (lca addr a) (lca addr b)).length : ℝ) -
        (lca addr c).length + 2*(1-dup (lca addr a) (lca addr b))) := by
  sorry

end Target0

section Target1
variable {A : Type*} (d l : ℝ) (addr : A → Path)

theorem outward_nonnegative (hd : 0 ≤ d) (hl : 0 ≤ l) (a b c : Tree A)
    (ha : lca addr c <+: lca addr a) (hb : lca addr c <+: lca addr b) :
    cost d l addr (.fork (.fork a b) c) ≤ cost d l addr (.fork a (.fork b c)) := by
  sorry

end Target1

section Target2
variable {A : Type*} (d l : ℝ) (addr : A → Path)

theorem copy_root_identity (hd : 0 ≤ d) (hl : 0 ≤ l) (t : Tree A) (n : ℕ) :
    bestRoot d l addr (copies t (n+1)) =
      (n+2 : ℕ)*cost d l addr t + (n+1 : ℕ)*d := by
  sorry

end Target2

section Target3
variable {A : Type*}

theorem copies_tips (t : Tree A) (n : ℕ) : tips (copies t n) = (n+1)*tips t := by
  sorry

end Target3

section Target4
variable {A : Type*}

theorem copies_labels [DecidableEq A] (t : Tree A) (n : ℕ) :
    labels (copies t n) = labels t := by
  sorry

end Target4

section Target5
variable {A : Type*} (d l : ℝ) (addr : A → Path)

theorem nni_cost_bound (hd : 0 ≤ d) (hl : 0 ≤ l) (H : ℕ)
    (ha : ∀ a, (addr a).length ≤ H) {t u : Tree A} (h : NNIStep t u) :
    |bestRoot d l addr u-bestRoot d l addr t| ≤ 3*(d+2*l*H) := by
  sorry

end Target5

section Target6
variable {A : Type*} (d l : ℝ) (addr : A → Path)

theorem within_cost_bound (hd : 0 ≤ d) (hl : 0 ≤ l) (H : ℕ)
    (ha : ∀ a, (addr a).length ≤ H) {k : ℕ} {t u : Tree A} (h : Within k t u) :
    |bestRoot d l addr u-bestRoot d l addr t| ≤ (k : ℝ)*(3*(d+2*l*H)) := by
  sorry

end Target6

section Target7
variable {A : Type*} {p : ℕ}

theorem uncorrected_amplified_total (addr : A → Path) (F : Fin p → Tree A) (k s : ℕ) :
    unrootedTotal addr (amplified F k s) =
      (repetitions p k s : ℝ)*rootedTotal addr F + offset p k s := by
  sorry

end Target7

section Target8
variable {A : Type*} {p : ℕ}

theorem minimum_correction_interval [DecidableEq A] [Fintype A] (S : Species A)
    (F : Fin p → Tree A) (k : ℕ) (q : ℝ)
    (hq : IsLeast {x | ∃ U, Corrects k (amplified F k (Fintype.card A)) U ∧
      unrootedTotal (address S.tree) U = x} q) :
    (repetitions p k (Fintype.card A) : ℝ)*rootedTotal (address S.tree) F +
        offset p k (Fintype.card A)-errorBudget p k (Fintype.card A) ≤ q ∧
    q ≤ (repetitions p k (Fintype.card A) : ℝ)*rootedTotal (address S.tree) F +
        offset p k (Fintype.card A) := by
  sorry

end Target8

section Target9
variable {A : Type*} {p : ℕ}

theorem allowed_minimum_interval [DecidableEq A] [Fintype A] (S : Species A)
    (F : Fin p → Tree A) (k : ℕ) (Allowed : (Fin p → Tree A) → Prop)
    (hself : Allowed (amplified F k (Fintype.card A)))
    (hsub : ∀ U, Allowed U → Corrects k (amplified F k (Fintype.card A)) U)
    (q : ℝ) (hq : IsLeast {x | ∃ U, Allowed U ∧ unrootedTotal (address S.tree) U = x} q) :
    (repetitions p k (Fintype.card A) : ℝ)*rootedTotal (address S.tree) F +
        offset p k (Fintype.card A)-errorBudget p k (Fintype.card A) ≤ q ∧
    q ≤ (repetitions p k (Fintype.card A) : ℝ)*rootedTotal (address S.tree) F +
        offset p k (Fintype.card A) := by
  sorry

end Target9

section Target10
variable {A : Type*} {p : ℕ}

theorem fixed_species_threshold [DecidableEq A] [Fintype A] (S : Species A)
    (F : Fin p → Tree A) (k : ℕ) (b : ℤ) :
    (∃ U, Corrects k (amplified F k (Fintype.card A)) U ∧
      unrootedTotal (address S.tree) U ≤
        (repetitions p k (Fintype.card A) : ℝ)*(b : ℝ)+offset p k (Fintype.card A)) ↔
    rootedScore (address S.tree) F ≤ b := by
  sorry

end Target10

section Target11
variable {A : Type*} {p : ℕ}

theorem species_threshold_reduction [DecidableEq A] [Fintype A]
    (F : Fin p → Tree A) (k : ℕ) (b : ℤ) :
    (∃ S : Species A, rootedScore (address S.tree) F ≤ b) ↔
    ∃ (S : Species A) (U : Fin p → Tree A),
      Corrects k (amplified F k (Fintype.card A)) U ∧
      unrootedTotal (address S.tree) U ≤
        (repetitions p k (Fintype.card A) : ℝ)*(b : ℝ)+offset p k (Fintype.card A) := by
  sorry

end Target11

section Target12
variable {A : Type*} {p : ℕ}

theorem exact_integer_decoder [DecidableEq A] [Fintype A] (S : Species A)
    (F : Fin p → Tree A) (k : ℕ) (q : ℝ)
    (hq : IsLeast {x | ∃ U, Corrects k (amplified F k (Fintype.card A)) U ∧
      unrootedTotal (address S.tree) U = x} q) :
    Int.ceil ((q-(offset p k (Fintype.card A) : ℝ))/repetitions p k (Fintype.card A)) =
      rootedScore (address S.tree) F := by
  sorry

end Target12

section Target13
variable {A : Type*} {p : ℕ}

theorem optimal_species_preserved [DecidableEq A] [Fintype A]
    (F U : Fin p → Tree A) (k : ℕ) (S : Species A)
    (hU : Corrects k (amplified F k (Fintype.card A)) U)
    (hopt : ∀ (S' : Species A) (U' : Fin p → Tree A),
      Corrects k (amplified F k (Fintype.card A)) U' →
      unrootedTotal (address S.tree) U ≤ unrootedTotal (address S'.tree) U') :
    ∀ S' : Species A, rootedScore (address S.tree) F ≤ rootedScore (address S'.tree) F := by
  sorry

end Target13

section Target14
variable {A : Type*} {p : ℕ}

theorem amplified_tip_count (F : Fin p → Tree A) (k s : ℕ) :
    (∑ i, tips (amplified F k s i)) = repetitions p k s*(∑ i, tips (F i)) := by
  sorry

end Target14

section Target15
variable {A : Type*} {p : ℕ}

theorem minimum_threshold [DecidableEq A] [Fintype A] (S : Species A)
    (F : Fin p → Tree A) (k : ℕ) (b : ℤ) (q : ℝ)
    (hq : IsLeast {x | ∃ U, Corrects k (amplified F k (Fintype.card A)) U ∧
      unrootedTotal (address S.tree) U = x} q) :
    q ≤ (repetitions p k (Fintype.card A) : ℝ)*(b : ℝ)+offset p k (Fintype.card A) ↔
      rootedScore (address S.tree) F ≤ b := by
  sorry

end Target15

section Target16
variable {A : Type*} {p : ℕ}

theorem minimum_optimizer_preserved [DecidableEq A] [Fintype A]
    (F : Fin p → Tree A) (k : ℕ) (q : Species A → ℝ)
    (hq : ∀ S, IsLeast {x | ∃ U, Corrects k (amplified F k (Fintype.card A)) U ∧
      unrootedTotal (address S.tree) U = x} (q S))
    (S : Species A) (hopt : ∀ S', q S ≤ q S') :
    ∀ S' : Species A, rootedScore (address S.tree) F ≤ rootedScore (address S'.tree) F := by
  sorry

end Target16

end FixedRadiusHardnessChallenge
