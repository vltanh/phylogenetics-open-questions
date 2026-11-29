module

public import SymmetrySpectrum.Blocks
import Mathlib.Tactic

@[expose] public section
namespace SymmetrySpectrum

theorem Same.refl (t : Tree) : Same t t := by
  induction t with
  | leaf => exact .leaf
  | fork a b ha hb => exact .plain ha hb

theorem Same.symm {a b : Tree} (h : Same a b) : Same b a := by
  induction h with
  | leaf => exact .leaf
  | plain _ _ ha hb => exact .plain ha hb
  | swap _ _ ha hb => exact .swap hb ha

theorem Same.trans {a b c : Tree} (ab : Same a b) (bc : Same b c) : Same a c := by
  induction ab generalizing c with
  | leaf => cases bc; exact .leaf
  | plain _ _ ha hb =>
    cases bc with
    | plain ac bd => exact .plain (ha ac) (hb bd)
    | swap ad bc => exact .swap (ha ad) (hb bc)
  | swap _ _ ha hb =>
    cases bc with
    | plain ac bd => exact .swap (ha bd) (hb ac)
    | swap ad bc => exact .plain (ha bc) (hb ad)

theorem Same.leaves_eq {a b : Tree} (h : Same a b) : leaves a = leaves b := by
  induction h with
  | leaf => rfl
  | plain _ _ ha hb => simp [leaves, ha, hb]
  | swap _ _ ha hb => simp [leaves, ha, hb, Nat.add_comm]

theorem Same.j_eq {a b : Tree} (h : Same a b) : j a = j b := by
  induction h with
  | leaf => rfl
  | plain ac bd ha hb => simp [j, ha, hb, ac.leaves_eq, bd.leaves_eq]
  | @swap a b c d ad bc ha hb =>
      simp only [j, ha, hb, ad.leaves_eq, bc.leaves_eq]
      by_cases h : leaves d = leaves c
      · simp [h, Nat.add_comm]
      · simp [h, Ne.symm h, Nat.add_comm]

theorem Same.cost {a b c d : Tree} (ac : Same a c) (bd : Same b d) :
    symmetryCost a b = symmetryCost c d := by
  have eq : Same a b ↔ Same c d :=
    ⟨fun h => ac.symm.trans (h.trans bd), fun h => ac.trans (h.trans bd.symm)⟩
  unfold symmetryCost
  rw [eq]

theorem symmetryCost_comm (a b : Tree) : symmetryCost a b = symmetryCost b a := by
  have eq : Same a b ↔ Same b a := ⟨Same.symm, Same.symm⟩
  unfold symmetryCost
  rw [eq]

theorem Same.sni_eq {a b : Tree} (h : Same a b) : sni a = sni b := by
  induction h with
  | leaf => rfl
  | plain ac bd ha hb => simp [sni, ha, hb, ac.cost bd]
  | swap ad bc ha hb =>
      simp [sni, ha, hb, ad.cost bc, symmetryCost_comm, Nat.add_comm]

theorem no_swap_issue {φ : Tree → Tree → ℕ}
    (invariant : ∀ a b c d : Tree, Same a c → Same b d → φ a b = φ c d)
    (symmetric : ∀ a b : Tree, φ a b = φ b a)
    {a b : Tree} (h : Same a b) : tally φ a = tally φ b := by
  induction h with
  | leaf => rfl
  | plain ac bd ha hb => simp [tally, ha, hb, invariant _ _ _ _ ac bd]
  | swap ad bc ha hb => simp [tally, ha, hb, invariant _ _ _ _ ad bc, symmetric, Nat.add_comm]

theorem leaves_pos (t : Tree) : 0 < leaves t := by
  induction t <;> simp_all [leaves]

theorem leaves_one {t : Tree} (ht : leaves t = 1) : t = .leaf := by
  cases t with
  | leaf => rfl
  | fork a b =>
      have ha := leaves_pos a
      have hb := leaves_pos b
      simp only [leaves] at ht
      omega

theorem perfect_leaves (k : ℕ) : leaves (perfect k) = 2^k := by
  induction k <;> simp_all [perfect, leaves, pow_succ, Nat.mul_two]

theorem perfect_zero (k : ℕ) : j (perfect k) = 0 ∧ sni (perfect k) = 0 := by
  induction k with
  | zero => decide
  | succ k ih => simp [perfect, j, sni, symmetryCost, Same.refl, ih]

theorem j_le_sni (t : Tree) : j t ≤ sni t := by
  induction t with
  | leaf => rfl
  | fork a b ha hb =>
      simp only [j, sni, symmetryCost]
      by_cases eq : Same a b
      · simp [eq, eq.leaves_eq]; omega
      · simp [eq]; split <;> omega

theorem j_zero {t : Tree} (hz : j t = 0) : ∃ k : ℕ, t = perfect k := by
  induction t with
  | leaf => exact ⟨0, rfl⟩
  | fork a b ha hb =>
      simp only [j] at hz
      have eq : leaves a = leaves b := by
        by_contra! ne
        simp [ne] at hz
      simp only [eq, ite_eq_left, Nat.add_zero] at hz
      obtain ⟨i, ri⟩ := ha (by omega)
      obtain ⟨k, rk⟩ := hb (by omega)
      rw [ri, rk, perfect_leaves, perfect_leaves] at eq
      have strict : StrictMono (fun x : ℕ => (2 : ℕ)^x) := pow_right_strictMono₀ (by decide)
      have same := strict.injective eq
      subst b
      exact ⟨i+1, by simp [perfect, ri, same]⟩

theorem j_one {t : Tree} (hz : j t = 1) : ¬ Power (leaves t) := by
  induction t with
  | leaf => simp [j] at hz
  | fork a b ha hb =>
      simp only [j] at hz
      by_cases eq : leaves a = leaves b
      · simp only [eq, ite_eq_left, Nat.add_zero] at hz
        rcases show j a = 1 ∧ j b = 0 ∨ j a = 0 ∧ j b = 1 by omega with h | h
        · obtain ⟨k, hk⟩ := j_zero h.2
          exact fun _ => ha h.1 ⟨k, by rw [eq, hk, perfect_leaves]⟩
        · obtain ⟨k, hk⟩ := j_zero h.1
          exact fun _ => hb h.2 ⟨k, by rw [← eq, hk, perfect_leaves]⟩
      · simp only [ite_eq_right eq] at hz
        obtain ⟨i, hi⟩ := j_zero (show j a = 0 by omega)
        obtain ⟨k, hk⟩ := j_zero (show j b = 0 by omega)
        exact powers_distinct_sum (leaves a) (leaves b)
          ⟨i, by rw [hi, perfect_leaves]⟩ ⟨k, by rw [hk, perfect_leaves]⟩ eq

theorem lower_j (t : Tree) : weight (leaves t) - 1 ≤ j t := by
  induction t with
  | leaf => decide
  | fork a b ha hb =>
      have wa := weight_pos (leaves a) (leaves_pos a)
      have wb := weight_pos (leaves b) (leaves_pos b)
      simp only [leaves, j]
      by_cases same : leaves a = leaves b
      · simp only [same, ite_eq_left, weight_double, Nat.add_zero] at *
        omega
      · simp only [ite_eq_right same]
        have subadd := weight_subadd (leaves a) (leaves b)
        omega

theorem upper_sni (t : Tree) : sni t ≤ leaves t - 2 := by
  induction t with
  | leaf => rfl
  | fork a b ha hb =>
      have ap := leaves_pos a
      have bp := leaves_pos b
      by_cases small : leaves a = 1 ∧ leaves b = 1
      · obtain rfl := leaves_one small.1
        obtain rfl := leaves_one small.2
        simp [sni, leaves, symmetryCost, Same.leaf]
      · simp only [sni, leaves, symmetryCost]
        split <;> omega

theorem between_bounds {φ : Tree → Tree → ℕ} (h : Between φ) (t : Tree) :
    j t ≤ tally φ t ∧ tally φ t ≤ sni t := by
  induction t with
  | leaf => exact ⟨le_rfl, le_rfl⟩
  | fork a b ha hb =>
      have cap := (h a b).1
      have size := (h a b).2.1
      have shape := (h a b).2.2
      simp only [j, tally, sni, symmetryCost]
      constructor
      · by_cases eq : leaves a = leaves b
        · simp [eq]; omega
        · simp [eq, size eq]; omega
      · by_cases eq : Same a b
        · simp [eq, shape eq]; omega
        · simp [eq]; omega

theorem excluded_one {t : Tree} {v : ℕ} (p : Power (leaves t)) (lo : j t ≤ v) (hi : v ≤ sni t) :
    v ≠ 1 := by
  intro hv
  have zj : j t = 0 := by
    have hne : j t ≠ 1 := fun e => j_one e p
    omega
  obtain ⟨k, rfl⟩ := j_zero zj
  have zs := (perfect_zero k).2
  omega

end SymmetrySpectrum
