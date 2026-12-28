import MTP2Information.Defs

noncomputable section
open scoped BigOperators
namespace MTP2Information

lemma denom_pos (m : ℕ) : 0 < denom m := by
  unfold denom
  positivity

lemma denom_succ_gt_one (m : ℕ) : 1 < denom (m + 1) := by
  exact lt_add_of_pos_left _ (by positivity : 0 < (2 : ℝ) ^ (m+1))

lemma const_ne {m : ℕ} (hm : 0 < m) {a b : Bit} (h : a ≠ b) :
    const m a ≠ const m b := by
  intro he
  exact h (congrFun he ⟨0, hm⟩)

lemma const_cons (m : ℕ) (b : Bit) :
    const (m + 1) b = Fin.cons b (const m b) := by
  ext i
  cases i using Fin.cases <;> rfl

lemma cons_eq_const (m : ℕ) (a b : Bit) (w : Word m) :
    Fin.cons b w = const (m + 1) a ↔ b = a ∧ w = const m a := by
  rw [const_cons, Fin.cons_inj]

lemma mass_pos (n : ℕ) (w : Word n) : 0 < mass n w := by
  unfold mass
  split_ifs <;> positivity

lemma mass_sum (n : ℕ) : ∑ w : Word n, mass n w = 1 := by
  classical
  have hd : (2 : ℝ) ^ n + 2 ≠ 0 := by positivity
  simp only [mass, ← Finset.sum_div, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Word, Fintype.card_fun, hd]
  <;> field_simp <;> ring

/-- Permutations of all coordinates preserve the probability, not just pairs. -/
lemma mass_exchangeable (n : ℕ) (e : Equiv.Perm (Fin n)) (w : Word n) :
    mass n (w ∘ e) = mass n w := by
  classical
  have hc (b : Bit) : w ∘ e = const n b ↔ w = const n b := by
    constructor
    · intro h
      funext i
      have hi := congrFun h (e.symm i)
      simpa [Function.comp_def, const] using hi
    · intro h
      subst w
      rfl
  simp [mass, hc]

lemma flipBit_eq (a b : Bit) : flipBit a = b ↔ a = flipBit b := by
  fin_cases a <;> fin_cases b <;> decide

lemma flip_eq_const (n : ℕ) (w : Word n) (b : Bit) :
    flip w = const n b ↔ w = const n (flipBit b) := by
  constructor
  · intro h
    funext i
    exact (flipBit_eq (w i) b).mp (congrFun h i)
  · intro h
    funext i
    apply (flipBit_eq (w i) b).mpr
    exact congrFun h i

lemma mass_flip (n : ℕ) (w : Word n) : mass n (flip w) = mass n w := by
  classical
  simp only [mass, flip_eq_const]
  norm_num [flipBit]
  ring

private def extremeWeight {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] (x : L) : ℝ := if x = ⊥ ∨ x = ⊤ then 2 else 1

private lemma extremeWeight_ge_one {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] (x : L) : 1 ≤ extremeWeight x := by
  unfold extremeWeight
  split_ifs <;> norm_num

/-- An endpoint weight works on every bounded lattice, not only a cube. -/
private lemma extremeWeight_mtp2 {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq L] (u v : L) :
    extremeWeight u * extremeWeight v ≤
      extremeWeight (u ⊓ v) * extremeWeight (u ⊔ v) := by
  by_cases hu : u = ⊥ ∨ u = ⊤
  · rcases hu with rfl | rfl <;> simp [mul_comm]
  by_cases hv : v = ⊥ ∨ v = ⊤
  · rcases hv with rfl | rfl <;> simp [mul_comm]
  have hm := extremeWeight_ge_one (u ⊓ v)
  have hj := extremeWeight_ge_one (u ⊔ v)
  simp only [extremeWeight, if_neg hu, if_neg hv]
  change (1 : ℝ) * 1 ≤ extremeWeight (u ⊓ v) * extremeWeight (u ⊔ v)
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hj)]

private lemma const_zero_bot (n : ℕ) : const n 0 = (⊥ : Word n) := rfl

private lemma const_one_top (n : ℕ) : const n 1 = (⊤ : Word n) := by
  ext i
  rfl

private lemma mass_extreme (n : ℕ) (w : Word (n + 1)) :
    mass (n + 1) w = extremeWeight w / (2 ^ (n + 1) + 2) := by
  classical
  have hc : const (n + 1) (0 : Bit) ≠ const (n + 1) 1 :=
    const_ne (by omega) (by decide)
  rw [mass, extremeWeight, ← const_zero_bot, ← const_one_top]
  by_cases h0 : w = const (n + 1) 0
  · have h1 : w ≠ const (n + 1) 1 := by simpa [h0] using hc
    norm_num [h0, h1, hc, hc.symm]
  by_cases h1 : w = const (n + 1) 1
  · norm_num [h0, h1, hc, hc.symm]
  · norm_num [h0, h1, hc, hc.symm]

lemma mass_mtp2 (n : ℕ) : MTP2 (n + 1) (mass (n + 1)) := by
  classical
  intro u v
  simp only [mass_extreme]
  have hd : 0 < ((2 : ℝ) ^ (n + 1) + 2) ^ 2 := by positivity
  have he := extremeWeight_mtp2 u v
  simpa [div_mul_div_comm, pow_two] using (div_le_div_of_nonneg_right he hd.le)

/-- The split-coordinate law is exactly the exchangeable MTP2 law. -/
lemma atom_eq_mass (m : ℕ) (b : Bit) (w : Word m) :
    atom m b w = mass (m + 1) (Fin.cons b w) := by
  classical
  fin_cases b <;>
    simp [atom, mass, cons_eq_const, denom, pow_succ] <;> ring

lemma atom_pos (m : ℕ) (b : Bit) (w : Word m) : 0 < atom m b w := by
  rw [atom_eq_mass]
  exact mass_pos _ _

lemma atom_row (m : ℕ) (b : Bit) : row (atom m) b = 1 / 2 := by
  classical
  have hd := denom_pos m
  unfold row atom
  rw [← Finset.sum_div]
  simp [Finset.sum_add_distrib, Word, Fintype.card_fun, denom]
  <;> field_simp <;> ring

lemma atom_total (m : ℕ) : ∑ b : Bit, ∑ w : Word m, atom m b w = 1 := by
  change (∑ b : Bit, row (atom m) b) = 1
  simp [atom_row, Fin.sum_univ_succ]

end MTP2Information
