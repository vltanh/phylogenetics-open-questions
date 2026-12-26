import CorrelatedToB.Routing

namespace CorrelatedToB

variable {σ : Type*}

/-- Disjoint mergers of the four original labels determine the same unrooted
quartet, the finite combinatorial fact used in the processing-order proof. -/
theorem complementary_mergers (a b c d : Fin 4) (h : Distinct4 a b c d) :
    pairTopology a b = pairTopology c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp_all [Distinct4, pairTopology]

theorem eval_drawPoly (θ : σ → ℝ) (a : σ) (ρ : ℝ) (c₀ c₁ : ℕ)
    (b : Bool) :
    MvPolynomial.eval θ (drawPoly a ρ c₀ c₁ b) = draw (θ a) ρ c₀ c₁ b := by
  by_cases hc : c₀ = 0 ∧ c₁ = 0
  · have hz : c₀ + c₁ = 0 := by omega
    cases b <;> simp [drawPoly, draw, base, hc, hz]
  · have hz : c₀ + c₁ ≠ 0 := by omega
    cases b <;> simp [drawPoly, draw, base, hc, hz, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- Every finite routing/first-merger program has its explicitly constructed
polynomial, with arbitrary fixed real correlations as coefficients. -/
theorem program_polynomial (P : Program σ) (θ : σ → ℝ) :
    MvPolynomial.eval θ (polynomial P) = value θ P := by
  induction P with
  | leaf r => simp [polynomial, value]
  | route a ρ c₀ c₁ left right ihL ihR =>
      simp [polynomial, value, eval_drawPoly, ihL, ihR]
  | coal a k survive merge ihS ihM =>
      by_cases hk : k.choose 2 = 0
      · simp [polynomial, value, hk, ihS]
      · simp [polynomial, value, hk, ihS, ihM, div_eq_mul_inv,
          mul_comm, mul_left_comm, mul_assoc]
  | mixture m weight branch ih => simp [polynomial, value, ih]

theorem convex_unit (p x y : ℝ) (hp : UnitInterval p)
    (hx : UnitInterval x) (hy : UnitInterval y) :
    UnitInterval (p * x + (1 - p) * y) := by
  constructor
  · exact add_nonneg (mul_nonneg hp.1 hx.1)
      (mul_nonneg (sub_nonneg.mpr hp.2) hy.1)
  · nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hx.2),
      mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hy.2)]

/-- Normalization and nonnegativity are consequences of the concrete local
operations; an unrolled program cannot manufacture probabilities outside [0,1]. -/
theorem program_unitInterval (P : Program σ) (hP : Valid P)
    (θ : σ → ℝ) (hθ : ∀ a, UnitInterval (θ a)) : UnitInterval (value θ P) := by
  revert hP
  induction P with
  | leaf r => intro hP; exact hP
  | route a ρ c₀ c₁ left right ihL ihR =>
      intro hP
      obtain ⟨hρ, hL, hR⟩ := hP
      obtain ⟨h₀, h₁, hs⟩ := draw_stochastic (θ a) ρ (hθ a) hρ c₀ c₁
      have hp : UnitInterval (draw (θ a) ρ c₀ c₁ false) := ⟨h₀, by linarith⟩
      have he : draw (θ a) ρ c₀ c₁ true = 1 - draw (θ a) ρ c₀ c₁ false := by
        linarith
      simp only [value, he]
      exact convex_unit _ _ _ hp (ihL hL) (ihR hR)
  | coal a k survive merge ihS ihM =>
      intro hP
      obtain ⟨hS, hM⟩ := hP
      by_cases hk : k.choose 2 = 0
      · simpa only [value, hk, if_true] using ihS hS
      · have hn : (0 : ℝ) < (k.choose 2 : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hk
        have hp : UnitInterval ((θ a) ^ (k.choose 2)) :=
          ⟨pow_nonneg (hθ a).1 _, pow_le_one₀ (hθ a).1 (hθ a).2⟩
        have hs0 : 0 ≤ ∑ j, value θ (merge j) :=
          Finset.sum_nonneg (fun j _ => (ihM j (hM j)).1)
        have hs1 : (∑ j, value θ (merge j)) ≤ (k.choose 2 : ℝ) := by
          calc
            (∑ j, value θ (merge j)) ≤ ∑ _j : Fin (k.choose 2), (1 : ℝ) :=
              Finset.sum_le_sum (fun j _ => (ihM j (hM j)).2)
            _ = (k.choose 2 : ℝ) := by simp
        have ha : UnitInterval ((∑ j, value θ (merge j)) / (k.choose 2 : ℝ)) := by
          constructor
          · exact div_nonneg hs0 (le_of_lt hn)
          · exact (div_le_one hn).mpr hs1
        have hconv := convex_unit ((θ a) ^ (k.choose 2)) (value θ survive)
          ((∑ j, value θ (merge j)) / (k.choose 2 : ℝ)) hp (ihS hS) ha
        simpa only [value, hk, if_false, div_eq_mul_inv, mul_assoc,
          mul_left_comm, mul_comm] using hconv
  | mixture m weight branch ih =>
      intro hP
      obtain ⟨hw, hs, hb⟩ := hP
      constructor
      · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (ih j (hb j)).1)
      · calc
          value θ (.mixture m weight branch) = ∑ j, weight j * value θ (branch j) := rfl
          _ ≤ ∑ j, weight j * 1 := Finset.sum_le_sum
            (fun j _ => mul_le_mul_of_nonneg_left (ih j (hb j)).2 (hw j))
          _ = 1 := by simpa using hs

/-- With a single routing lineage the correlation disappears from the program. -/
theorem one_lineage_program (a : σ) (ρ : ℝ) (L R : Program σ) (θ : σ → ℝ) :
    value θ (.route a ρ 0 0 L R) =
      (1 - θ a) * value θ L + θ a * value θ R := by
  simp [value, draw, base]

/-- The absorbing first-merger operation has total mass one. This identity
also applies with 0 or 1 lineages, for which there are no merger branches. -/
theorem first_merger_mass (x : ℝ) (k : ℕ) :
    (if k.choose 2 = 0 then 1 else
      x ^ (k.choose 2) + (1 - x ^ (k.choose 2)) / (k.choose 2 : ℝ) *
        ∑ _j : Fin (k.choose 2), (1 : ℝ)) = 1 := by
  by_cases hk : k.choose 2 = 0
  · simp [hk]
  · have hr : (k.choose 2 : ℝ) ≠ 0 := by exact_mod_cast hk
    simp only [hk, if_false]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp [hr]
    ring

end CorrelatedToB
