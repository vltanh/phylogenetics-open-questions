module
public import DependentQuartets.HullAttainment
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

/-- A nonnegative-slope supporting line of the original finite chord supremum. -/
theorem hull_majorant (B : Block) (f : ℕ → ℝ) (mono : Monotone f) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ d ≤ B.b,
      f d ≤ hull B f + r*((d:ℝ)-B.b*B.q) := by
  classical
  by_cases one : B.q = 1
  · refine ⟨0,le_rfl,?_⟩
    intro d hd
    have last := hull_point_le B f B.b le_rfl (by rw [one]; ring)
    simpa using (mono hd).trans last
  · have bpos : 0 < (B.b:ℝ) := by exact_mod_cast B.positive
    have qlt : B.q < 1 := lt_of_le_of_ne B.atMostOne one
    have meanB : (B.b:ℝ)*B.q < B.b := by nlinarith
    let R := (Finset.range (B.b+1)).filter (fun i : ℕ => B.b*B.q < (i:ℝ))
    have bR : B.b ∈ R := by simp [R,meanB]
    obtain ⟨c,hc,maximal⟩ := Finset.exists_max_image R
      (fun i => (f i-hull B f)/((i:ℝ)-B.b*B.q)) ⟨B.b,bR⟩
    have cB : c ≤ B.b := by have := (Finset.mem_filter.mp hc).1; simp only [Finset.mem_range] at this; omega
    have μc : B.b*B.q < (c:ℝ) := (Finset.mem_filter.mp hc).2
    have den : 0 < (c:ℝ)-B.b*B.q := by linarith
    let r := (f c-hull B f)/((c:ℝ)-B.b*B.q)
    have rpos : 0 ≤ r := by
      have h := maximal B.b bR
      exact (div_nonneg (sub_nonneg.mpr (hull_le_last B f mono)) (by linarith)).trans h
    refine ⟨r,rpos,?_⟩
    intro d hd
    rcases lt_trichotomy (d:ℝ) (B.b*B.q) with below | equal | above
    · have dc : d < c := by exact_mod_cast (show (d:ℝ) < c by linarith)
      have cross := hull_cross_le B f d c dc cB below.le μc.le
      apply (mul_le_mul_iff_of_pos_right den).mp
      calc
        f d*((c:ℝ)-B.b*B.q) ≤ ((c:ℝ)-d)*hull B f-(B.b*B.q-d)*f c := by linarith
        _ = (hull B f+r*((d:ℝ)-B.b*B.q))*((c:ℝ)-B.b*B.q) := by
          dsimp [r]
          field_simp
          ring
    · have h := hull_point_le B f d hd equal
      simpa [equal] using h
    · have dR : d ∈ R := by simp [R,show d < B.b+1 by omega,above]
      have h := maximal d dR
      have := (div_le_iff₀ (show 0 < (d:ℝ)-B.b*B.q by linarith)).mp h
      linarith

/-- Any finite count law satisfying the per-module mean cap is bounded by the hull. -/
theorem expectation_le_hull {α : Type} [Fintype α] (B : Block) (law : Law α)
    (D : α → ℕ) (bound : ∀ x, D x ≤ B.b) (mean : (∑ x, law.mass x*(D x:ℝ)) ≤ B.b*B.q)
    (f : ℕ → ℝ) (mono : Monotone f) : (∑ x, law.mass x*f (D x)) ≤ hull B f := by
  obtain ⟨r,rpos,major⟩ := hull_majorant B f mono
  have h := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (major (D x) (bound x)) (law.nonneg x))
  calc
    _ ≤ ∑ x, law.mass x*(hull B f+r*((D x:ℝ)-B.b*B.q)) := h
    _ = hull B f+r*((∑ x, law.mass x*(D x:ℝ))-B.b*B.q) := by
      simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ← Finset.sum_mul,← Finset.mul_sum,law.normalized,one_mul,mul_one]
      congr 1
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ ≤ _ := by nlinarith

end DependentQuartets
