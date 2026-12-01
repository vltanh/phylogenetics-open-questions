import SegmentLDA.Certificates

namespace SegmentLDA
open scoped BigOperators

 theorem regime_coverage (a b t : ℝ) : Compatible a b t (roleOf a b t) := by
  unfold roleOf
  split_ifs with hleft hright
  · exact hleft
  · exact hright
  · exact ⟨(lt_of_not_ge hleft).le, (lt_of_not_ge hright).le⟩

 theorem regime_exact (a b t : ℝ) (hab : a ≤ b) (r : Role)
    (hr : Compatible a b t r) :
    clip a b t = dot3 (roleRow t r) (endpointVector a b) := by
  cases r with
  | left => exact left_row_exact a b t hab hr
  | middle => exact middle_row_exact a b t hr.1 hr.2
  | right => exact right_row_exact a b t hab hr

 theorem combined_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → V3) (b : κ → V3) (w : V3) :
    quadratic (combinedRows a b) w =
      scatter (fun i => dot3 (a i) w) + scatter (fun j => dot3 (b j) w) := by
  rw [scatter_rows, scatter_rows]
  simp only [quadratic, combinedRows, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- The certificate is checked against the actual means and scatters of clipped
observations, not an unrelated quadratic objective. -/
 theorem clipped_sample_certificate {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
    (x : ι → ℝ) (y : κ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (rx : ι → Role) (ry : κ → Role)
    (hx : ∀ i, Compatible a b (x i) (rx i))
    (hy : ∀ j, Compatible a b (y j) (ry j))
    (guards : γ → V3) (t s : ℝ) (opt : V3) (mu : γ → ℝ) (nu : ℝ)
    (ht : 0 ≤ t)
    (hfeas : Cone guards (endpointVector a b))
    (hnorm : dot3 (differenceRow (fun i => roleRow (x i) (rx i))
        (fun j => roleRow (y j) (ry j))) (scaled t (endpointVector a b)) = s)
    (hs : s ^ 2 = 1)
    (cert : Certificate
      (combinedRows (fun i => roleRow (x i) (rx i)) (fun j => roleRow (y j) (ry j)))
      guards (differenceRow (fun i => roleRow (x i) (rx i))
        (fun j => roleRow (y j) (ry j))) s opt mu nu)
    (hq : 0 < quadratic
      (combinedRows (fun i => roleRow (x i) (rx i)) (fun j => roleRow (y j) (ry j))) opt)
    (hD : StrictDomain (fun i => clip a b (x i)) (fun j => clip a b (y j))) :
    fisher (fun i => clip a b (x i)) (fun j => clip a b (y j)) ≤
      1 / quadratic
        (combinedRows (fun i => roleRow (x i) (rx i)) (fun j => roleRow (y j) (ry j))) opt := by
  let A : ι → V3 := fun i => roleRow (x i) (rx i)
  let B : κ → V3 := fun j => roleRow (y j) (ry j)
  let w := endpointVector a b
  let R := combinedRows A B
  have ex : (fun i => clip a b (x i)) = (fun i => dot3 (A i) w) := by
    funext i
    exact regime_exact a b (x i) hab (rx i) (hx i)
  have ey : (fun j => clip a b (y j)) = (fun j => dot3 (B j) w) := by
    funext j
    exact regime_exact a b (y j) hab (ry j) (hy j)
  have hmin := certificate_minimizes R guards (differenceRow A B) s opt mu nu cert
    (scaled t w) (cone_scaled guards w t ht hfeas) hnorm
  rw [quadratic_scaled] at hmin
  have hquadratic : quadratic R w = scatter (fun i => clip a b (x i)) +
      scatter (fun j => clip a b (y j)) := by
    rw [ex, ey]
    exact combined_quadratic A B w
  have hcontrast : dot3 (differenceRow A B) w =
      contrast (fun i => clip a b (x i)) (fun j => clip a b (y j)) := by
    rw [ex, ey]
    exact (contrast_rows A B w).symm
  have hc : (t * contrast (fun i => clip a b (x i))
      (fun j => clip a b (y j))) ^ 2 = 1 := by
    rw [dot3_scaled, hcontrast] at hnorm
    rw [hnorm]
    exact hs
  rw [hquadratic] at hmin
  exact normalized_ratio_bound _ _ _ _ hD hc hmin hq

end SegmentLDA
