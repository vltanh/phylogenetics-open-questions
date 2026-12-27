import SegmentLDA.Reduction

namespace SegmentLDA
open scoped BigOperators

 theorem exists_normalization (C : ℝ) (hC : C ≠ 0) :
    ∃ t s : ℝ, 0 ≤ t ∧ s ^ 2 = 1 ∧ t * C = s := by
  rcases lt_or_gt_of_ne hC with hn | hp
  · exact ⟨1 / (-C), -1, (one_div_pos.mpr (neg_pos.mpr hn)).le,
      by norm_num, negative_normalization C hn⟩
  · exact ⟨1 / C, 1, (one_div_pos.mpr hp).le,
      by norm_num, positive_normalization C hp⟩

/-- Finite-family certification transfers local KKT certificates to every actual
clipped sample. The cover is an explicit input contract, realized by the sorted
clipping cells in the paper. Infeasible sign slices are allowed. This proves
soundness of a global certificate; it does not assume global optimality. -/
 theorem finite_cover_certificate {ι κ η γ : Type*}
    [Fintype ι] [Fintype κ] [Fintype η] [Fintype γ]
    (x : ι → ℝ) (y : κ → ℝ) (L U K : ℝ) (hK : 0 ≤ K)
    (rolesA : η → ι → Role) (rolesB : η → κ → Role)
    (guards : η → γ → V3)
    (cover : ∀ a b : ℝ, L ≤ a → b ≤ U → a ≤ b →
      ∃ r : η, Cone (guards r) (endpointVector a b) ∧
        (∀ i, Compatible a b (x i) (rolesA r i)) ∧
        (∀ j, Compatible a b (y j) (rolesB r j)))
    (certificates : ∀ (r : η) (s : ℝ), s ^ 2 = 1 →
      (∀ w : V3, Cone (guards r) w →
        dot3 (differenceRow (fun i => roleRow (x i) (rolesA r i))
          (fun j => roleRow (y j) (rolesB r j))) w ≠ s) ∨
      ∃ (opt : V3) (mu : γ → ℝ) (nu : ℝ),
        Certificate
          (combinedRows (fun i => roleRow (x i) (rolesA r i))
            (fun j => roleRow (y j) (rolesB r j)))
          (guards r) (differenceRow (fun i => roleRow (x i) (rolesA r i))
            (fun j => roleRow (y j) (rolesB r j))) s opt mu nu ∧
        0 < quadratic (combinedRows (fun i => roleRow (x i) (rolesA r i))
          (fun j => roleRow (y j) (rolesB r j))) opt ∧
        1 / quadratic (combinedRows (fun i => roleRow (x i) (rolesA r i))
          (fun j => roleRow (y j) (rolesB r j))) opt ≤ K)
    (a b : ℝ) (ha : L ≤ a) (hb : b ≤ U) (hab : a ≤ b)
    (hD : StrictDomain (fun i => clip a b (x i)) (fun j => clip a b (y j))) :
    fisher (fun i => clip a b (x i)) (fun j => clip a b (y j)) ≤ K := by
  let X := fun i => clip a b (x i)
  let Y := fun j => clip a b (y j)
  by_cases hzero : contrast X Y = 0
  · change fisher X Y ≤ K
    simpa only [fisher, hzero, zero_pow (by decide : 2 ≠ 0), zero_div] using hK
  obtain ⟨r,hfeas,hx,hy⟩ := cover a b ha hb hab
  obtain ⟨t,s,ht,hs,hts⟩ := exists_normalization (contrast X Y) hzero
  let A := fun i => roleRow (x i) (rolesA r i)
  let B := fun j => roleRow (y j) (rolesB r j)
  have ex : X = fun i => dot3 (A i) (endpointVector a b) := by
    funext i; exact regime_exact a b (x i) hab (rolesA r i) (hx i)
  have ey : Y = fun j => dot3 (B j) (endpointVector a b) := by
    funext j; exact regime_exact a b (y j) hab (rolesB r j) (hy j)
  have hc : dot3 (differenceRow A B) (endpointVector a b) = contrast X Y := by
    rw [ex,ey]
    exact (contrast_rows A B (endpointVector a b)).symm
  have hn : dot3 (differenceRow A B) (scaled t (endpointVector a b)) = s := by
    rw [dot3_scaled, hc, hts]
  rcases certificates r s hs with hempty | hexists
  · exact False.elim ((hempty _ (cone_scaled (guards r) (endpointVector a b) t ht hfeas)) hn)
  · obtain ⟨opt,mu,nu,hcert,hq,hbound⟩ := hexists
    have hlocal := clipped_sample_certificate x y a b hab (rolesA r) (rolesB r)
      hx hy (guards r) t s opt mu nu ht hfeas hn hs hcert hq hD
    exact hlocal.trans hbound

end SegmentLDA
