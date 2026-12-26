import NonbinaryME.Binary
import NonbinaryME.Constrained
import NonbinaryME.Grafting

namespace NonbinaryME

theorem positive_family (r : ℝ) (hr : 4 ≤ r) (b : Leaf → ℝ)
    (h : ℝ) (hh : 0 < h) (hb : ∀ i, h ≤ b i) :
    Minimizes (fun p => (objectVariance (familyWeights r) p)⁻¹)
      (quartet b h 2) starMatrix (familyFit r b h) ∧
    (∀ i, 0 < familyFit r b h i) ∧
    total (familyFit r b h) = total b + 8 * r * h / familyDen r ∧
    total (familyFit r b h) < total b + h := by
  have hrp : 0 < r := by linarith
  have hv := objectVariance_pos (familyWeights r) (familyWeights_pos r hrp)
  have hg : 0 < r ^ 2 - 4 * r + 1 := by
    have hp := mul_nonneg hrp.le (sub_nonneg.mpr hr)
    nlinarith
  exact ⟨normal_minimizes _ _ _ _ (fun p => (inv_pos.mpr (hv p)).le)
      (family_normal r hrp b h),
    family_positive r hr b h hh hb, family_total r b h,
    (family_undercuts_iff r hrp b h hh).mpr hg⟩

theorem arbitrarily_small_multiplier (eps : ℝ) (heps : 0 < eps) :
    ∃ r : ℝ, 4 ≤ r ∧ 0 < 8 * r / familyDen r ∧ 8 * r / familyDen r < eps := by
  let r := 4 + 9 / eps
  have hr : 4 ≤ r := le_add_of_nonneg_right (div_nonneg (by norm_num) heps.le)
  have hrp : 0 < r := by linarith
  have hd := familyDen_pos r hrp
  have hs : 8 < eps * r := by
    dsimp [r]
    field_simp [ne_of_gt heps]
    nlinarith
  have hm : 8 * r < eps * familyDen r := by
    unfold familyDen
    have hp := mul_pos (sub_pos.mpr hs) hrp
    nlinarith [mul_pos heps hrp]
  exact ⟨r, hr, div_pos (mul_pos (by norm_num) hrp) hd,
    (div_lt_iff₀ hd).mpr hm⟩

theorem positive_grafted_obstruction {X E : Type*} [Fintype X]
    [DecidableEq X] [Fintype E]
    (g : X → Leaf) (w : X → ℝ) (S : E → Finset X)
    (base : Sum Leaf E → ℝ) (r : ℝ) (hr : 4 ≤ r) (h : ℝ) (hh : 0 < h)
    (hw : ∀ x, 0 < w x)
    (hm : ∀ i, groupMass g w i = familyWeights r i)
    (hs : ∀ e, ∃ i, ∀ x ∈ S e, g x = i)
    (hb : ∀ i, h ≤ base (.inl i)) (he : ∀ e, 0 < base (.inr e)) :
    Minimizes (fun p : X × X => w p.1 * w p.2)
      (graftData g S base h) (decoratedMatrix g S) (graftFit r base h) ∧
    (∀ e, 0 < graftFit r base h e) ∧
    total (graftFit r base h) = total base + 8 * r * h / familyDen r ∧
    total (graftFit r base h) < total base + h := by
  have hrp : 0 < r := by linarith
  have hg : 0 < r ^ 2 - 4 * r + 1 := by
    have hp := mul_nonneg hrp.le (sub_nonneg.mpr hr)
    nlinarith
  exact ⟨graft_minimizes g w S base r hrp h hw hm hs,
    graft_positive base r hr h hh hb he, graft_total base r h,
    graft_undercuts base r hrp h hh hg⟩

end NonbinaryME
