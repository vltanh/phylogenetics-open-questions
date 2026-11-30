import PairwiseInformation.Conditional
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

namespace PairwiseInformation

/-- One move along the fibre uses three sites; no fibre spans more than floor(n/3). -/
theorem fibre_spread (x y : Counts) (h : summary x = summary y) :
    y.a ≤ x.a + (summary x).n / 3 := by
  obtain ⟨hb, hc, hd, he⟩ := (same_summary_iff x y).mp h
  simp only [summary]
  omega

/-- Sharp uniform bound on the number of distinct count vectors compatible with distances. -/
theorem fibre_card_le (s : Summary) : (fibre s).card ≤ s.n / 3 + 1 := by
  classical
  by_cases hs : (fibre s).Nonempty
  · let A := (fibre s).image Counts.a
    have hA : A.Nonempty := hs.image Counts.a
    let m := A.min' hA
    obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp (A.min'_mem hA)
    have hxS := (mem_fibre x s).mp hx
    have hinj : Set.InjOn Counts.a (fibre s) := by
      intro y hy z hz heq
      apply summary_and_equal_count_injective y z
      · exact ((mem_fibre y s).mp hy).trans ((mem_fibre z s).mp hz).symm
      · exact heq
    have hsub : A ⊆ Finset.Icc m (m + s.n / 3) := by
      intro a ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
      apply Finset.mem_Icc.mpr
      constructor
      · exact A.min'_le y.a (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      · have hspread := fibre_spread x y (hxS.trans ((mem_fibre y s).mp hy).symm)
        have hn := congrArg Summary.n hxS
        rw [hn, hxm] at hspread
        exact hspread
    calc
      (fibre s).card = A.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc m (m + s.n / 3)).card := Finset.card_le_card hsub
      _ = s.n / 3 + 1 := by simp [Nat.card_Icc]; omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- A whole fibre of maximal size, with r padding sites. -/
def extremalCounts (m r k : ℕ) : Counts := ⟨r + k, m - k, m - k, m - k, 2 * k⟩

theorem extremal_summary (m r k : ℕ) (hk : k ≤ m) :
    summary (extremalCounts m r k) = ⟨3 * m + r, 2 * m, 2 * m, 2 * m⟩ := by
  ext <;> simp only [summary, extremalCounts] <;> omega

/-- The bound floor(n/3)+1 is attained at every sample length, including n<3. -/
theorem maximum_fibre_size (n : ℕ) :
    ∃ s : Summary, s.n = n ∧ (fibre s).card = n / 3 + 1 := by
  let m := n / 3
  let r := n % 3
  let s : Summary := ⟨3 * m + r, 2 * m, 2 * m, 2 * m⟩
  have hn : s.n = n := by simp only [s, m, r]; omega
  refine ⟨s, hn, ?_⟩
  apply Nat.le_antisymm
  · simpa [hn] using fibre_card_le s
  · let f := extremalCounts m r
    have hi : Function.Injective f := by
      intro i j hij
      have h := congrArg Counts.a hij
      simp only [f, extremalCounts] at h
      omega
    have hsub : (Finset.range (m + 1)).image f ⊆ fibre s := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      apply (mem_fibre _ s).mpr
      exact extremal_summary m r k (by simpa using Finset.mem_range.mp hk)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hi, Finset.card_range] at hc
    exact hc

end PairwiseInformation
