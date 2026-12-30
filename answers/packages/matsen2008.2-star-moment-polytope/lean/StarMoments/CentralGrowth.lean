module

public import StarMoments.MarkedSupport
public import StarMoments.Scalar
public import StarMoments.FacetGrowth

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

/-- `thm:marked` Assignments on subsets of size congruent to three modulo four give distinct facets through the uniform site law. -/
theorem marked_row_count (s j : ℕ) (hs : Even s) (hp : 0 < s) (hn : s ≤ n) :
    s ^ ((n-s).choose (4*j+3)) ≤ ((fullRows n).filter (fun q => q ∅ = 0)).card := by
  obtain ⟨R,_,hr⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin n)))
    (show s ≤ Finset.univ.card by simpa using hn)
  obtain ⟨u,hu⟩ := oscillating_scalar
  have hg := marked_family (R:=R) (by rwa [hr]) hu j
  have hh := distinguish_count disjoint_compl_right (Finset.Subset.refl R)
    (Finset.card_pos.mp (hr.symm ▸ hp)) hg
  simpa [Finset.card_compl,hr] using hh

/-- `cor:central` A core of size two gives a lower bound with a central binomial coefficient in the exponent. -/
theorem central_marked (d : ℕ) (hd : 0 < d) (hn : 8*d ≤ n) :
    2 ^ ((8*d-2).choose (4*d-1)) ≤ ((fullRows n).filter (fun q => q ∅ = 0)).card := by
  apply le_trans _ (marked_row_count 2 (d-1) ⟨1,rfl⟩ (by decide) (by omega))
  rw [show 4*(d-1)+3 = 4*d-1 by omega]
  exact Nat.pow_le_pow_right (by decide) (Nat.choose_le_choose _ (by omega))

/-- `cor:central` The central coefficient is at least the average binomial coefficient. -/
theorem central_marked_estimate (d : ℕ) (hd : 0 < d) :
    2^(8*d-2) ≤ (8*d-1) * (8*d-2).choose (4*d-1) := by
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _i ∈ Finset.range (8*d-2+1), (8*d-2).choose (4*d-1) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [show (8*d-2)/2 = 4*d-1 by omega] using Nat.choose_le_middle i (8*d-2)
    _ = _ := by simp [Finset.sum_const,show 8*d-2+1 = 8*d-1 by omega]

/-- `cor:central` The central bound applies to arbitrary affine descriptions on normalized Fourier profiles. -/
theorem central_profile_count {T : Type} [Fintype T] (d : ℕ) (hd : 0 < d)
    (hn : 8*d ≤ n) (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    2 ^ ((8*d-2).choose (4*d-1)) ≤ Fintype.card T := by
  exact (central_marked d hd hn).trans (through_profile_count (by omega) c b hdesc)

/-- `cor:central` Even positive symmetric site laws require the central bound. -/
theorem central_symmetric_count {T : Type} [Fintype T] (d : ℕ) (hd : 0 < d)
    (hn : 8*d ≤ n) (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ t : Table n, (∀ z, 0 < t z) → normalized (fourier t) →
      (closedCFN t ↔ ∀ j, b j ≤ pair (c j) t)) :
    2 ^ ((8*d-2).choose (4*d-1)) ≤ Fintype.card T := by
  have hs : (fullRows n).filter (fun p => p ∅ = 0) ⊆ positiveRows n := by
    intro p hp
    obtain ⟨hr,h0⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hr,fun _ => ⟨∅,h0,false,by simp⟩⟩
  have h := positive_site_count (by omega) c b hdesc
  exact (central_marked d hd hn).trans
    ((Finset.card_le_card hs).trans (h.trans (Finset.card_le_univ _)))
end StarMoments
